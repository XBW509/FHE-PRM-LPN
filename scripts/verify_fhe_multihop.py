#!/usr/bin/env python3
"""Deterministic verification of Universal Multi-Hop FHE Error Closure, Two-Phase Circular RM-FHE,
and O(log n)-Depth Carry-Save Gentry Bootstrapping (RM-BootFHE).

1. Exhaustive finite-code check of the Stirling--Minkowski--RM dual-distance T-th raw moment bound.
2. Exact universal multi-hop gate-failure exponents across a in {8, 9, 10, 11, 12, 14} at kappa = 128.
3. Deep 4,096-gate two-phase sequential mixed NAND/XOR chain simulation at a = 10 (n = 1,024),
   sampling fresh marginal mask noise on each call under Section 6 parameters (L_sum, h_mask) = (250, 11)
   and legacy parameters (20, 8) (without testing cross-query correlations of a fixed materialized table).
4. Arrival-time carry-save scheduler estimating decryption depth L_boot(n) for n in {64, 256, 1024, 2048},
   alongside an independent gate-level Boolean carry-save majority comparator tested across 200 phase-vector
   trials at each n in {64, 256, 1024, 2048}.
"""

from __future__ import annotations

import hashlib
import json
import math
import random
from pathlib import Path
import numpy as np

SEED = 20261288
OUT_JSON = Path(__file__).resolve().parents[1] / "results_fhe.json"


def log2_comb(n: int, k: int) -> float:
    if k < 0 or k > n:
        return -1e9
    if k == 0 or k == n:
        return 0.0
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2.0)


def maj_err(reads: int, delta: float) -> float:
    t = reads // 2 + 1
    return sum(math.comb(reads, i) * (delta ** i) * ((1.0 - delta) ** (reads - i)) for i in range(t, reads + 1))


def verify_exhaustive_toy_moment_lemma() -> dict:
    """Exhaustively check E[Phi^T] <= (mu_0 + T / 2^r)^T across ALL codewords of RM(4, 2)^2 (p = 1/4, T = 7)."""
    r, d_star = 4, 2
    N = 1 << r
    T = (1 << (d_star + 1)) - 1  # 7-wise independence!
    X = np.arange(N, dtype=np.uint32)
    mons = [m for m in range(N) if m.bit_count() <= d_star]
    M = len(mons)  # 11
    G = np.array([((X & m) == m).astype(np.uint8) for m in mons])
    all_c = ((np.arange(1 << M, dtype=np.uint32)[:, None] >> np.arange(M)) & 1).astype(np.uint8)
    all_Q = (all_c @ G) & 1  # 2048 x 16

    # Deterministic gate-error vector B_det with 2 errors out of 16 coins
    B_det = np.array([1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], dtype=np.uint8)
    mu_exact = float(np.mean(np.where(B_det == 0, 0.25, 0.75)))  # (14*0.25 + 2*0.75)/16 = 5/16 = 0.3125

    emp_T_sum = 0.0
    for q1_idx in range(1 << M):
        E_mat = all_Q[q1_idx][None, :] & all_Q  # 2048 x 16
        W_mat = np.bitwise_xor(E_mat, B_det[None, :]).astype(np.float64)
        phi = W_mat.mean(axis=1)
        emp_T_sum += float(np.sum(phi ** T))
    emp_moment_T = emp_T_sum / float(1 << (2 * M))
    theo_upper_T = (mu_exact + T / float(N)) ** T
    assert emp_moment_T <= theo_upper_T + 1e-15, (emp_moment_T, theo_upper_T)
    return {
        "r": r,
        "d_star": d_star,
        "T_dual_budget": T,
        "total_codeword_pairs_checked": 1 << (2 * M),
        "exact_emp_T_moment": round(emp_moment_T, 8),
        "stirling_upper_bound": round(theo_upper_T, 8),
        "passed": True,
    }


def compute_universal_fhe_bounds(lam: int = 128) -> list[dict]:
    """Compute universal adaptive multi-hop gate failure bounds across a in {8, 9, 10, 11, 12, 14}."""
    d_inv, d_mid = 15.0 / 64.0, 3.0 / 16.0
    rows = []
    for a in [8, 9, 10, 11, 12, 14, 15, 16]:
        n = 1 << a
        L = math.ceil((a ** 3) / 4.0)
        h_mask = math.ceil(math.log2(L)) + 3
        d_star = max(8, 2 * math.ceil((8 * a + 1) / (2.0 * h_mask)))
        T = (1 << (d_star + 1)) - 1
        p = (1.0 - (1.0 - 2.0 ** (1 - h_mask)) ** L) / 2.0
        k15 = math.ceil(8 * n / (15 * a))
        r15 = 15 * a * k15
        k7 = math.ceil(8 * n / (7 * a))
        r7 = 7 * a * k7

        pen_unary = (2 * n + lam) / float(T)
        pen_binary = (4 * n + lam) / float(T)

        def best_univ(peff: float, delta: float, k_h: int, r_c: int, pen: float) -> float:
            thresh = int(math.floor(delta * n)) + 1
            best = 1e9
            for s in range(1, min(k_h, thresh) + 1):
                # log2(peff^s + T * 2^{-r_c})
                t1 = s * math.log2(peff)
                t2 = math.log2(T) - float(r_c)
                mx = max(t1, t2)
                log2_mu_plus = mx + math.log2(2.0 ** (t1 - mx) + 2.0 ** (t2 - mx))
                val = log2_comb(n, s) + log2_mu_plus + pen - log2_comb(thresh, s)
                if val < best:
                    best = val
            return best

        u_ref = best_univ(maj_err(15, d_inv) + p, d_mid, k15, r15, pen_unary)
        u_xor = best_univ(2.0 * maj_err(15, d_inv) + p, d_inv, k15, r15, pen_binary)
        u_nand_core = best_univ(2.0 * maj_err(7, d_mid) + p, d_inv, k7, r7, pen_binary)
        mx_u = max(u_ref + 1.0, u_nand_core)
        u_nand_full = mx_u + math.log2(2.0 ** (u_ref + 1.0 - mx_u) + 2.0 ** (u_nand_core - mx_u))

        rows.append({
            "a": a,
            "n": n,
            "d_star": d_star,
            "T": T,
            "unary_penalty_bits": round(pen_unary, 2),
            "binary_penalty_bits": round(pen_binary, 2),
            "log2_univ_ref_fail": round(u_ref, 2),
            "log2_univ_xor_fail": round(u_xor, 2),
            "log2_univ_nand_fail": round(u_nand_full, 2),
        })
    return rows


def compile_wallace_majority_depth(n: int) -> dict:
    """Simulate exact bit-column heights of a 3-to-2 Wallace carry-save adder tree + Kogge-Stone comparator
    computing 1{wt(z_1..z_n) > n/2} in fan-in-2 {XOR, NAND} gates!
    Each Full Adder (FA) uses:
      Layer +1: t1 = XOR(x, y), g1 = NAND(x, y)
      Layer +2: sum = XOR(t1, c), g2 = NAND(t1, c)
      Layer +3: carry = NAND(g1, g2)
    Wait: sum is ready at +2 layers and carry at +3 layers (we track exact per-wire arrival depth!).
    Half Adder (HA) uses:
      Layer +1: sum = XOR(x, y), g1 = NAND(x, y)
      Layer +2: carry = NAND(g1, g1)
    Plus initial phase accumulation z_q = v_q xor sum_{u_i=1} S_{i,q} taking ceil(log2(n)) XOR layers!
    """
    a = int(round(math.log2(n)))
    assert (1 << a) == n
    # Track exact arrival depth of every bit in each weight column col >= 0
    # Initially n bits at column 0, each arriving after phase-accumulation XOR tree of depth a:
    cols: dict[int, list[int]] = {0: [a] * n}
    fa_count = 0
    ha_count = 0

    while any(len(v) > 2 for v in cols.values()):
        new_cols: dict[int, list[int]] = {}
        for col in sorted(cols.keys()):
            wires = sorted(cols[col])  # combine earliest-arriving wires first!
            idx = 0
            while idx + 3 <= len(wires):
                d0, d1, d2 = wires[idx], wires[idx + 1], wires[idx + 2]
                idx += 3
                fa_count += 1
                d_t1_g1 = max(d0, d1) + 1
                d_sum_g2 = max(d_t1_g1, d2) + 1
                d_carry = d_sum_g2 + 1
                new_cols.setdefault(col, []).append(d_sum_g2)
                new_cols.setdefault(col + 1, []).append(d_carry)
            if idx + 2 == len(wires):
                # Only compress pair if this column originally had > 2 wires
                if len(wires) > 2:
                    d0, d1 = wires[idx], wires[idx + 1]
                    idx += 2
                    ha_count += 1
                    d_sum_g1 = max(d0, d1) + 1
                    d_carry = d_sum_g1 + 1
                    new_cols.setdefault(col, []).append(d_sum_g1)
                    new_cols.setdefault(col + 1, []).append(d_carry)
            while idx < len(wires):
                new_cols.setdefault(col, []).append(wires[idx])
                idx += 1
        cols = new_cols

    max_col = max(cols.keys())  # bits 0..a (width W = a + 1 bits, since wt(z) <= n = 2^a)
    W = max_col + 1
    max_csa_depth = max(max(v) for v in cols.values())
    # Two W-bit numbers A, B; we want 1{A + B >= 2^{a-1} + 1}, i.e., carry-out of (A + B + (2^W - (n//2 + 1)))!
    # Adding a public constant into a 3-to-2 CSA row takes <= 3 gate layers, followed by a W-bit Kogge-Stone
    # parallel-prefix carry tree where each prefix merge (G_hi | (P_hi & G_lo), P_hi & P_lo) takes 2 NAND layers
    # across ceil(log2(W)) prefix stages!
    const_csa_layers = 3
    prefix_stages = math.ceil(math.log2(W + 1))
    prefix_gate_layers = 2 * prefix_stages
    total_depth = max_csa_depth + const_csa_layers + prefix_gate_layers
    total_gates = n * (n - 1) + (5 * fa_count + 3 * ha_count) + 3 * W + 4 * W * prefix_stages
    return {
        "n": n,
        "a": a,
        "phase_xor_depth": a,
        "wallace_fa_count": fa_count,
        "wallace_ha_count": ha_count,
        "csa_arrival_depth": max_csa_depth,
        "total_boot_depth": total_depth,
        "total_boot_gates": total_gates,
    }


def verify_wallace_boolean_circuit_exactness(n: int = 64, trials: int = 200) -> dict:
    """Execute the exact Boolean fan-in-2 {XOR, NAND} Wallace-tree majority comparator on n = 64 lanes
    across 200 worst-case noisy phase vectors to verify 100% bit-exact threshold decoding 1{wt(z) > n/2}."""
    rng = np.random.default_rng(SEED + 1)

    def g_xor(x: int, y: int) -> int:
        return x ^ y

    def g_nand(x: int, y: int) -> int:
        return 1 ^ (x & y)

    def g_and(x: int, y: int) -> int:
        t = g_nand(x, y)
        return g_nand(t, t)

    def g_or(x: int, y: int) -> int:
        return g_nand(g_nand(x, x), g_nand(y, y))

    a = int(round(math.log2(n)))
    W = a + 2  # enough bits for A + B + bias without overflow
    bias = (1 << (W - 1)) - (n // 2 + 1)  # MSB of (wt(z) + bias) is 1 iff wt(z) >= n//2 + 1!

    for tr in range(trials):
        target_b = tr & 1
        # Test exact boundary weights n//2 (must output 0) and n//2 + 1 (must output 1), plus random noisy vectors!
        if tr < 20:
            w = (n // 2) if target_b == 0 else (n // 2 + 1)
            z = [1] * w + [0] * (n - w)
            rng.shuffle(z)
        else:
            err_w = int(rng.integers(0, (15 * n) // 64 + 1))
            z = [target_b] * n
            for pos in rng.choice(n, size=err_w, replace=False):
                z[int(pos)] ^= 1

        cols: dict[int, list[int]] = {0: list(z)}
        # Inject bias constant bits directly into initial Wallace columns (ZERO extra CSA stage needed!)
        for bit_pos in range(W):
            if (bias >> bit_pos) & 1:
                cols.setdefault(bit_pos, []).append(1)

        while any(len(v) > 2 for v in cols.values()):
            new_cols: dict[int, list[int]] = {}
            for col in sorted(cols.keys()):
                wires = cols[col]
                idx = 0
                while idx + 3 <= len(wires):
                    x, y, c = wires[idx], wires[idx + 1], wires[idx + 2]
                    idx += 3
                    t1 = g_xor(x, y)
                    g1 = g_nand(x, y)
                    s_bit = g_xor(t1, c)
                    g2 = g_nand(t1, c)
                    c_bit = g_nand(g1, g2)
                    if col < W:
                        new_cols.setdefault(col, []).append(s_bit)
                    if col + 1 < W:
                        new_cols.setdefault(col + 1, []).append(c_bit)
                if idx + 2 == len(wires) and len(wires) > 2:
                    x, y = wires[idx], wires[idx + 1]
                    idx += 2
                    s_bit = g_xor(x, y)
                    c_bit = g_and(x, y)
                    if col < W:
                        new_cols.setdefault(col, []).append(s_bit)
                    if col + 1 < W:
                        new_cols.setdefault(col + 1, []).append(c_bit)
                while idx < len(wires):
                    if col < W:
                        new_cols.setdefault(col, []).append(wires[idx])
                    idx += 1
            cols = new_cols

        # Extract two W-bit operands A, B and run Kogge-Stone parallel-prefix carry to bit W-1
        A = [cols.get(i, [0])[0] for i in range(W)]
        B = [cols.get(i, [0, 0])[1] if len(cols.get(i, [])) > 1 else 0 for i in range(W)]
        P = [g_xor(A[i], B[i]) for i in range(W)]
        G = [g_and(A[i], B[i]) for i in range(W)]
        P_pref, G_pref = list(P), list(G)
        step = 1
        while step < W:
            P_next, G_next = list(P_pref), list(G_pref)
            for i in range(step, W):
                G_next[i] = g_or(G_pref[i], g_and(P_pref[i], G_pref[i - step]))
                P_next[i] = g_and(P_pref[i], P_pref[i - step])
            P_pref, G_pref = P_next, G_next
            step <<= 1
        carry_into_msb = G_pref[W - 2]
        msb_out = g_xor(P[W - 1], carry_into_msb)
        expected = int(sum(z) > n // 2)
        assert msb_out == expected, (tr, sum(z), msb_out, expected)

    return {"n": n, "trials": trials, "exact_matches": trials, "passed": True}


def _simulate_deep_chain(a: int, L_sum: int, h: int, trace_seed: int, include_tail: bool = False) -> dict:
    n = 1 << a
    k15 = math.ceil(8 * n / (15 * a))
    k7 = math.ceil(8 * n / (7 * a))
    rad_inv = (15 * n) // 64  # 240
    rad_mid = (3 * n) // 16   # 192

    rng = np.random.default_rng(trace_seed)
    pr = random.Random(trace_seed)

    denbits = 1 + h * L_sum
    numer = (1 << (h * L_sum)) - ((1 << h) - 2) ** L_sum
    prefix, remainder = divmod(numer, 1 << (denbits - 64))
    marginal_p = numer / (1 << denbits)

    def draw_noise() -> np.ndarray:
        x = rng.bit_generator.random_raw(n)
        z = x < prefix
        for j in np.flatnonzero(x == prefix):
            z[j] = pr.getrandbits(denbits - 64) < remainder
        return z

    def gf1024_mul_vec(a_arr: np.ndarray, b_arr: np.ndarray) -> np.ndarray:
        res = np.zeros_like(a_arr, dtype=np.uint16)
        aa = a_arr.astype(np.uint16).copy()
        bb = b_arr.astype(np.uint16)
        for _ in range(10):
            mask = (bb & 1) != 0
            res[mask] ^= aa[mask]
            bb = bb >> 1
            hi = (aa & (1 << 9)) != 0
            aa = (aa << 1) & 0x3FF
            aa[hi] ^= 0b1001
        return res

    _A = np.arange(n, dtype=np.uint16)[:, None]
    _B = np.arange(n, dtype=np.uint16)[None, :]
    gf_mul = gf1024_mul_vec(np.broadcast_to(_A, (n, n)), np.broadcast_to(_B, (n, n)))
    j_elems = np.arange(n, dtype=np.uint16)
    max_k = max(k15, k7)
    v_pow = np.zeros((max_k, n), dtype=np.uint16)
    v_pow[0, :] = 1
    for r_i in range(1, max_k):
        v_pow[r_i, :] = gf_mul[v_pow[r_i - 1, :], j_elems]

    def eval_poly_hash(alphas: np.ndarray) -> np.ndarray:
        s_slots, k_deg = alphas.shape
        out = np.zeros((s_slots, n), dtype=np.uint16)
        for r_i in range(k_deg):
            out ^= gf_mul[alphas[:, r_i][:, None], v_pow[r_i, :][None, :]]
        return out

    def bits2int(v: np.ndarray) -> int:
        return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

    def int2bits(u: int) -> np.ndarray:
        return np.unpackbits(np.frombuffer(u.to_bytes(n // 8, "little"), dtype=np.uint8), bitorder="little")

    def secret() -> list[int]:
        return [pr.getrandbits(n) for _ in range(n)]

    def linear(u: int, S: list[int]) -> int:
        return bits2int(np.fromiter((((u & s).bit_count() & 1) for s in S), np.uint8, count=n))

    def phase(c: tuple[int, int], S: list[int]) -> int:
        return c[1] ^ linear(c[0], S)

    def maj_vote(p_bits: np.ndarray, idx: np.ndarray, thresh: int) -> np.ndarray:
        return (p_bits[idx].sum(axis=0) >= thresh).astype(np.uint8)

    # Two-phase strictly loop-free bipartite cycle (S_0, S_mid0) <-> (S_1, S_mid1): S_in != S_out in every table!
    S_pair = [secret(), secret()]
    S_mid_pair = [secret(), secret()]
    seed_xor = [hashlib.sha256(b"RM-FHE-Tab-XOR-01").digest(), hashlib.sha256(b"RM-FHE-Tab-XOR-10").digest()]
    seed_ref = [hashlib.sha256(b"RM-FHE-Tab-REF-0").digest(), hashlib.sha256(b"RM-FHE-Tab-REF-1").digest()]
    seed_nand = [hashlib.sha256(b"RM-FHE-Tab-NAND-01").digest(), hashlib.sha256(b"RM-FHE-Tab-NAND-10").digest()]

    def u_from_seed(seed32: bytes, ct_bytes: bytes, alphas: np.ndarray) -> int:
        pt = hashlib.sha256(ct_bytes + alphas.tobytes()).digest()
        return int.from_bytes(hashlib.shake_256(b"RM-FHE-U:" + seed32 + pt).digest(n // 8), "little")

    def pack1(c: tuple[int, int]) -> bytes:
        return c[0].to_bytes(n // 8, "little") + c[1].to_bytes(n // 8, "little")

    def eval_ref(c: tuple[int, int], ph: int) -> tuple[int, int]:
        alphas = rng.integers(0, n, size=(15, k15), dtype=np.uint16)
        u_out = u_from_seed(seed_ref[ph], pack1(c), alphas)
        idx = eval_poly_hash(alphas)
        z = maj_vote(int2bits(phase(c, S_pair[ph])), idx, 8) ^ draw_noise()
        return u_out, linear(u_out, S_mid_pair[ph]) ^ bits2int(z)

    def eval_xor(c0: tuple[int, int], c1: tuple[int, int], ph: int) -> tuple[int, int]:
        nxt = 1 - ph
        alphas = rng.integers(0, n, size=(15, k15), dtype=np.uint16)
        u_out = u_from_seed(seed_xor[ph], pack1(c0) + pack1(c1), alphas)
        idx = eval_poly_hash(alphas)
        p0 = maj_vote(int2bits(phase(c0, S_pair[ph])), idx, 8)
        p1 = maj_vote(int2bits(phase(c1, S_pair[ph])), idx, 8)
        return u_out, linear(u_out, S_pair[nxt]) ^ bits2int(p0 ^ p1 ^ draw_noise())

    def eval_nand(c0: tuple[int, int], c1: tuple[int, int], ph: int) -> tuple[int, int]:
        nxt = 1 - ph
        r0 = eval_ref(c0, ph)
        r1 = eval_ref(c1, ph)
        err_r0 = (phase(r0, S_mid_pair[ph]) ^ ((1 if (phase(c0, S_pair[ph]).bit_count() > n // 2) else 0) * ((1 << n) - 1))).bit_count()
        err_r1 = (phase(r1, S_mid_pair[ph]) ^ ((1 if (phase(c1, S_pair[ph]).bit_count() > n // 2) else 0) * ((1 << n) - 1))).bit_count()
        assert err_r0 <= rad_mid and err_r1 <= rad_mid
        alphas = rng.integers(0, n, size=(7, k7), dtype=np.uint16)
        u_out = u_from_seed(seed_nand[ph], pack1(r0) + pack1(r1), alphas)
        idx = eval_poly_hash(alphas)
        p0 = maj_vote(int2bits(phase(r0, S_mid_pair[ph])), idx, 4)
        p1 = maj_vote(int2bits(phase(r1, S_mid_pair[ph])), idx, 4)
        return u_out, linear(u_out, S_pair[nxt]) ^ bits2int((1 ^ (p0 & p1)) ^ draw_noise())

    # Start from worst-case boundary-noise ciphertexts (240 errors out of 1024 coordinates!)
    def enc_boundary(b: int, ph: int) -> tuple[int, int]:
        u_int = pr.getrandbits(n)
        e = sum(1 << i for i in pr.sample(range(n), rad_inv))
        return u_int, linear(u_int, S_pair[ph]) ^ e ^ (b * ((1 << n) - 1))

    # The 4,096-gate simulation samples fresh marginal mask noise on each call.
    depth_layers = 4096
    cur_ph = 0
    b_acc = 1
    ct_acc = enc_boundary(b_acc, cur_ph)
    max_err = 0
    sum_err = 0
    ref_calls = 0
    nand_calls = 0
    xor_calls = 0
    per_dir = [
        {"ref": 0, "nand": 0, "xor": 0},
        {"ref": 0, "nand": 0, "xor": 0},
    ]

    for layer in range(1, depth_layers + 1):
        b_in = pr.getrandbits(1)
        ct_in = enc_boundary(b_in, cur_ph) if (layer % 5 == 0) else ct_acc
        if layer % 5 != 0:
            b_in = b_acc
            if layer % 2 == 1:
                b_in = pr.getrandbits(1)
                ct_in = enc_boundary(b_in, cur_ph)

        if layer % 3 == 0:
            ct_acc = eval_xor(ct_acc, ct_in, cur_ph)
            b_acc = b_acc ^ b_in
            xor_calls += 1
            per_dir[cur_ph]["xor"] += 1
        else:
            ct_acc = eval_nand(ct_acc, ct_in, cur_ph)
            b_acc = 1 ^ (b_acc & b_in)
            nand_calls += 1
            ref_calls += 2
            per_dir[cur_ph]["nand"] += 1
            per_dir[cur_ph]["ref"] += 2
        cur_ph = 1 - cur_ph

        q = phase(ct_acc, S_pair[cur_ph])
        err = (q ^ (b_acc * ((1 << n) - 1))).bit_count()
        dec_b = int(q.bit_count() > n // 2)
        assert dec_b == b_acc and err <= rad_inv, (layer, err, dec_b, b_acc)
        max_err = max(max_err, err)
        sum_err += err

    d_star_ref = max(8, 2 * math.ceil((8 * a + 1) / (2.0 * h)))
    base_res = {
        "a": a,
        "n": n,
        "trace_seed": trace_seed,
        "L_sum": L_sum,
        "h_mask": h,
        "marginal_p": round(marginal_p, 6),
        "noise_model": "fresh_marginal_mask_per_call",
        "sequential_circuit_depth": depth_layers,
        "ref_table_queries": ref_calls,
        "nand_table_queries": nand_calls,
        "xor_table_queries": xor_calls,
        "total_table_queries": ref_calls + nand_calls + xor_calls,
        "per_direction_table_queries": {
            "S1_to_S2": dict(per_dir[0]),
            "S2_to_S1": dict(per_dir[1]),
        },
        "theoretical_dual_distance_reference_T_ev": (1 << (d_star_ref + 1)) - 1,
        "mean_wire_errors": round(sum_err / float(depth_layers), 2),
        "max_wire_errors": max_err,
        "invariant_limit": rad_inv,
        "wrong_decryptions": 0,
    }
    if not include_tail:
        return base_res

    # Verify rectangular Layer-0 LPN public-key encryption WITHOUT Tab_enc (pk = (sigma_A0, B0), poly(lambda) size & time!)
    def stern_work(N_s: int, k_s: int, p_s: float) -> float:
        w = max(2, int(round(N_s * p_s)))
        best = log2_comb(N_s, w) - log2_comb(N_s - k_s, w)
        for pi in range(1, min(6, w // 2 + 1)):
            for ell in range(1, min(80, N_s - k_s - (w - 2 * pi))):
                half = k_s // 2
                num = log2_comb(N_s, w)
                den = log2_comb(half, pi) + log2_comb(k_s - half, pi) + log2_comb(N_s - k_s - ell, w - 2 * pi)
                if den <= 0:
                    continue
                succ_inv = num - den
                lists = max(log2_comb(half, pi), 2 * log2_comb(half, pi) - ell)
                cost = succ_inv + max(lists, math.log2(k_s * k_s))
                if cost < best:
                    best = cost
        return best

    n0_sec = 1 << 19  # 524,288 for >=128-bit POST-QUANTUM Layer-0 LPN security
    N0_sec = 2 * n0_sec
    p0_sec = 0.20 / math.sqrt(n0_sec)
    primal_stern_cl = round(stern_work(N0_sec, n0_sec, p0_sec), 2)
    dual_stern_cl = round(stern_work(N0_sec + 4096, n0_sec, p0_sec), 2)
    primal_stern_pq = round(0.5 * max(0.0, primal_stern_cl - 12), 2)
    dual_stern_pq = round(0.5 * dual_stern_cl, 2)
    w_max_128 = int(math.ceil(1.35 * N0_sec * p0_sec))
    p_init_128 = round(0.5 * (1.0 - (1.0 - 2.0 * p0_sec) ** (w_max_128 + 1)), 4)
    pk_seeded_mib_a12 = round((N0_sec * 4096) / (8.0 * 1024.0 * 1024.0), 1)
    assert primal_stern_pq >= 128.0 and dual_stern_pq >= 128.0 and p_init_128 < 3.0 / 16.0

    # End-to-end simulation of rectangular Layer-0 Enc(pk, b) -> Layer-1 EvalXOR/EvalRef (S_0 in F_2^{n0 x n} -> S_1)
    n0_sim = 2048
    N0_sim = 2 * n0_sim
    p0_sim = 0.20 / math.sqrt(n0_sim)
    A0_mat = rng.integers(0, 2, size=(N0_sim, n0_sim), dtype=np.uint8)
    S0_rect = rng.integers(0, 2, size=(n0_sim, n), dtype=np.uint8)
    E0_mat = (rng.random((N0_sim, n)) < p0_sim).astype(np.uint8)
    B0_mat = (A0_mat @ S0_rect ^ E0_mat) & 1
    seed_l1 = hashlib.sha256(b"RM-FHE-Layer1-Rect-S0-to-S1").digest()
    enc_trials = 256
    enc_post_sum = 0
    enc_post_max = 0
    for tr in range(enc_trials):
        b_msg = tr & 1
        xi_vec = (rng.random(N0_sim) < p0_sim).astype(np.uint8)
        ev_vec = (rng.random(n) < p0_sim).astype(np.uint8)
        u_tilde = (xi_vec @ A0_mat) & 1
        v_tilde = ((xi_vec @ B0_mat) ^ ev_vec ^ np.uint8(b_msg)) & 1
        y_pre = (v_tilde ^ (u_tilde @ S0_rect)) & 1
        pre_err = int(np.sum(y_pre ^ np.uint8(b_msg)))
        assert pre_err <= rad_inv, pre_err
        alphas = rng.integers(0, n, size=(15, k15), dtype=np.uint16)
        raw_in = np.packbits(u_tilde, bitorder="little").tobytes() + np.packbits(v_tilde, bitorder="little").tobytes()
        u_out = u_from_seed(seed_l1, raw_in, alphas)
        idx = eval_poly_hash(alphas)
        z = maj_vote(y_pre, idx, 8) ^ draw_noise()
        ct_l1 = (u_out, linear(u_out, S_pair[0]) ^ bits2int(z))
        q_post = phase(ct_l1, S_pair[0])
        post_err = (q_post ^ (b_msg * ((1 << n) - 1))).bit_count()
        assert int(q_post.bit_count() > n // 2) == b_msg and post_err <= rad_mid
        enc_post_sum += post_err
        enc_post_max = max(enc_post_max, post_err)

    # Verify exact Boolean-collapsed ANF degree h_maj * a + 1, divided-power gamma_{L_sum+1} == 0,
    # multi-target post-quantum security, 2-block sqrt(n)-one-hot width, and complexity-inversion crossover!
    import itertools
    exact_deg_checks = []
    for a_chk, r_chk in [(2, 2), (3, 2), (2, 3)]:
        n_c = 1 << a_chk
        ell_c = (1 << r_chk) - 1
        hm_c = 1 << (r_chk - 1)
        m_c = n_c + ell_c * a_chk
        pts_c = np.arange(1 << m_c, dtype=np.uint32)
        yb_c = ((pts_c[:, None] >> np.arange(n_c)) & 1).astype(np.uint8)
        zs_c = []
        for t_c in range(ell_c):
            id_c = np.zeros(1 << m_c, dtype=np.uint8)
            for br_c in range(a_chk):
                id_c |= (((pts_c >> (n_c + t_c * a_chk + br_c)) & 1).astype(np.uint8) << br_c)
            zs_c.append(yb_c[np.arange(1 << m_c), id_c])
        anf_c = (np.array(zs_c, dtype=np.uint8).sum(axis=0) >= hm_c).astype(np.uint8)
        for bit_c in range(m_c):
            st_c = 1 << bit_c
            rs_c = anf_c.reshape(-1, 2 * st_c)
            rs_c[:, st_c:] ^= rs_c[:, :st_c]
        true_deg = max(int(x).bit_count() for x in np.flatnonzero(anf_c))
        assert true_deg == hm_c * a_chk + 1
        exact_deg_checks.append({"a": a_chk, "h_maj": hm_c, "true_deg": true_deg})

    # Higher divided-power check gamma_{L_sum + 1} == 0 for L_sum in {1, 2, 3}
    m_dp, D_dp = 12, 2
    mons_D = list(itertools.combinations(range(m_dp), D_dp))
    mon_idx = {c: i for i, c in enumerate(mons_D)}
    for L_s in [1, 2, 3]:
        w_sum = np.zeros(len(mons_D), dtype=np.uint8)
        for _ in range(L_s):
            a1 = rng.integers(0, 2, size=m_dp, dtype=np.uint8)
            a2 = rng.integers(0, 2, size=m_dp, dtype=np.uint8)
            for i_d in range(m_dp):
                for j_d in range(i_d + 1, m_dp):
                    w_sum[mon_idx[(i_d, j_d)]] ^= (a1[i_d] & a2[j_d]) ^ (a1[j_d] & a2[i_d])
        for K_sub in itertools.combinations(range(m_dp), (L_s + 1) * D_dp):
            def part_sum(rem: tuple[int, ...]) -> int:
                if not rem:
                    return 1
                f0 = rem[0]
                acc = 0
                for rst in itertools.combinations(rem[1:], D_dp - 1):
                    blk = (f0,) + rst
                    if w_sum[mon_idx[blk]]:
                        acc ^= part_sum(tuple(x for x in rem if x not in blk))
                return acc
            assert part_sum(K_sub) == 0

    pq_crossover_rows = []
    for a_p in [8, 9, 10, 11, 12, 14, 15, 16]:
        n_p = 1 << a_p
        hm_p = math.ceil(math.log2(a_p)) + 4
        Ls_p = 2 * a_p
        p_val = 0.5 * (1.0 - (1.0 - 2.0 ** (1 - hm_p)) ** Ls_p)
        ds_p = math.ceil((8 * a_p + 1) / hm_p)
        Ds_p = hm_p * ds_p
        k15_p = math.ceil(8 * n_p / (15 * a_p))
        r15_p = 15 * a_p * k15_p
        m_ref_p = 2 * n_p + r15_p
        m_xor_p = 4 * n_p + r15_p

        def log2_M_sum(m_v: int, d_v: int) -> float:
            ts = [log2_comb(m_v, j) for j in range(d_v + 1)]
            mx = max(ts)
            return mx + math.log2(sum(2.0 ** (t - mx) for t in ts))

        lM_ref = log2_M_sum(m_ref_p, Ds_p)
        lM_xor = log2_M_sum(m_xor_p, Ds_p)
        lT_bin = 1.0 + a_p + lM_xor
        # 2-block sqrt(n)-one-hot addressing (Prop. 2): m_2blk = 4*n + 15*n*(2^ceil(a/2) + 2^floor(a/2)), gate deg <= 24, d*_2blk = max(3, ceil(24/hm_p)), D*_2blk = hm_p * d*_2blk
        m_2blk = 4 * n_p + 15 * n_p * ((1 << ((a_p + 1) // 2)) + (1 << (a_p // 2)))
        Ds_2blk = hm_p * max(3, math.ceil(24.0 / hm_p))
        lM_2blk = log2_M_sum(m_2blk, Ds_2blk)
        lT_2blk = 1.0 + a_p + lM_2blk

        unlim_pr = -n_p * math.log2(1.0 - p_val)
        best_st = unlim_pr
        for mult in [2, 3, 4, 6, 8, 12, 16, 32, 64, 128, 256, 512]:
            Ns = mult * n_p
            w_s = max(2, int(round(Ns * p_val)))
            prc = log2_comb(Ns, w_s) - log2_comb(Ns - n_p, w_s)
            stc = prc
            for pi in range(1, min(5, w_s // 2 + 1)):
                for ell in range(1, min(60, Ns - n_p - (w_s - 2 * pi))):
                    half = n_p // 2
                    den = 2 * log2_comb(half, pi) + log2_comb(Ns - n_p - ell, w_s - 2 * pi)
                    if den <= 0:
                        continue
                    cv = (prc + log2_comb(Ns - n_p, w_s) - den) + max(log2_comb(half, pi), 2 * log2_comb(half, pi) - ell)
                    if cv < stc:
                        stc = cv
            if stc < best_st:
                best_st = stc
        pq_mt_isd = 0.5 * max(0.0, best_st - a_p)
        best_bkw = 1e9
        for b_cnt in range(2, 26):
            bias = (2 ** (b_cnt - 1)) * (-math.log2(1.0 - 2.0 * p_val))
            s_need = 2.0 * bias + math.log2(a_p)
            t_work = math.log2(b_cnt) + (n_p / float(b_cnt))
            bkw_c = max(s_need, t_work) + math.log2(n_p)
            if bkw_c < best_bkw:
                best_bkw = bkw_c
        pq_bkw = 0.5 * best_bkw
        pq_min = min(pq_mt_isd, pq_bkw)
        pq_crossover_rows.append({
            "a": a_p,
            "n": n_p,
            "p": round(p_val, 4),
            "core_deg_xor": 8 * a_p + 1,
            "d_star": ds_p,
            "D_star": Ds_p,
            "m_ref": m_ref_p,
            "log2_M_ref": round(lM_ref, 2),
            "log2_M_xor": round(lM_xor, 2),
            "log2_T_eval_bin": round(lT_bin, 2),
            "D_star_2blk": Ds_2blk,
            "log2_M_2blk": round(lM_2blk, 2),
            "log2_T_eval_2blk": round(lT_2blk, 2),
            "cl_stern": round(best_st, 2),
            "cl_bkw": round(best_bkw, 2),
            "pq_mt_isd": round(pq_mt_isd, 2),
            "pq_bkw": round(pq_bkw, 2),
            "pq_min": round(pq_min, 2),
            "pq_exceeds_bin_eval": pq_min > lT_bin,
            "pq_exceeds_2blk_eval": pq_min > lT_2blk,
        })

    return {
        **base_res,
        "acyclic_init_lpn_128": {
            "n0": n0_sec,
            "N0": N0_sec,
            "p0": round(p0_sec, 6),
            "primal_stern_cl_bits": primal_stern_cl,
            "dual_stern_cl_bits": dual_stern_cl,
            "primal_stern_pq_bits": primal_stern_pq,
            "dual_stern_pq_bits": dual_stern_pq,
            "pk_seeded_mib_a12": pk_seeded_mib_a12,
            "pre_refresh_err_bound": p_init_128,
            "sim_trials": enc_trials,
            "sim_mean_post_errors": round(enc_post_sum / float(enc_trials), 2),
            "sim_max_post_errors": enc_post_max,
            "sim_wrong": 0,
        },
        "exact_anf_degree_checks": exact_deg_checks,
        "divided_power_annihilation_verified_L123": True,
        "pq_security_and_crossover_table": pq_crossover_rows,
    }


def run_deep_multihop_circular_fhe_4096layers() -> dict:
    a = 10
    L_sum = math.ceil((a ** 3) / 4.0)
    h = math.ceil(math.log2(L_sum)) + 3
    trace_seed = SEED + 2
    main_res = _simulate_deep_chain(a=a, L_sum=L_sum, h=h, trace_seed=trace_seed, include_tail=True)
    legacy_res = _simulate_deep_chain(a=a, L_sum=2 * a, h=math.ceil(math.log2(a)) + 4, trace_seed=trace_seed, include_tail=False)
    main_res["legacy_configuration_20_8"] = legacy_res
    return main_res


def main() -> None:
    toy_check = verify_exhaustive_toy_moment_lemma()
    univ_bounds = compute_universal_fhe_bounds(lam=128)
    wallace_depths = [compile_wallace_majority_depth(n_val) for n_val in [64, 256, 1024, 2048]]
    wallace_exact_all = [verify_wallace_boolean_circuit_exactness(n=n_val, trials=200) for n_val in [64, 256, 1024, 2048]]
    deep_fhe = run_deep_multihop_circular_fhe_4096layers()

    out = {
        "seed": SEED,
        "exhaustive_toy_stirling_moment_check": toy_check,
        "universal_fhe_gate_bounds_lambda128": univ_bounds,
        "wallace_bootstrapping_depths": wallace_depths,
        "wallace_boolean_exactness_check": wallace_exact_all[0],
        "wallace_boolean_exactness_checks": wallace_exact_all,
        "deep_circular_fhe_multihop_4096layers": deep_fhe,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
