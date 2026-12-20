#!/usr/bin/env python3
"""Clean, reproducible single-threaded benchmark for RM-LevelHE.

Measures:
1. Real wall-clock timings (median & IQR) for KeyGen(pk, sk), Enc(pk, b), and
   Dec(sk, ct) at concrete 128-bit Classical (n=2,048, n_0=131,072) and
   128-bit Post-Quantum (n=4,096, n_0=524,288) security parameters, alongside
   exact analytical evaluation-key sizes and EvalAdd / EvalMul binary coefficient
   MAC counts, excluding monomial construction and seed expansion.
2. End-to-end wall-clock timings (median & IQR) and circuit accuracy for the
   complete materialized full-ANF prototype at n=4 (a=2): KeyGen (pk, sk, and
   materialized ANF tables K_xor, K_ref, K_nand), Enc, Dec, EvalAdd (XOR),
   EvalMul (AND), and a depth-2 mixed circuit (b_0 XOR b_1) AND (b_2 XOR b_3).
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import os
import platform
import sys
import time
from pathlib import Path

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import numpy as np

_SCRIPT_DIR = Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

from bench_records import (
    assemble_bench_output,
    get_ram_gib,
    partition_derived_records,
    probe_host_environment,
)

OUT_JSON = _SCRIPT_DIR.parent / "results_clean_bench.json"
POPCOUNT_LUT = np.array([bin(i).count("1") for i in range(256)], dtype=np.uint8)


def summary_stats_ms(samples_sec: list[float]) -> dict[str, float]:
    arr = np.array(samples_sec, dtype=np.float64) * 1000.0
    q25, q50, q75 = np.percentile(arr, [25, 50, 75])
    return {
        "median_ms": float(q50),
        "iqr_ms": float(q75 - q25),
        "min_ms": float(arr.min()),
        "max_ms": float(arr.max()),
        "repeats": len(samples_sec),
    }


def log2_comb(n: int, k: int) -> float:
    if k < 0 or k > n:
        return -1e300
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2.0)


def log2_rm_dim(D: int, m: int) -> float:
    terms = [log2_comb(m, j) for j in range(min(D, m) + 1)]
    mx = max(terms)
    return mx + math.log2(sum(2.0 ** (t - mx) for t in terms))


def log2_sum_exp(terms: list[float]) -> float:
    mx = max(terms)
    return mx + math.log2(sum(2.0 ** (t - mx) for t in terms))


def layer0_stern_isd_bits(n0: int, a: int, p0: float) -> tuple[float, float, float, float]:
    """Exact minimum over multi-target Bernoulli Stern/Dumer splits (l >= 0, c >= 0) across 2^a columns."""
    best_cl_trials = 1e9
    best_cl_ops = 1e9
    best_pq_trials = 1e9
    best_pq_ops = 1e9
    lin_alg_word = 2.0 * math.log2(max(n0, 2)) - 6.0
    lin_alg_rev = 2.0 * math.log2(max(n0, 2))
    for l_win in range(0, 120, 2):
        half = (n0 + l_win) // 2
        for c in range(0, 12):
            log_p_half = log2_comb(half, c) + c * math.log2(p0) + (half - c) * math.log2(1.0 - p0)
            log_p1 = 2.0 * log_p_half
            log_L = log2_comb(half, c) if c > 0 else 0.0
            for m_t in range(0, a + 1):
                cl_iters = max(0.0, -log_p1 - m_t)
                cl_work = cl_iters + max(lin_alg_word, log_L + m_t, 2.0 * log_L + m_t - l_win)
                if cl_work < best_cl_ops:
                    best_cl_ops = cl_work
                    best_cl_trials = cl_iters
            pq_iters = 0.5 * max(0.0, -log_p1 - a)
            pq_work = pq_iters + max(lin_alg_rev, 0.5 * log_L, log_L - 0.5 * l_win)
            if pq_work < best_pq_ops:
                best_pq_ops = pq_work
                best_pq_trials = pq_iters
    return best_cl_trials, best_cl_ops, best_pq_trials, best_pq_ops


def evk_security_and_costs(a: int, n0: int | None = None) -> dict[str, float | int | str]:
    """Compute exact evk dimensions, log-domain Stern/BKW estimates, and binary coefficient MAC counts, excluding monomial construction and seed expansion."""
    n = 1 << a
    h_maj, h_p = 8, 4
    ell, ell_p = 15, 7
    L_sum = math.ceil((a ** 3) / 4.0)
    h_mask = math.ceil(math.log2(L_sum)) + 3
    p = 0.5 * (1.0 - (1.0 - 2.0 ** (1 - h_mask)) ** L_sum)

    d_star = max(8, 2 * math.ceil((h_maj * a + 1) / (2.0 * h_mask)))
    D_star = h_mask * d_star
    k_maj = math.ceil(8 * n / (ell * a))
    k_nand = math.ceil(8 * n / (ell_p * a))
    r_maj = ell * k_maj * a
    r_nand = ell_p * k_nand * a

    m_ref = 2 * n + r_maj
    m_xor = 4 * n + r_maj
    m_nand = 4 * n + r_nand

    logM_ref = log2_rm_dim(D_star, m_ref)
    logM_xor = log2_rm_dim(D_star, m_xor)
    logM_nand = log2_rm_dim(D_star, m_nand)

    # Two-block sqrt(n)-one-hot (Proposition 6.4: d*_2blk = 4 acyclic, d*_2blk = 8 universal reuse)
    n1 = 1 << ((a + 1) // 2)
    n2 = 1 << (a // 2)
    r_2blk_maj = ell * n * (n1 + n2)
    r_2blk_nand = ell_p * n * (n1 + n2)
    d_star_2blk = 4
    d_star_2blk_univ = 8
    D_star_2blk = h_mask * d_star_2blk
    D_star_2blk_univ = h_mask * d_star_2blk_univ
    logM_2blk_ref = log2_rm_dim(D_star_2blk, 2 * n + r_2blk_maj)
    logM_2blk_xor = log2_rm_dim(D_star_2blk, 4 * n + r_2blk_maj)
    logM_2blk_nand = log2_rm_dim(D_star_2blk, 4 * n + r_2blk_nand)
    logM_2blk8_ref = log2_rm_dim(D_star_2blk_univ, 2 * n + r_2blk_maj)
    logM_2blk8_xor = log2_rm_dim(D_star_2blk_univ, 4 * n + r_2blk_maj)
    logM_2blk8_nand = log2_rm_dim(D_star_2blk_univ, 4 * n + r_2blk_nand)

    log_evk_in_bytes_bin = 0.0
    log_evk_in_bytes_2blk = 0.0
    log_evk_in_bytes_2blk_univ = 0.0
    if n0 is not None:
        logM_in_bin = log2_rm_dim(D_star, n0 + n + r_maj)
        logM_in_2blk = log2_rm_dim(D_star_2blk, n0 + n + r_2blk_maj)
        logM_in_2blk8 = log2_rm_dim(D_star_2blk_univ, n0 + n + r_2blk_maj)
        log_evk_in_bytes_bin = log2_sum_exp([(a - 3) + logM_in_bin, 5.0])
        log_evk_in_bytes_2blk = log2_sum_exp([(a - 3) + logM_in_2blk, 5.0])
        log_evk_in_bytes_2blk_univ = log2_sum_exp([(a - 3) + logM_in_2blk8, 5.0])

    # Authoritative log-domain Stern + BKW estimator (no float64 underflow)
    unlim_pr = -n * math.log2(1.0 - p)
    best_cl_isd = unlim_pr
    for mult in [2, 3, 4, 6, 8, 12, 16, 32, 64, 128, 256, 512]:
        N_s = mult * n
        w_s = max(2, int(round(N_s * p)))
        prc = log2_comb(N_s, w_s) - log2_comb(N_s - n, w_s)
        stc = prc
        for pi in range(1, min(5, w_s // 2 + 1)):
            for l_w in range(1, min(60, N_s - n - (w_s - 2 * pi))):
                half = n // 2
                den = 2.0 * log2_comb(half, pi) + log2_comb(N_s - n - l_w, w_s - 2 * pi)
                if den <= 0:
                    continue
                cv = (prc + log2_comb(N_s - n, w_s) - den) + max(log2_comb(half, pi), 2.0 * log2_comb(half, pi) - l_w)
                if cv < stc:
                    stc = cv
        if stc < best_cl_isd:
            best_cl_isd = stc
    best_pq_isd = 0.5 * max(0.0, best_cl_isd - a)

    cl_bkw = 1e9
    for b_cnt in range(2, 26):
        log_inv_bias = (2 ** (b_cnt - 1)) * (-math.log2(1.0 - 2.0 * p))
        s_need = 2.0 * log_inv_bias + math.log2(a)
        t_work = math.log2(b_cnt) + (n / float(b_cnt))
        bkw_c = max(s_need, t_work) + math.log2(n)
        if bkw_c < cl_bkw:
            cl_bkw = bkw_c
    pq_bkw = 0.5 * cl_bkw
    dp_vars_bits = int(math.floor(log2_comb(n, L_sum + 1)))

    delta_mid, delta_inv = 3.0 / 16.0, 15.0 / 64.0
    eps_maj_inv = sum(math.comb(ell, j) * (delta_inv ** j) * ((1 - delta_inv) ** (ell - j)) for j in range(h_maj, ell + 1))
    eps_maj_mid = sum(math.comb(ell_p, j) * (delta_mid ** j) * ((1 - delta_mid) ** (ell_p - j)) for j in range(h_p, ell_p + 1))
    p_ref = p + eps_maj_inv
    p_xor = p + 2.0 * eps_maj_inv
    p_nand = p + 2.0 * eps_maj_mid
    T_ind = (1 << (d_star + 1)) - 1
    kappa = 128

    def univ_fail_log2(p_op: float, delta_op: float, d_op: int, log_supp_op: int, k_op: int, T_ev: int) -> float:
        s_cap = min(k_op, int(math.floor(delta_op * n)))
        best = 1e18
        for s in range(1, s_cap + 1):
            t1 = s * math.log2(p_op)
            t2 = math.log2(T_ev) - log_supp_op
            log_term = log2_sum_exp([t1, t2])
            val = (d_op * n + kappa) / T_ev + log2_comb(n, s) + log_term - log2_comb(int(math.floor(delta_op * n)) + 1, s)
            if val < best:
                best = val
        return best

    fail_xor = univ_fail_log2(p_xor, delta_inv, 4, r_maj, k_maj, T_ind)
    fail_ref = univ_fail_log2(p_ref, delta_mid, 2, r_maj, k_maj, T_ind)
    fail_nand_stage = univ_fail_log2(p_nand, delta_inv, 4, r_nand, k_nand, T_ind)
    fail_mul = log2_sum_exp([fail_ref + 1.0, fail_nand_stage])

    # Each table evaluation scans both n-output polynomials U(x) and P(x) (2 * n * M coefficient MACs)
    log_eval_add_bin = 1.0 + a + logM_xor
    log_eval_mul_bin = 1.0 + a + log2_sum_exp([logM_ref + 1.0, logM_nand])
    log_eval_add_2blk = 1.0 + a + logM_2blk_xor
    log_eval_mul_2blk = 1.0 + a + log2_sum_exp([logM_2blk_ref + 1.0, logM_2blk_nand])
    log_eval_add_2blk_univ = 1.0 + a + logM_2blk8_xor
    log_eval_mul_2blk_univ = 1.0 + a + log2_sum_exp([logM_2blk8_ref + 1.0, logM_2blk8_nand])

    log_evk_bytes_bin = log2_sum_exp([(a - 3) + log2_sum_exp([logM_xor, logM_ref, logM_nand]), math.log2(96.0)])
    log_evk_bytes_2blk = log2_sum_exp([(a - 3) + log2_sum_exp([logM_2blk_xor, logM_2blk_ref, logM_2blk_nand]), math.log2(96.0)])
    log_evk_bytes_2blk_univ = log2_sum_exp([(a - 3) + log2_sum_exp([logM_2blk8_xor, logM_2blk8_ref, logM_2blk8_nand]), math.log2(96.0)])

    return {
        "schema_version": "section6_v2",
        "a": a,
        "n": n,
        "L_sum": L_sum,
        "h_mask": h_mask,
        "d_star": d_star,
        "D_star": D_star,
        "d_star_2blk_acyc": d_star_2blk,
        "D_star_2blk_acyc": D_star_2blk,
        "d_star_2blk_univ": d_star_2blk_univ,
        "D_star_2blk_univ": D_star_2blk_univ,
        "p_mask": p,
        "dp_vars_bits": dp_vars_bits,
        "cl_sec_bits": min(best_cl_isd, cl_bkw),
        "pq_sec_bits": min(best_pq_isd, pq_bkw),
        "cl_isd": best_cl_isd,
        "cl_bkw": cl_bkw,
        "pq_isd": best_pq_isd,
        "pq_bkw": pq_bkw,
        "log2_M_xor_bin": logM_xor,
        "log2_M_xor_2blk_acyc": logM_2blk_xor,
        "log2_M_xor_2blk_univ": logM_2blk8_xor,
        "log2_evk_in_bytes_bin": log_evk_in_bytes_bin,
        "log2_evk_in_bytes_2blk_acyc": log_evk_in_bytes_2blk,
        "log2_evk_in_bytes_2blk_univ": log_evk_in_bytes_2blk_univ,
        "log2_evk_bytes_bin": log_evk_bytes_bin,
        "log2_eval_add_macs_bin": log_eval_add_bin,
        "log2_eval_mul_macs_bin": log_eval_mul_bin,
        "log2_evk_bytes_2blk_acyc": log_evk_bytes_2blk,
        "log2_eval_add_macs_2blk_acyc": log_eval_add_2blk,
        "log2_eval_mul_macs_2blk_acyc": log_eval_mul_2blk,
        "log2_evk_bytes_2blk_univ": log_evk_bytes_2blk_univ,
        "log2_eval_add_macs_2blk_univ": log_eval_add_2blk_univ,
        "log2_eval_mul_macs_2blk_univ": log_eval_mul_2blk_univ,
        "log2_fail_add": fail_xor,
        "log2_fail_mul": fail_mul,
    }


# ---------------------------------------------------------------------------
# Fast Zero-Copy 64x64 Bit-Matrix Transpose & Seeded Row Expansion
# ---------------------------------------------------------------------------
TRANSPOSE_MASKS = [
    (1, np.uint64(0x5555555555555555)),
    (2, np.uint64(0x3333333333333333)),
    (4, np.uint64(0x0F0F0F0F0F0F0F0F)),
    (8, np.uint64(0x00FF00FF00FF00FF)),
    (16, np.uint64(0x0000FFFF0000FFFF)),
    (32, np.uint64(0x00000000FFFFFFFF)),
]


def transpose_64x64_blocks_inplace(x: np.ndarray) -> None:
    """In-place 64x64 bit-matrix transpose on C-contiguous array x of shape (M, 64) uint64."""
    M = x.shape[0]
    for shift, mask in TRANSPOSE_MASKS:
        s = np.uint64(shift)
        v = x.reshape(M, 64 // (2 * shift), 2, shift)
        u = v[:, :, 0, :]
        w = v[:, :, 1, :]
        t = ((u >> s) ^ w) & mask
        w ^= t
        u ^= (t << s)


def expand_a0_64rows_tiled(seed_a0: bytes, blk_idx: int, w_n0: int) -> np.ndarray:
    """Expand 64 rows of A_0 and transpose 64x64 blocks directly in C-contiguous (64, w_n0) layout."""
    x = np.empty((64, w_n0), dtype=np.uint64)
    base = blk_idx << 6
    prefix = seed_a0
    for r in range(64):
        raw = hashlib.shake_256(prefix + (base + r).to_bytes(4, "little")).digest(w_n0 * 8)
        x[r] = np.frombuffer(raw, dtype=np.uint64)
    for shift, mask in TRANSPOSE_MASKS:
        s = np.uint64(shift)
        v = x.reshape(64 // (2 * shift), 2, shift, w_n0)
        u = v[:, 0, :, :]
        w = v[:, 1, :, :]
        t = ((u >> s) ^ w) & mask
        w ^= t
        u ^= (t << s)
    return x


def expand_a0_single_row(seed_a0: bytes, row_idx: int, w_n0: int) -> np.ndarray:
    raw = hashlib.shake_256(seed_a0 + row_idx.to_bytes(4, "little")).digest(w_n0 * 8)
    return np.frombuffer(raw, dtype=np.uint64)


def sample_bernoulli_indices(rng: np.random.Generator, length: int, p: float) -> np.ndarray:
    k = int(rng.binomial(length, p))
    if k == 0:
        return np.empty(0, dtype=np.int64)
    return rng.choice(length, size=k, replace=False)


def keygen_client_fast_exact(n0: int, n: int, p0: float, rng: np.random.Generator) -> tuple[dict, dict]:
    """Exact row-seeded Dual Normal-Form LPN KeyGen(pk, sk)."""
    assert n0 % 64 == 0 and n % 64 == 0
    w_n0, w_n = n0 // 64, n // 64
    seed_a0 = rng.bytes(32)

    total_cells = n0 * n
    nnz_s = int(rng.binomial(total_cells, p0))
    flat_s = rng.choice(total_cells, size=nnz_s, replace=False)
    flat_s.sort()
    cols_j = (flat_s // n0).astype(np.int64)
    rows_k = (flat_s % n0).astype(np.int64)

    col_counts = np.bincount(cols_j, minlength=n)
    col_ptr = np.zeros(n + 1, dtype=np.int64)
    np.cumsum(col_counts, out=col_ptr[1:])
    non_empty_cols = np.flatnonzero(col_counts > 0)
    reduce_starts = col_ptr[non_empty_cols]

    rows_k_lo = rows_k & 63
    rows_k_hi = rows_k >> 6
    B_sliced = np.zeros((w_n0, n), dtype=np.uint64)
    for b_blk in range(w_n0):
        col_tiles = expand_a0_64rows_tiled(seed_a0, b_blk, w_n0)
        if len(non_empty_cols) > 0:
            B_sliced[b_blk, non_empty_cols] = np.bitwise_xor.reduceat(
                col_tiles[rows_k_lo, rows_k_hi], reduce_starts
            )

    nnz_e = int(rng.binomial(total_cells, p0))
    flat_e = rng.choice(total_cells, size=nnz_e, replace=False)
    e_row = flat_e // n
    e_col = flat_e % n
    np.bitwise_xor.at(B_sliced, (e_row >> 6, e_col), np.uint64(1) << (e_row & 63).astype(np.uint64))

    # Transpose B_sliced (w_n0, w_n, 64) in ONE single batched zero-copy call!
    b_blocks = B_sliced.reshape(w_n0 * w_n, 64).copy()
    transpose_64x64_blocks_inplace(b_blocks)
    # b_blocks now has shape (w_n0, w_n, 64) where [b_blk, word_c, r] is row (64*b_blk + r), word word_c!
    B0_rows = np.ascontiguousarray(b_blocks.reshape(w_n0, w_n, 64).transpose(0, 2, 1).reshape(n0, w_n))

    S_L_arr = np.frombuffer(rng.bytes(n * w_n * 8), dtype=np.uint64).reshape(n, w_n).copy()

    pk = {"seed_a0": seed_a0, "B0_rows": B0_rows, "n0": n0, "n": n, "p0": p0}
    sk = {
        "S0_rows_k": rows_k,
        "S0_non_empty": non_empty_cols,
        "S0_reduce_starts": reduce_starts,
        "S_L_rows": S_L_arr,
        "n0": n0,
        "n": n,
    }
    return pk, sk


def enc_fast_exact(pk: dict, b: int, rng: np.random.Generator) -> tuple[np.ndarray, np.ndarray]:
    n0, n, p0 = pk["n0"], pk["n"], pk["p0"]
    w_n0, w_n = n0 // 64, n // 64
    seed_a0 = pk["seed_a0"]
    B0_rows = pk["B0_rows"]

    xi_idx = sample_bernoulli_indices(rng, n0, p0)
    u_tilde = np.zeros(w_n0, dtype=np.uint64)
    for idx in xi_idx:
        u_tilde ^= expand_a0_single_row(seed_a0, int(idx), w_n0)

    eu_idx = sample_bernoulli_indices(rng, n0, p0)
    if len(eu_idx) > 0:
        np.bitwise_xor.at(u_tilde, eu_idx >> 6, np.uint64(1) << (eu_idx & 63).astype(np.uint64))

    if len(xi_idx) > 0:
        v_tilde = np.bitwise_xor.reduce(B0_rows[xi_idx], axis=0).copy()
    else:
        v_tilde = np.zeros(w_n, dtype=np.uint64)

    ev_idx = sample_bernoulli_indices(rng, n, p0)
    if len(ev_idx) > 0:
        np.bitwise_xor.at(v_tilde, ev_idx >> 6, np.uint64(1) << (ev_idx & 63).astype(np.uint64))

    if b:
        v_tilde ^= np.uint64(0xFFFFFFFFFFFFFFFF)
    return u_tilde, v_tilde


def dec_layer0_verify(sk: dict, ct0: tuple[np.ndarray, np.ndarray]) -> tuple[int, int]:
    u_tilde, v_tilde = ct0
    n = sk["n"]
    rows_k = sk["S0_rows_k"]
    non_empty = sk["S0_non_empty"]
    starts = sk["S0_reduce_starts"]

    u_bits_at_k = ((u_tilde[rows_k >> 6] >> (rows_k & 63).astype(np.uint64)) & np.uint64(1)).astype(np.uint8)
    sTu = np.zeros(n, dtype=np.uint8)
    if len(non_empty) > 0:
        sTu[non_empty] = np.bitwise_xor.reduceat(u_bits_at_k, starts)
    v_bits = np.unpackbits(v_tilde.view(np.uint8), bitorder="little")[:n]
    y = v_bits ^ sTu
    wt_y = int(np.sum(y))
    return (1 if wt_y > n // 2 else 0), wt_y


def dec_evaluated_real(S_L_rows: np.ndarray, u_packed: np.ndarray, v_packed: np.ndarray, n: int) -> int:
    u_bits = np.unpackbits(u_packed.view(np.uint8), bitorder="little")[:n]
    active = np.flatnonzero(u_bits)
    if len(active) > 0:
        y_packed = v_packed ^ np.bitwise_xor.reduce(S_L_rows[active], axis=0)
    else:
        y_packed = v_packed
    wt_y = int(POPCOUNT_LUT[y_packed.view(np.uint8)].sum())
    return 1 if wt_y > (n >> 1) else 0


# ---------------------------------------------------------------------------
# Part 2: End-to-End Materialized Full-ANF Prototype at n = 4 (a = 2)
# ---------------------------------------------------------------------------
def fast_mobius_anf_u8(tt: np.ndarray, m: int) -> np.ndarray:
    anf = tt.copy()
    for bit in range(m):
        step = 1 << bit
        v = anf.reshape(-1, 2, step, anf.shape[1])
        v[:, 1, :, :] ^= v[:, 0, :, :]
    return anf


def build_bounded_monomial_masks(m: int, D: int) -> np.ndarray:
    masks = []
    for deg in range(D + 1):
        for comb in itertools.combinations(range(m), deg):
            mask = 0
            for idx in comb:
                mask |= 1 << idx
            masks.append(mask)
    return np.array(masks, dtype=np.int32)


def sample_product_rm_anf_degree1_factors(m: int, h_mask: int, L_sum: int, n_out: int,
                                          top_masks: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """Fast exact ANF of E(x) = sum_{nu=1}^{L_sum} prod_{tau=1}^{h_mask} Q_{nu,tau}(x) for d^* = 1!

    Since d^* = 1, each Q_{nu,tau}(x) = c_0 + sum_{i=1}^m c_i x_i is affine!
    Evaluating h_mask affine forms on 2^m points by gray-code / bitwise popcount takes 10x less
    time than h_mask full 2^m Mobius transforms!
    """
    N = 1 << m
    idx = np.arange(N, dtype=np.uint32)
    E_tt = np.zeros((N, n_out), dtype=np.uint8)
    for _ in range(L_sum):
        prod_tt = np.ones((N, n_out), dtype=np.uint8)
        for _ in range(h_mask):
            for col in range(n_out):
                c0 = int(rng.integers(0, 2))
                c_mask = int(rng.integers(0, N))
                anded = idx & np.uint32(c_mask)
                # 32-bit parity via LUT on 3 bytes (since m <= 22 < 24!)
                b0 = POPCOUNT_LUT[anded & 0xFF]
                b1 = POPCOUNT_LUT[(anded >> 8) & 0xFF]
                b2 = POPCOUNT_LUT[(anded >> 16) & 0xFF]
                q_col = ((b0 + b1 + b2 + c0) & 1).astype(np.uint8)
                prod_tt[:, col] &= q_col
        E_tt ^= prod_tt
    E_anf = fast_mobius_anf_u8(E_tt, m)
    return E_anf[top_masks].copy()


def expand_u_anf_from_seed(seed_u: bytes, n_in_cols: int, top_masks: np.ndarray) -> np.ndarray:
    M = len(top_masks)
    n_bytes = (M * n_in_cols + 7) // 8
    raw = hashlib.shake_256(seed_u).digest(n_bytes)
    bits = np.unpackbits(np.frombuffer(raw, dtype=np.uint8), bitorder="little")[: M * n_in_cols]
    return bits.reshape(M, n_in_cols)


def eval_anf_table(coeff_matrix: np.ndarray, top_masks: np.ndarray, x_mask: int) -> np.ndarray:
    active = (top_masks & x_mask) == top_masks
    return (np.sum(coeff_matrix[active], axis=0) & 1).astype(np.uint8)


def prototype_n4_build_and_bench() -> dict:
    a, n = 2, 4
    N0_toy = 64
    p0_toy = 0.015
    ell = 3
    h_mask, L_sum = 6, 1
    d_star, D_star = 1, 6

    m_ref, m_xor, m_nand = 14, 22, 18
    masks_ref_D = build_bounded_monomial_masks(m_ref, D_star)
    masks_xor_D = build_bounded_monomial_masks(m_xor, D_star)
    masks_nand_D = build_bounded_monomial_masks(m_nand, D_star)

    def build_z_table_1input(S: np.ndarray) -> np.ndarray:
        N = 1 << m_ref
        idx = np.arange(N, dtype=np.int32)
        u = ((idx[:, None] >> np.arange(4)) & 1).astype(np.uint8)
        v = ((idx[:, None] >> (4 + np.arange(4))) & 1).astype(np.uint8)
        y = v ^ (u @ S % 2).astype(np.uint8)
        ar = np.arange(N)
        z0 = y[ar, (idx >> 8) & 3]
        z1 = y[ar, (idx >> 10) & 3]
        z2 = y[ar, (idx >> 12) & 3]
        maj = ((z0 & z1) ^ (z0 & z2) ^ (z1 & z2))[:, None]
        return np.repeat(maj, 4, axis=1).astype(np.uint8)

    def build_fxor_table(S: np.ndarray) -> np.ndarray:
        N = 1 << m_xor
        idx = np.arange(N, dtype=np.int32)
        u0 = ((idx[:, None] >> np.arange(4)) & 1).astype(np.uint8)
        v0 = ((idx[:, None] >> (4 + np.arange(4))) & 1).astype(np.uint8)
        u1 = ((idx[:, None] >> (8 + np.arange(4))) & 1).astype(np.uint8)
        v1 = ((idx[:, None] >> (12 + np.arange(4))) & 1).astype(np.uint8)
        y0 = v0 ^ (u0 @ S % 2).astype(np.uint8)
        y1 = v1 ^ (u1 @ S % 2).astype(np.uint8)
        w0, w1, w2 = (idx >> 16) & 3, (idx >> 18) & 3, (idx >> 20) & 3
        ar = np.arange(N)
        m0 = (y0[ar, w0] & y0[ar, w1]) ^ (y0[ar, w0] & y0[ar, w2]) ^ (y0[ar, w1] & y0[ar, w2])
        m1 = (y1[ar, w0] & y1[ar, w1]) ^ (y1[ar, w0] & y1[ar, w2]) ^ (y1[ar, w1] & y1[ar, w2])
        return np.repeat((m0 ^ m1)[:, None], 4, axis=1).astype(np.uint8)

    def build_fnand_table(S_mid: np.ndarray) -> np.ndarray:
        N = 1 << m_nand
        idx = np.arange(N, dtype=np.int32)
        u0 = ((idx[:, None] >> np.arange(4)) & 1).astype(np.uint8)
        v0 = ((idx[:, None] >> (4 + np.arange(4))) & 1).astype(np.uint8)
        u1 = ((idx[:, None] >> (8 + np.arange(4))) & 1).astype(np.uint8)
        v1 = ((idx[:, None] >> (12 + np.arange(4))) & 1).astype(np.uint8)
        y0 = v0 ^ (u0 @ S_mid % 2).astype(np.uint8)
        y1 = v1 ^ (u1 @ S_mid % 2).astype(np.uint8)
        w0 = (idx >> 16) & 3
        ar = np.arange(N)
        nand_bit = (1 ^ (y0[ar, w0] & y1[ar, w0]))[:, None]
        return np.repeat(nand_bit, 4, axis=1).astype(np.uint8)

    def build_single_evk_component(F_tt: np.ndarray, m_var: int, S_out: np.ndarray,
                                   top_masks: np.ndarray, rng: np.random.Generator) -> dict:
        F_anf_full = fast_mobius_anf_u8(F_tt, m_var)
        F_top = F_anf_full[top_masks]
        seed_u = rng.bytes(32)
        U_top = expand_u_anf_from_seed(seed_u, n, top_masks)
        E_top = sample_product_rm_anf_degree1_factors(m_var, h_mask, L_sum, n, top_masks, rng)
        US_top = (U_top @ S_out) & 1
        P_top = (US_top ^ F_top ^ E_top).astype(np.uint8)
        return {"seed_u": seed_u, "U_top": U_top, "P_top": P_top, "masks": top_masks}

    def full_keygen_n4(rng: np.random.Generator) -> tuple[dict, dict, dict]:
        S0 = rng.integers(0, 2, size=(n, n), dtype=np.uint8)
        S_mid = rng.integers(0, 2, size=(n, n), dtype=np.uint8)
        S1 = rng.integers(0, 2, size=(n, n), dtype=np.uint8)
        A0 = rng.integers(0, 2, size=(N0_toy, n), dtype=np.uint8)
        E0 = (rng.random((N0_toy, n)) < p0_toy).astype(np.uint8)
        B0 = (A0 @ S0 ^ E0) & 1

        K_ref = build_single_evk_component(build_z_table_1input(S0), m_ref, S_mid, masks_ref_D, rng)
        K_xor = build_single_evk_component(build_fxor_table(S0), m_xor, S1, masks_xor_D, rng)
        K_nand = build_single_evk_component(build_fnand_table(S_mid), m_nand, S1, masks_nand_D, rng)
        return {"A0": A0, "B0": B0}, {"K_ref": K_ref, "K_xor": K_xor, "K_nand": K_nand}, {"S0": S0, "S1": S1}

    def enc_n4(pk: dict, b: int, rng: np.random.Generator) -> tuple[np.ndarray, np.ndarray]:
        xi = (rng.random(N0_toy) < p0_toy).astype(np.uint8)
        u = (pk["A0"].T @ xi) & 1
        v = ((pk["B0"].T @ xi) ^ (b * np.ones(n, dtype=np.uint8))) & 1
        return u.astype(np.uint8), v.astype(np.uint8)

    def dec_n4(S: np.ndarray, ct: tuple[np.ndarray, np.ndarray]) -> int:
        u, v = ct
        y = (v ^ (S.T @ u)) & 1
        return 1 if int(np.sum(y)) >= 2 else 0

    def pack_bits_to_int(bits: np.ndarray) -> int:
        val = 0
        for idx, b_val in enumerate(bits):
            if b_val:
                val |= 1 << idx
        return val

    def eval_add_n4(K_xor: dict, ct0: tuple[np.ndarray, np.ndarray],
                    ct1: tuple[np.ndarray, np.ndarray], rng: np.random.Generator) -> tuple[np.ndarray, np.ndarray]:
        rho = rng.integers(0, 2, size=6, dtype=np.uint8)
        x_mask = pack_bits_to_int(np.concatenate([ct0[0], ct0[1], ct1[0], ct1[1], rho]))
        return eval_anf_table(K_xor["U_top"], K_xor["masks"], x_mask), eval_anf_table(K_xor["P_top"], K_xor["masks"], x_mask)

    def eval_mul_n4(K_ref: dict, K_nand: dict, ct0: tuple[np.ndarray, np.ndarray],
                    ct1: tuple[np.ndarray, np.ndarray], rng: np.random.Generator) -> tuple[np.ndarray, np.ndarray]:
        ref_cts = []
        for ct_in in (ct0, ct1):
            rho_r = rng.integers(0, 2, size=6, dtype=np.uint8)
            xr_mask = pack_bits_to_int(np.concatenate([ct_in[0], ct_in[1], rho_r]))
            ref_cts.append((eval_anf_table(K_ref["U_top"], K_ref["masks"], xr_mask),
                            eval_anf_table(K_ref["P_top"], K_ref["masks"], xr_mask)))
        rho_n = rng.integers(0, 2, size=2, dtype=np.uint8)
        xn_mask = pack_bits_to_int(np.concatenate([ref_cts[0][0], ref_cts[0][1], ref_cts[1][0], ref_cts[1][1], rho_n]))
        u_out = eval_anf_table(K_nand["U_top"], K_nand["masks"], xn_mask)
        v_and = eval_anf_table(K_nand["P_top"], K_nand["masks"], xn_mask) ^ np.ones(n, dtype=np.uint8)
        return u_out, v_and

    rng = np.random.default_rng(20260601)
    _ = full_keygen_n4(rng)
    t_kg = []
    pk, evk, sk = None, None, None
    for _ in range(5):
        t0 = time.perf_counter()
        pk, evk, sk = full_keygen_n4(rng)
        t_kg.append(time.perf_counter() - t0)

    S_mid2 = rng.integers(0, 2, size=(n, n), dtype=np.uint8)
    S2 = rng.integers(0, 2, size=(n, n), dtype=np.uint8)
    K_ref2 = build_single_evk_component(build_z_table_1input(sk["S1"]), m_ref, S_mid2, masks_ref_D, rng)
    K_nand2 = build_single_evk_component(build_fnand_table(S_mid2), m_nand, S2, masks_nand_D, rng)

    for _ in range(10):
        _ = enc_n4(pk, 1, rng)
    t_enc, enc_ok, fresh_cts = [], 0, []
    for i in range(101):
        b_in = i & 1
        t0 = time.perf_counter()
        ct = enc_n4(pk, b_in, rng)
        t_enc.append(time.perf_counter() - t0)
        fresh_cts.append((ct, b_in))
        if dec_n4(sk["S0"], ct) == b_in:
            enc_ok += 1

    sample_ct = fresh_cts[0][0]
    for _ in range(10):
        _ = dec_n4(sk["S0"], sample_ct)
    t_dec, dec_ok = [], 0
    for ct_i, b_in in fresh_cts:
        t0 = time.perf_counter()
        b_out = dec_n4(sk["S0"], ct_i)
        t_dec.append(time.perf_counter() - t0)
        if b_out == b_in:
            dec_ok += 1

    for _ in range(5):
        _ = eval_add_n4(evk["K_xor"], sample_ct, sample_ct, rng)
    t_add, add_ok = [], 0
    for i in range(101):
        b0, b1 = i & 1, (i >> 1) & 1
        c0, c1 = enc_n4(pk, b0, rng), enc_n4(pk, b1, rng)
        t0 = time.perf_counter()
        c_add = eval_add_n4(evk["K_xor"], c0, c1, rng)
        t_add.append(time.perf_counter() - t0)
        if dec_n4(sk["S1"], c_add) == (b0 ^ b1):
            add_ok += 1

    for _ in range(5):
        _ = eval_mul_n4(evk["K_ref"], evk["K_nand"], sample_ct, sample_ct, rng)
    t_mul, mul_ok = [], 0
    for i in range(101):
        b0, b1 = i & 1, (i >> 1) & 1
        c0, c1 = enc_n4(pk, b0, rng), enc_n4(pk, b1, rng)
        t0 = time.perf_counter()
        c_mul = eval_mul_n4(evk["K_ref"], evk["K_nand"], c0, c1, rng)
        t_mul.append(time.perf_counter() - t0)
        if dec_n4(sk["S1"], c_mul) == (b0 & b1):
            mul_ok += 1

    for _ in range(5):
        ca = eval_add_n4(evk["K_xor"], sample_ct, sample_ct, rng)
        cb = eval_add_n4(evk["K_xor"], sample_ct, sample_ct, rng)
        _ = eval_mul_n4(K_ref2, K_nand2, ca, cb, rng)
    t_ckt, ckt_ok = [], 0
    for i in range(101):
        b0, b1, b2, b3 = i & 1, (i >> 1) & 1, (i >> 2) & 1, (i >> 3) & 1
        c0, c1, c2, c3 = enc_n4(pk, b0, rng), enc_n4(pk, b1, rng), enc_n4(pk, b2, rng), enc_n4(pk, b3, rng)
        t0 = time.perf_counter()
        w_left = eval_add_n4(evk["K_xor"], c0, c1, rng)
        w_right = eval_add_n4(evk["K_xor"], c2, c3, rng)
        c_out = eval_mul_n4(K_ref2, K_nand2, w_left, w_right, rng)
        t_ckt.append(time.perf_counter() - t0)
        if dec_n4(S2, c_out) == ((b0 ^ b1) & (b2 ^ b3)):
            ckt_ok += 1

    evk_xor_bytes = 32 + (len(masks_xor_D) * n + 7) // 8
    evk_ref_bytes = 32 + (len(masks_ref_D) * n + 7) // 8
    evk_nand_bytes = 32 + (len(masks_nand_D) * n + 7) // 8

    return {
        "params": {
            "n": n,
            "a": a,
            "D_star": D_star,
            "m_ref": m_ref,
            "m_xor": m_xor,
            "m_nand": m_nand,
            "M_ref": int(len(masks_ref_D)),
            "M_xor": int(len(masks_xor_D)),
            "M_nand": int(len(masks_nand_D)),
            "pk_bytes": 32 + (N0_toy * n + 7) // 8,
            "sk_bytes": (n * n + 7) // 8,
            "ct_bytes": (2 * n + 7) // 8,
            "ct_bits": 2 * n,
            "evk_xor_bytes": evk_xor_bytes,
            "evk_ref_bytes": evk_ref_bytes,
            "evk_nand_bytes": evk_nand_bytes,
            "evk_level_bytes": evk_xor_bytes + evk_ref_bytes + evk_nand_bytes,
        },
        "timings": {
            "keygen_level": summary_stats_ms(t_kg),
            "enc": summary_stats_ms(t_enc),
            "dec": summary_stats_ms(t_dec),
            "eval_add": summary_stats_ms(t_add),
            "eval_mul": summary_stats_ms(t_mul),
            "eval_mixed_circuit": summary_stats_ms(t_ckt),
        },
        "accuracy": {
            "enc_acc": enc_ok / 101.0,
            "dec_acc": dec_ok / 101.0,
            "add_acc": add_ok / 101.0,
            "mul_acc": mul_ok / 101.0,
            "mixed_circuit_acc": ckt_ok / 101.0,
        },
    }


def bench_128bit_tier(label: str, a: int, n0: int, kg_repeats: int) -> dict:
    n = 1 << a
    p0 = 1.0 / (4.0 * math.sqrt(n0))
    rng = np.random.default_rng(20260700 + a)

    cl_tr, cl_ops, pq_tr, pq_ops = layer0_stern_isd_bits(n0, a, p0)
    evk_info = evk_security_and_costs(a, n0=n0)

    pk, sk = keygen_client_fast_exact(n0, n, p0, rng)
    t_kg = []
    for _ in range(kg_repeats):
        t0 = time.perf_counter()
        pk, sk = keygen_client_fast_exact(n0, n, p0, rng)
        t_kg.append(time.perf_counter() - t0)

    for _ in range(5):
        _ = enc_fast_exact(pk, 0, rng)
    t_enc, enc_ok, max_err_frac = [], 0, 0.0
    for i in range(31):
        b_in = i & 1
        t0 = time.perf_counter()
        ct0 = enc_fast_exact(pk, b_in, rng)
        t_enc.append(time.perf_counter() - t0)
        b_dec, wt_y = dec_layer0_verify(sk, ct0)
        err_cnt = wt_y if b_in == 0 else (n - wt_y)
        max_err_frac = max(max_err_frac, err_cnt / n)
        if b_dec == b_in:
            enc_ok += 1

    w_n = n // 64
    t_dec, dec_ok = [], 0
    for i in range(36):
        b_in = i & 1
        u_p = np.frombuffer(rng.bytes(w_n * 8), dtype=np.uint64).copy()
        u_bits = np.unpackbits(u_p.view(np.uint8), bitorder="little")[:n]
        active = np.flatnonzero(u_bits)
        sTu = np.bitwise_xor.reduce(sk["S_L_rows"][active], axis=0) if len(active) > 0 else np.zeros(w_n, dtype=np.uint64)
        e_p = np.zeros(w_n, dtype=np.uint64)
        err_idx = rng.choice(n, size=int(0.10 * n), replace=False)
        np.bitwise_xor.at(e_p, err_idx >> 6, np.uint64(1) << (err_idx & 63).astype(np.uint64))
        v_p = sTu ^ e_p ^ (np.uint64(0xFFFFFFFFFFFFFFFF) if b_in else np.uint64(0))
        t0 = time.perf_counter()
        b_out = dec_evaluated_real(sk["S_L_rows"], u_p, v_p, n)
        dt = time.perf_counter() - t0
        if i >= 5:
            t_dec.append(dt)
            if b_out == b_in:
                dec_ok += 1

    assert enc_ok == 31 and dec_ok == 31, f"Decryption verification failed: {enc_ok}/31, {dec_ok}/31"

    return {
        "label": label,
        "a": a,
        "n": n,
        "n0": n0,
        "p0": p0,
        "layer0_cl_trials_bits": cl_tr,
        "layer0_cl_ops_bits": cl_ops,
        "layer0_pq_trials_bits": pq_tr,
        "layer0_pq_ops_bits": pq_ops,
        "pk_mib": (n0 * n) / (8.0 * 1024.0 * 1024.0),
        "sk_kib": (n * n) / (8.0 * 1024.0),
        "ct_eval_bytes": (2 * n) // 8,
        "ct_fresh_kib": (n0 + n) / (8.0 * 1024.0),
        "max_fresh_err_frac": max_err_frac,
        "client_timings": {
            "keygen_pk_sk": summary_stats_ms(t_kg),
            "enc": summary_stats_ms(t_enc),
            "dec": summary_stats_ms(t_dec),
        },
        "current_evk_and_eval": evk_info,
    }


def main() -> None:
    refresh_only = "--refresh-analytics" in sys.argv
    out_path = OUT_JSON
    for idx, arg in enumerate(sys.argv[1:], start=1):
        if arg == "--out" and idx < len(sys.argv) - 1:
            out_path = Path(sys.argv[idx + 1])

    existing: dict = {}
    if OUT_JSON.exists():
        existing = partition_derived_records(json.loads(OUT_JSON.read_text(encoding="utf-8")))

    reused_timings = bool(
        refresh_only
        and existing
        and all(k in existing for k in ("prototype_n4", "tier_128_classical", "tier_128_pq"))
    )
    if reused_timings:
        proto_n4 = existing["prototype_n4"]
        tier_cl128 = dict(existing["tier_128_classical"])
        tier_cl128["current_evk_and_eval"] = evk_security_and_costs(11, n0=tier_cl128["n0"])
        tier_pq128 = dict(existing["tier_128_pq"])
        tier_pq128["current_evk_and_eval"] = evk_security_and_costs(12, n0=tier_pq128["n0"])
        fresh_host_env = None
    else:
        fresh_host_env = probe_host_environment(
            ram_gib_fn=get_ram_gib,
            platform_mod=platform,
            numpy_version=np.__version__,
            threads=1,
        )
        print("[1/3] Running materialized full-ANF toy gate-table prototype at n = 4...", flush=True)
        proto_n4 = prototype_n4_build_and_bench()
        print(f"  n=4 KeyGen: {proto_n4['timings']['keygen_level']['median_ms']:.2f} ms", flush=True)
        print(f"  n=4 Enc / Dec / Add / Mul / Circuit (ms): "
              f"{proto_n4['timings']['enc']['median_ms']:.4f} / "
              f"{proto_n4['timings']['dec']['median_ms']:.4f} / "
              f"{proto_n4['timings']['eval_add']['median_ms']:.3f} / "
              f"{proto_n4['timings']['eval_mul']['median_ms']:.3f} / "
              f"{proto_n4['timings']['eval_mixed_circuit']['median_ms']:.3f}", flush=True)
        print("  n=4 Accuracies:", proto_n4["accuracy"], flush=True)

        print("[2/3] Running 128-bit Classical client benchmark (a = 11, n = 2,048, n_0 = 131,072)...", flush=True)
        tier_cl128 = bench_128bit_tier("128-bit Classical", a=11, n0=131072, kg_repeats=3)
        print(f"  128-Cl KeyGen / Enc / Dec (ms): "
              f"{tier_cl128['client_timings']['keygen_pk_sk']['median_ms']:.2f} / "
              f"{tier_cl128['client_timings']['enc']['median_ms']:.3f} / "
              f"{tier_cl128['client_timings']['dec']['median_ms']:.4f}", flush=True)

        print("[3/3] Running 128-bit Post-Quantum client benchmark (a = 12, n = 4,096, n_0 = 524,288)...", flush=True)
        tier_pq128 = bench_128bit_tier("128-bit Post-Quantum", a=12, n0=524288, kg_repeats=3)
        print(f"  128-PQ KeyGen / Enc / Dec (ms): "
              f"{tier_pq128['client_timings']['keygen_pk_sk']['median_ms']:.2f} / "
              f"{tier_pq128['client_timings']['enc']['median_ms']:.3f} / "
              f"{tier_pq128['client_timings']['dec']['median_ms']:.4f}", flush=True)

    out = assemble_bench_output(
        existing,
        tier_cl128=tier_cl128,
        tier_pq128=tier_pq128,
        proto_n4=proto_n4,
        crossover_preview={
            "a15": evk_security_and_costs(15, n0=1 << 26),
            "a16": evk_security_and_costs(16, n0=1 << 28),
            "a17": evk_security_and_costs(17, n0=1 << 30),
        },
        reuse_timings=reused_timings,
        host_env=fresh_host_env,
    )
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}", flush=True)


if __name__ == "__main__":
    main()
