#!/usr/bin/env python3
"""Standalone deterministic generator of results.tex from verified local JSON logs
and exact even-d*, cubic-L_sum = ceil(a^3 / 4) analytical formulas."""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

_SCRIPT_DIR = Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

from bench_records import normalize_environment_record, partition_derived_records

PAPER_DIR = _SCRIPT_DIR.parent
OUT_TEX = PAPER_DIR / "results.tex"


def fmt_int(n: int) -> str:
    return f"{n:,}".replace(",", "{,}")


def fmt_f2(x: float) -> str:
    return f"{x:.2f}"


def fmt_f1(x: float) -> str:
    return f"{x:.1f}"


def fmt_floor1(x: float) -> str:
    return f"{math.floor(x * 10.0) / 10.0:.1f}"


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


def layer0_stern_isd_bits(n0: int, a: int, p0: float) -> tuple[float, float]:
    best_cl_ops = 1e9
    best_pq_ops = 1e9
    lin_alg_word = 2.0 * math.log2(max(n0, 2)) - 6.0
    lin_alg_rev = 2.0 * math.log2(max(n0, 2))
    for l_win in range(0, 120, 2):
        half = (n0 + l_win) // 2
        for c in range(0, 18):
            log_p_half = log2_comb(half, c) + c * math.log2(p0) + (half - c) * math.log2(1.0 - p0)
            log_p1 = 2.0 * log_p_half
            log_L = log2_comb(half, c) if c > 0 else 0.0
            for m_t in range(0, a + 1):
                cl_iters = max(0.0, -log_p1 - m_t)
                cl_work = cl_iters + max(lin_alg_word, log_L + m_t, 2.0 * log_L + m_t - l_win)
                if cl_work < best_cl_ops:
                    best_cl_ops = cl_work
            pq_iters = 0.5 * max(0.0, -log_p1 - a)
            pq_work = pq_iters + max(lin_alg_rev, 0.5 * log_L, log_L - 0.5 * l_win)
            if pq_work < best_pq_ops:
                best_pq_ops = pq_work
    return best_cl_ops, best_pq_ops


def compute_tier(a: int, n0: int) -> dict[str, float | int]:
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

    logM_ref = log2_rm_dim(D_star, 2 * n + r_maj)
    logM_xor = log2_rm_dim(D_star, 4 * n + r_maj)
    logM_nand = log2_rm_dim(D_star, 4 * n + r_nand)
    logM_in_bin = log2_rm_dim(D_star, n0 + n + r_maj)

    n1 = 1 << ((a + 1) // 2)
    n2 = 1 << (a // 2)
    r_2b_maj = ell * n * (n1 + n2)
    r_2b_nand = ell_p * n * (n1 + n2)

    D_2b4 = 4 * h_mask
    D_2b8 = 8 * h_mask
    logM_2b4_ref = log2_rm_dim(D_2b4, 2 * n + r_2b_maj)
    logM_2b4_xor = log2_rm_dim(D_2b4, 4 * n + r_2b_maj)
    logM_2b4_nand = log2_rm_dim(D_2b4, 4 * n + r_2b_nand)
    logM_in_2b4 = log2_rm_dim(D_2b4, n0 + n + r_2b_maj)

    logM_2b8_ref = log2_rm_dim(D_2b8, 2 * n + r_2b_maj)
    logM_2b8_xor = log2_rm_dim(D_2b8, 4 * n + r_2b_maj)
    logM_2b8_nand = log2_rm_dim(D_2b8, 4 * n + r_2b_nand)
    logM_in_2b8 = log2_rm_dim(D_2b8, n0 + n + r_2b_maj)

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

    p0 = 1.0 / (4.0 * math.sqrt(n0))
    l0_cl, l0_pq = layer0_stern_isd_bits(n0, a, p0)
    dp_bits = log2_comb(n, L_sum + 1)

    delta_mid, delta_inv = 3.0 / 16.0, 15.0 / 64.0
    eps_maj_inv = sum(math.comb(ell, j) * (delta_inv ** j) * ((1 - delta_inv) ** (ell - j)) for j in range(h_maj, ell + 1))
    eps_maj_mid = sum(math.comb(ell_p, j) * (delta_mid ** j) * ((1 - delta_mid) ** (ell_p - j)) for j in range(h_p, ell_p + 1))
    p_ref = p + eps_maj_inv
    p_xor = p + 2.0 * eps_maj_inv
    p_nand = p + 2.0 * eps_maj_mid
    kappa = 128

    def best_univ(p_op: float, delta_op: float, d_op: int, log_supp_op: int, k_op: int, T_ind: int) -> float:
        s_cap = int(math.floor(delta_op * n))
        th = s_cap + 1
        best = 1e9
        for s in range(1, min(k_op, s_cap) + 1):
            t1 = s * math.log2(p_op)
            t2 = math.log2(T_ind) - float(log_supp_op)
            log_term = log2_sum_exp([t1, t2])
            v = (d_op * n + kappa) / float(T_ind) + log2_comb(n, s) + log_term - log2_comb(th, s)
            if v < best:
                best = v
        return best

    T_bin = (1 << (d_star + 1)) - 1
    u_ref_bin = best_univ(p_ref, delta_mid, 2, r_maj, k_maj, T_bin)
    u_xor_bin = best_univ(p_xor, delta_inv, 4, r_maj, k_maj, T_bin)
    u_nand_bin = log2_sum_exp([u_ref_bin + 1.0, best_univ(p_nand, delta_inv, 4, r_nand, k_nand, T_bin)])

    T_2b8 = (1 << 9) - 1
    log_supp_2b_maj = ell * n * a
    log_supp_2b_nand = ell_p * n * a
    u_ref_2b8 = best_univ(p_ref, delta_mid, 2, log_supp_2b_maj, n, T_2b8)
    u_xor_2b8 = best_univ(p_xor, delta_inv, 4, log_supp_2b_maj, n, T_2b8)
    u_nand_2b8 = log2_sum_exp([u_ref_2b8 + 1.0, best_univ(p_nand, delta_inv, 4, log_supp_2b_nand, n, T_2b8)])

    k_bin = a + 1 if D_star >= a + 1 else next(k for k in range(a + 1, 4 * n) if log2_rm_dim(D_star, k) > a)
    fb_bin = L_sum * (2.0 ** log2_rm_dim(d_star, k_bin))
    k_2b4 = next(k for k in range(a + 1, r_2b_maj) if log2_rm_dim(D_2b4, k) > a)
    fb_2b4 = L_sum * (2.0 ** log2_rm_dim(4, k_2b4))

    return {
        "a": a, "n": n, "n0": n0, "L_sum": L_sum, "h_mask": h_mask, "p": p,
        "d_star": d_star, "D_star": D_star, "D_2b4": D_2b4, "D_2b8": D_2b8,
        "l0_cl": l0_cl, "l0_pq": l0_pq,
        "cl_isd": best_cl_isd, "cl_bkw": cl_bkw, "pq_isd": best_pq_isd, "pq_bkw": pq_bkw,
        "pq_min_all": min(l0_pq, best_pq_isd, pq_bkw, dp_bits),
        "dp_bits": dp_bits, "fb_bin": fb_bin, "fb_2b4": fb_2b4,
        "evk_bin": log2_sum_exp([(a - 3) + log2_sum_exp([logM_xor, logM_ref, logM_nand]), math.log2(96.0)]),
        "kin_bin": log2_sum_exp([(a - 3) + logM_in_bin, 5.0]),
        "add_bin": 1.0 + a + logM_xor,
        "mul_bin": 1.0 + a + log2_sum_exp([logM_ref + 1.0, logM_nand]),
        "evk_2b4": log2_sum_exp([(a - 3) + log2_sum_exp([logM_2b4_xor, logM_2b4_ref, logM_2b4_nand]), math.log2(96.0)]),
        "kin_2b4": log2_sum_exp([(a - 3) + logM_in_2b4, 5.0]),
        "add_2b4": 1.0 + a + logM_2b4_xor,
        "mul_2b4": 1.0 + a + log2_sum_exp([logM_2b4_ref + 1.0, logM_2b4_nand]),
        "evk_2b8": log2_sum_exp([(a - 3) + log2_sum_exp([logM_2b8_xor, logM_2b8_ref, logM_2b8_nand]), math.log2(96.0)]),
        "kin_2b8": log2_sum_exp([(a - 3) + logM_in_2b8, 5.0]),
        "add_2b8": 1.0 + a + logM_2b8_xor,
        "mul_2b8": 1.0 + a + log2_sum_exp([logM_2b8_ref + 1.0, logM_2b8_nand]),
        "u_xor_bin": abs(u_xor_bin), "u_mul_bin": abs(u_nand_bin),
        "u_xor_2b8": abs(u_xor_2b8), "u_mul_2b8": abs(u_nand_2b8),
    }


def main() -> None:
    fhe_res = json.loads((PAPER_DIR / "results_fhe.json").read_text(encoding="utf-8"))
    cb = json.loads((PAPER_DIR / "results_clean_bench.json").read_text(encoding="utf-8"))

    lines = [
        "% Auto-generated by scripts/gen_results_macros.py from verified JSON logs and exact even-d* formulas.",
        "% Do not edit numbers manually.",
    ]

    def add(name: str, val: str) -> None:
        lines.append(f"\\newcommand{{\\{name}}}{{{val}}}")

    dfhe = fhe_res["deep_circular_fhe_multihop_4096layers"]
    add("ResGtRadius", str(dfhe["invariant_limit"]))
    add("ResFheDeepLSum", str(dfhe["L_sum"]))
    add("ResFheDeepHMask", str(dfhe["h_mask"]))
    add("ResFheDeepLayers", fmt_int(dfhe["sequential_circuit_depth"]))
    add("ResFheDeepNandGates", fmt_int(dfhe["nand_table_queries"]))
    add("ResFheDeepXorGates", fmt_int(dfhe["xor_table_queries"]))
    add("ResFheDeepRefCalls", fmt_int(dfhe["ref_table_queries"]))
    add("ResFheDeepTotalCalls", fmt_int(dfhe["total_table_queries"]))
    add("ResFheDeepMeanErr", fmt_f2(dfhe["mean_wire_errors"]))
    add("ResFheDeepMaxErr", str(dfhe["max_wire_errors"]))
    add("ResFheDeepWrong", str(dfhe["wrong_decryptions"]))

    by_n_wal = {row["n"]: row for row in fhe_res["wallace_bootstrapping_depths"]}
    add("ResBootDepthSixtyFour", str(by_n_wal[64]["total_boot_depth"]))
    add("ResBootDepthTwoFiftySix", str(by_n_wal[256]["total_boot_depth"]))
    add("ResBootDepthTen", str(by_n_wal[1024]["total_boot_depth"]))
    add("ResBootDepthEleven", str(by_n_wal[2048]["total_boot_depth"]))

    env = normalize_environment_record(cb.get("environment"))
    ram_val = env["ram_gib"]
    ram_tex = fmt_f1(float(ram_val)) if isinstance(ram_val, (int, float)) and not isinstance(ram_val, bool) else str(ram_val)
    add("ResBenchCpu", str(env["cpu"]))
    add("ResBenchRamGib", ram_tex)
    add("ResBenchOs", str(env["os"]))
    add("ResBenchPython", str(env["python"]))
    add("ResBenchNumpy", str(env["numpy"]))

    tcl = cb["tier_128_classical"]
    tpq = cb["tier_128_pq"]

    t11 = compute_tier(11, 1 << 17)
    t12 = compute_tier(12, 1 << 19)
    t15 = compute_tier(15, 1 << 26)
    t16 = compute_tier(16, 1 << 28)
    t17 = compute_tier(17, 1 << 30)

    # Measured client timings (Layer 0 pk/sk/Enc/Dec depend only on (n, n0, p0))
    add("ResNEleven", fmt_int(int(t11["n"])))
    add("ResClTierNZero", fmt_int(int(t11["n0"])))
    add("ResClTierLZeroSec", fmt_f1(float(t11["l0_cl"])))
    add("ResClTierPkMib", fmt_f1(tcl["pk_mib"]))
    add("ResClTierSkKib", fmt_int(int(tcl["sk_kib"])))
    add("ResClTierCtBytes", fmt_int(tcl["ct_eval_bytes"]))
    add("ResClTierFreshCtKib", fmt_f2(tcl["ct_fresh_kib"]))
    add("ResClTierKgSec", fmt_f2(tcl["client_timings"]["keygen_pk_sk"]["median_ms"] / 1000.0))
    add("ResClTierKgIqrSec", fmt_f2(tcl["client_timings"]["keygen_pk_sk"]["iqr_ms"] / 1000.0))
    add("ResClTierEncMs", fmt_f2(tcl["client_timings"]["enc"]["median_ms"]))
    add("ResClTierEncIqrMs", fmt_f2(tcl["client_timings"]["enc"]["iqr_ms"]))
    add("ResClTierDecMs", f"{tcl['client_timings']['dec']['median_ms']:.3f}")
    add("ResClTierDecIqrMs", f"{tcl['client_timings']['dec']['iqr_ms']:.4f}")

    add("ResExNTwelve", fmt_int(int(t12["n"])))
    add("ResPqTierNZero", fmt_int(int(t12["n0"])))
    add("ResPqTierLZeroSec", fmt_f1(float(t12["l0_pq"])))
    add("ResPqTierLZeroClSec", fmt_f1(float(t12["l0_cl"])))
    add("ResPqTierPkMib", fmt_f1(tpq["pk_mib"]))
    add("ResPqTierSkMib", fmt_f1(tpq["sk_kib"] / 1024.0))
    add("ResPqTierCtKib", fmt_f1(tpq["ct_eval_bytes"] / 1024.0))
    add("ResPqTierFreshCtKib", fmt_f1(tpq["ct_fresh_kib"]))
    add("ResPqTierKgSec", fmt_f2(tpq["client_timings"]["keygen_pk_sk"]["median_ms"] / 1000.0))
    add("ResPqTierKgIqrSec", fmt_f2(tpq["client_timings"]["keygen_pk_sk"]["iqr_ms"] / 1000.0))
    add("ResPqTierEncMs", fmt_f2(tpq["client_timings"]["enc"]["median_ms"]))
    add("ResPqTierEncIqrMs", fmt_f2(tpq["client_timings"]["enc"]["iqr_ms"]))
    add("ResPqTierDecMs", f"{tpq['client_timings']['dec']['median_ms']:.2f}")
    add("ResPqTierDecIqrMs", f"{tpq['client_timings']['dec']['iqr_ms']:.2f}")

    for tag, td in [("Eleven", t11), ("Twelve", t12), ("Fifteen", t15), ("Sixteen", t16), ("Seventeen", t17)]:
        add(f"ResT{tag}N", fmt_int(int(td["n"])))
        add(f"ResT{tag}NZero", fmt_int(int(td["n0"])))
        add(f"ResT{tag}LSum", fmt_int(int(td["L_sum"])))
        add(f"ResT{tag}HMask", str(int(td["h_mask"])))
        add(f"ResT{tag}P", f"{float(td['p']):.4f}")
        add(f"ResT{tag}DStar", str(int(td["d_star"])))
        add(f"ResT{tag}DBig", str(int(td["D_star"])))
        add(f"ResT{tag}DTwoBAcyc", str(int(td["D_2b4"])))
        add(f"ResT{tag}DTwoBUniv", str(int(td["D_2b8"])))
        add(f"ResT{tag}LZeroCl", fmt_f1(float(td["l0_cl"])))
        add(f"ResT{tag}LZeroPq", fmt_f1(float(td["l0_pq"])))
        add(f"ResT{tag}ClIsd", fmt_f1(float(td["cl_isd"])))
        add(f"ResT{tag}ClBkw", fmt_f1(float(td["cl_bkw"])))
        add(f"ResT{tag}PqIsd", fmt_f1(float(td["pq_isd"])))
        add(f"ResT{tag}PqBkw", fmt_f1(float(td["pq_bkw"])))
        add(f"ResT{tag}PqMinAll", fmt_f1(float(td["pq_min_all"])))
        add(f"ResT{tag}DpBits", fmt_f1(float(td["dp_bits"])))
        add(f"ResT{tag}EvkBin", fmt_f1(float(td["evk_bin"])))
        add(f"ResT{tag}KinBin", fmt_f1(float(td["kin_bin"])))
        add(f"ResT{tag}AddBin", fmt_f1(float(td["add_bin"])))
        add(f"ResT{tag}MulBin", fmt_f1(float(td["mul_bin"])))
        add(f"ResT{tag}EvkTwoBAcyc", fmt_f1(float(td["evk_2b4"])))
        add(f"ResT{tag}KinTwoBAcyc", fmt_f1(float(td["kin_2b4"])))
        add(f"ResT{tag}AddTwoBAcyc", fmt_f1(float(td["add_2b4"])))
        add(f"ResT{tag}MulTwoBAcyc", fmt_f1(float(td["mul_2b4"])))
        add(f"ResT{tag}EvkTwoBUniv", fmt_f1(float(td["evk_2b8"])))
        add(f"ResT{tag}KinTwoBUniv", fmt_f1(float(td["kin_2b8"])))
        add(f"ResT{tag}AddTwoBUniv", fmt_f1(float(td["add_2b8"])))
        add(f"ResT{tag}MulTwoBUniv", fmt_f1(float(td["mul_2b8"])))
        add(f"ResT{tag}UXorBin", fmt_floor1(float(td["u_xor_bin"])))
        add(f"ResT{tag}UMulBin", fmt_floor1(float(td["u_mul_bin"])))
        add(f"ResT{tag}UXorTwoB", fmt_floor1(float(td["u_xor_2b8"])))
        add(f"ResT{tag}UMulTwoB", fmt_floor1(float(td["u_mul_2b8"])))

    # Crossover a=17 pk and ct sizes (seeded pk: n0*n bits + 32B = 2^30 * 2^17 / 8 B = 16 TiB; ct_eval = 2n bits = 32 KiB)
    add("ResTSeventeenPkTib", "16.0")
    add("ResTSeventeenCtKib", "32.0")
    add("ResTSeventeenFreshCtMib", fmt_f1((t17["n0"] + t17["n"]) / (8.0 * 1024.0 * 1024.0)))

    pn4 = cb["prototype_n4"]
    add("ResProtoMRef", fmt_int(pn4["params"]["M_ref"]))
    add("ResProtoMXor", fmt_int(pn4["params"]["M_xor"]))
    add("ResProtoMNand", fmt_int(pn4["params"]["M_nand"]))
    add("ResProtoMMulTot", fmt_int(2 * pn4["params"]["M_ref"] + pn4["params"]["M_nand"]))
    add("ResProtoPkBytes", fmt_int(pn4["params"]["pk_bytes"]))
    add("ResProtoEvkKib", fmt_f2(pn4["params"]["evk_level_bytes"] / 1024.0))
    add("ResProtoEvkTwoLvlKib", fmt_f2((pn4["params"]["evk_level_bytes"] + pn4["params"]["evk_ref_bytes"] + pn4["params"]["evk_nand_bytes"]) / 1024.0))
    add("ResProtoEvkXorKib", fmt_f2(pn4["params"]["evk_xor_bytes"] / 1024.0))
    add("ResProtoEvkRefKib", fmt_f2(pn4["params"]["evk_ref_bytes"] / 1024.0))
    add("ResProtoEvkNandKib", fmt_f2(pn4["params"]["evk_nand_bytes"] / 1024.0))
    add("ResProtoKgMs", fmt_f1(pn4["timings"]["keygen_level"]["median_ms"]))
    add("ResProtoKgIqrMs", fmt_f1(pn4["timings"]["keygen_level"]["iqr_ms"]))
    add("ResProtoEncMs", f"{pn4['timings']['enc']['median_ms']:.4f}")
    add("ResProtoEncIqrMs", f"{pn4['timings']['enc']['iqr_ms']:.4f}")
    add("ResProtoEncUs", fmt_f1(pn4["timings"]["enc"]["median_ms"] * 1000.0))
    add("ResProtoEncIqrUs", fmt_f1(pn4["timings"]["enc"]["iqr_ms"] * 1000.0))
    add("ResProtoDecMs", f"{pn4['timings']['dec']['median_ms']:.4f}")
    add("ResProtoDecIqrMs", f"{pn4['timings']['dec']['iqr_ms']:.4f}")
    add("ResProtoDecUs", fmt_f1(pn4["timings"]["dec"]["median_ms"] * 1000.0))
    add("ResProtoDecIqrUs", fmt_f1(pn4["timings"]["dec"]["iqr_ms"] * 1000.0))
    add("ResProtoAddMs", f"{pn4['timings']['eval_add']['median_ms']:.3f}")
    add("ResProtoAddIqrMs", f"{pn4['timings']['eval_add']['iqr_ms']:.3f}")
    add("ResProtoMulMs", f"{pn4['timings']['eval_mul']['median_ms']:.3f}")
    add("ResProtoMulIqrMs", f"{pn4['timings']['eval_mul']['iqr_ms']:.3f}")
    add("ResProtoCktMs", f"{pn4['timings']['eval_mixed_circuit']['median_ms']:.3f}")
    add("ResProtoCktIqrMs", f"{pn4['timings']['eval_mixed_circuit']['iqr_ms']:.3f}")
    proto_trials = int(pn4["timings"]["eval_add"]["repeats"])
    add("ResProtoTrials", str(proto_trials))
    add("ResProtoEncCorrect", str(int(round(pn4["accuracy"]["enc_acc"] * proto_trials))))
    add("ResProtoDecCorrect", str(int(round(pn4["accuracy"]["dec_acc"] * proto_trials))))
    add("ResProtoAddCorrect", str(int(round(pn4["accuracy"]["add_acc"] * proto_trials))))
    add("ResProtoMulCorrect", str(int(round(pn4["accuracy"]["mul_acc"] * proto_trials))))
    add("ResProtoCktCorrect", str(int(round(pn4["accuracy"]["mixed_circuit_acc"] * proto_trials))))
    add("ResProtoEncAccPct", fmt_f1(pn4["accuracy"]["enc_acc"] * 100.0))
    add("ResProtoDecAccPct", fmt_f1(pn4["accuracy"]["dec_acc"] * 100.0))
    add("ResProtoAddAccPct", fmt_f1(pn4["accuracy"]["add_acc"] * 100.0))
    add("ResProtoMulAccPct", fmt_f1(pn4["accuracy"]["mul_acc"] * 100.0))
    add("ResProtoCktAccPct", fmt_f1(pn4["accuracy"]["mixed_circuit_acc"] * 100.0))

    OUT_TEX.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {len(lines) - 2} standalone macros to {OUT_TEX}")

    # Isolate verified unversioned legacy pre-revision derived blocks (D_star_2blk == 24) and preserve unknown formats.
    cb_path = PAPER_DIR / "results_clean_bench.json"
    partition_derived_records(cb)

    cb["current_section6_table3_derived"] = {
        "schema_version": "section6_v2",
        "schema_note": (
            "Authoritative derived records for Section 8 / Table 3 matching Section 6 formulas "
            "(L_sum = ceil(a^3/4), h_mask = ceil(log2(L_sum))+3, seeded byte sizes n*M/8 + 32 per table, "
            "and 2*n*M binary coefficient MACs per table lookup)."
        ),
        **{
            f"a{int(td['a'])}": {
                "a": int(td["a"]),
                "n": int(td["n"]),
                "n0": int(td["n0"]),
                "L_sum": int(td["L_sum"]),
                "h_mask": int(td["h_mask"]),
                "p_mask": float(td["p"]),
                "log2_T_pk_classical": float(td["l0_cl"]),
                "log2_T_pk_quantum": float(td["l0_pq"]),
                "log2_T_evk_isd_classical": float(td["cl_isd"]),
                "log2_T_evk_bkw_classical": float(td["cl_bkw"]),
                "log2_T_evk_isd_quantum": float(td["pq_isd"]),
                "log2_T_evk_bkw_quantum": float(td["pq_bkw"]),
                "log2_dp_vars": float(td["dp_bits"]),
                "encodings": {
                    "binary": {
                        "d_star": int(td["d_star"]),
                        "D_star": int(td["D_star"]),
                        "log2_evk_level_bytes": float(td["evk_bin"]),
                        "log2_kin_bytes": float(td["kin_bin"]),
                        "log2_add_macs": float(td["add_bin"]),
                        "log2_mul_macs": float(td["mul_bin"]),
                        "neg_log2_univ_fail_xor_k128": float(td["u_xor_bin"]),
                        "neg_log2_univ_fail_mul_k128": float(td["u_mul_bin"]),
                    },
                    "two_block_d4_acyclic": {
                        "d_star": 4,
                        "D_star": int(td["D_2b4"]),
                        "log2_evk_level_bytes": float(td["evk_2b4"]),
                        "log2_kin_bytes": float(td["kin_2b4"]),
                        "log2_add_macs": float(td["add_2b4"]),
                        "log2_mul_macs": float(td["mul_2b4"]),
                    },
                    "two_block_d8_universal": {
                        "d_star": 8,
                        "D_star": int(td["D_2b8"]),
                        "log2_evk_level_bytes": float(td["evk_2b8"]),
                        "log2_kin_bytes": float(td["kin_2b8"]),
                        "log2_add_macs": float(td["add_2b8"]),
                        "log2_mul_macs": float(td["mul_2b8"]),
                        "neg_log2_univ_fail_xor_k128": float(td["u_xor_2b8"]),
                        "neg_log2_univ_fail_mul_k128": float(td["u_mul_2b8"]),
                    },
                },
            }
            for td in [t11, t12, t15, t16, t17]
        },
    }
    cb_path.write_text(json.dumps(cb, indent=2) + "\n", encoding="utf-8")
    print(f"Updated {cb_path} with current_section6_table3_derived and verified legacy archive")


if __name__ == "__main__":
    main()
