# E3: do product-RM masks E have pointwise annihilators of degree < Delta = L*d* ?
import random, sys, time
from bf import *

def make_E(s, d, h, L, rng):
    mons = monomials(s, d)
    N = 1 << s
    E = 0
    for nu in range(L):
        prod = (1 << N) - 1
        for tau in range(h):
            prod &= rand_rm(s, d, rng, mons)
        E ^= prod
    return E

def ann_dims(S, s, emax, vt):
    """dim of {g: deg g <= e, g*1_S = 0} for e=0..emax, via rank of monomial tables masked by S."""
    piv = {}
    rank = 0
    res = []
    N = 1 << s
    full = (1 << N) - 1
    for e in range(emax + 1):
        for c in combinations(range(s), e):
            t = full
            for i in c:
                t &= vt[i]
            if rank_insert(piv, t & S):
                rank += 1
        M = sum(1 for k in range(e + 1) for _ in combinations(range(s), k))
        res.append((e, M, M - rank))
    return res

if __name__ == "__main__":
    s, d, h, L, emax, seed = map(int, sys.argv[1:7])
    rng = random.Random(seed)
    vt = var_tables(s)
    t0 = time.time()
    E = make_E(s, d, h, L, rng)
    w = popcount(E)
    print(f"s={s} d*={d} h={h} L={L} Delta=L*d*={L*d}  |supp E|={w} (density {w/2**s:.4f})")
    for e, M, dim in ann_dims(E, s, emax, vt):
        print(f"  E      : e={e}  M(e,s)={M:6d}  dim Ann_e(E) = {dim}")
    # baseline: random set of same size
    pts = rng.sample(range(1 << s), w)
    R = 0
    for x in pts:
        R |= 1 << x
    for e, M, dim in ann_dims(R, s, emax, vt):
        print(f"  random : e={e}  M(e,s)={M:6d}  dim Ann_e(R) = {dim}")
    print(f"  time {time.time()-t0:.1f}s")
