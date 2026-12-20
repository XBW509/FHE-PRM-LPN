# E5: tiny-scale validation of the secret-invariant syzygy distinguisher (Prop. zero-slice, claim 4)
import random, sys, time
from bf import *

def ker_dim(P, Us, s, e, vt):
    N = 1 << s
    full = (1 << N) - 1
    piv = {}; rank = 0; tot = 0
    for k in range(e + 1):
        for c in combinations(range(s), k):
            t = full
            for i in c:
                t &= vt[i]
            for f in [P] + Us:
                tot += 1
                if rank_insert(piv, t & f):
                    rank += 1
    return tot - rank, tot

s, d, h, L, n, trials = map(int, sys.argv[1:7])
D = h * d
rng = random.Random(11)
vt = var_tables(s)
monsD = monomials(s, D)
monsd = monomials(s, d)
N = 1 << s
t0 = time.time()
print(f"s={s} d*={d} h={h} L={L} D*={D} n={n} Delta={L*d}")
for e in range(max(1, L * d - 2), L * d + 1):
    kr, ku = [], []
    for t in range(trials):
        Us = [rand_rm(s, D, rng, monsD) for _ in range(n)]
        sec = [rng.getrandbits(1) for _ in range(n)]
        E = 0
        for nu in range(L):
            pr = (1 << N) - 1
            for tau in range(h):
                pr &= rand_rm(s, d, rng, monsd)
            E ^= pr
        P = E
        for i in range(n):
            if sec[i]:
                P ^= Us[i]
        R = rand_rm(s, D, rng, monsD)
        kr.append(ker_dim(P, Us, s, e, vt)[0])
        ku.append(ker_dim(R, Us, s, e, vt)[0])
    print(f"  e={e}: dim ker Phi  real={kr}  uniform={ku}")
print(f"time {time.time()-t0:.1f}s")
