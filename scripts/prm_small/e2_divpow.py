# E2: divided-power annihilation in the char-2 exterior algebra (top-slice algebra)
import random
from itertools import combinations
rng = random.Random(7)

def rand_form(m, d):
    return {sum(1 << i for i in c) for c in combinations(range(m), d) if rng.getrandbits(1)}

def wedge(a, b):
    out = set()
    for I in a:
        for J in b:
            if I & J == 0:
                out ^= {I | J}
    return out

def add(a, b):
    return a ^ b

def gamma_coeff(omega, K, q):
    """# unordered partitions of K into q blocks from supp(omega), mod 2."""
    om = [I for I in omega if I & ~K == 0]
    oms = set(om)
    def rec(rem, q):
        if q == 0:
            return 1 if rem == 0 else 0
        low = rem & -rem
        tot = 0
        for I in om:
            if I & low and I & ~rem == 0:
                tot ^= rec(rem & ~I, q - 1)
        return tot
    return rec(K, q)

def all_K(m, size, limit=None):
    ks = [sum(1 << i for i in c) for c in combinations(range(m), size)]
    if limit and len(ks) > limit:
        ks = rng.sample(ks, limit)
    return ks

m = 12
print("Test 1: gamma_2(alpha^beta)=0 for single product (d1=d2=2, D=4, m=12), 200 K's x 5 trials")
bad = 0
for t in range(5):
    w = wedge(rand_form(m, 2), rand_form(m, 2))
    for K in all_K(m, 8, 200):
        bad += gamma_coeff(w, K, 2)
print("  nonzero gamma_2 coefficients:", bad)

print("Test 2: random D=4 form: fraction of nonzero gamma_2 coefficients")
nz = 0; tot = 0
for t in range(3):
    w = rand_form(m, 4)
    for K in all_K(m, 8, 200):
        nz += gamma_coeff(w, K, 2); tot += 1
print("  ", nz, "/", tot)

print("Test 3: sum of L=2 products, gamma_3 on all 12-sets (m=12) and gamma_2 nonzero?")
for t in range(4):
    w = add(wedge(rand_form(m, 2), rand_form(m, 2)), wedge(rand_form(m, 2), rand_form(m, 2)))
    g3 = gamma_coeff(w, (1 << 12) - 1, 3)
    g2 = sum(gamma_coeff(w, K, 2) for K in all_K(m, 8, 100))
    print("  trial", t, ": gamma_3 =", g3, "; #nonzero gamma_2 among 100 K:", g2)

print("Test 4: sum of L=2 products of h=3 linear... use (d=2,d=2) with three factors? use h=3, d*=2 -> D=6, m=12, q=2 (L=1)")
for t in range(3):
    w = wedge(wedge(rand_form(m, 2), rand_form(m, 2)), rand_form(m, 2))
    g2 = sum(gamma_coeff(w, (1 << 12) - 1, 2) for _ in range(1))
    print("  gamma_2 of single triple product on [12]:", g2)
w = rand_form(m, 6)
print("  gamma_2 of random 6-form on [12]:", gamma_coeff(w, (1 << 12) - 1, 2))
