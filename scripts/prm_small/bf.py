# Boolean-function helpers: truth tables as Python ints (bit x = f(x)), s variables.
import random
from itertools import combinations

def masks(s):
    N = 1 << s
    full = (1 << N) - 1
    ms = []
    for i in range(s):
        # positions with bit i == 0
        blk = (1 << (1 << i)) - 1
        period = 1 << (i + 1)
        m = 0
        rep = blk
        # build by doubling
        pat = blk
        length = period
        while length < N:
            pat = pat | (pat << length)
            length *= 2
        ms.append(pat & full)
    return ms

_MCACHE = {}
def mobius(f, s):
    """ANF <-> truth table (involution over F2)."""
    if s not in _MCACHE:
        _MCACHE[s] = masks(s)
    for i, m in enumerate(_MCACHE[s]):
        f ^= (f & m) << (1 << i)
    return f

def monomials(s, d):
    out = []
    for k in range(d + 1):
        for c in combinations(range(s), k):
            b = 0
            for i in c:
                b |= 1 << i
            out.append(b)
    return out

def rand_rm(s, d, rng, mons=None):
    if mons is None:
        mons = monomials(s, d)
    anf = 0
    for b in mons:
        if rng.getrandbits(1):
            anf |= 1 << b
    return mobius(anf, s)

def popcount(x):
    return bin(x).count("1")

def var_tables(s):
    N = 1 << s
    tabs = []
    for i in range(s):
        t = 0
        # indicator of x with bit i set: complement of masks
        t = ((1 << N) - 1) ^ masks(s)[i]
        tabs.append(t)
    return tabs

def rank_insert(piv, v):
    """Insert v into pivot dict keyed by lowest set bit. Return True if independent."""
    while v:
        lb = (v & -v).bit_length() - 1
        p = piv.get(lb)
        if p is None:
            piv[lb] = v
            return True
        v ^= p
    return False
