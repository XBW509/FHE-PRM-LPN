"""Deterministic small checks for the representation and storage lemmas."""
import json
from functools import cache
from itertools import product
from math import comb


@cache
def dim(d, m):
    return sum(comb(m, j) for j in range(min(d, m) + 1))


def check_width():
    count = lower = 0
    for a in (1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 51, 64, 128, 257):
        n = 1 << a
        b = (1 << ((a+1)//2)) + (1 << (a//2))
        assert 4*n <= b*b <= 5*n
        h = (((a**3+3)//4) - 1).bit_length()+3
        for ell in (1, 3, 7, 15, 63):
            for c in (0, 1, 2, 3, 5):
                for base in (n**c+n, 2*n, 4*n):
                    m = base + ell*n*b
                    if base <= 4*n:
                        assert n**3 <= m*m <= 5*(ell+4)**2*n**3
                    for d0 in (4, 8):
                        d = 2*max(d0//2, (max(3*((ell+1)//2), 24)+2*h-1)//(2*h))
                        if a >= 32 and d == d0 and a >= ell:
                            x = dim(h*d, m)
                            assert a**a <= x**3 and x <= a**(64*(c+6)*a)
                            count += 1
        if a >= 16:
            for c in (1, 2, 3, a):
                m = (n+c-1)//c
                assert (1 << (a*a)) <= dim(a//2, m)**9
                lower += 1
    return {'two_block': count, 'majority': lower}


def check_dispatch():
    count = 0
    for n in (1, 2, 4):
        for n0 in (n, n+1, n+2):
            for width in (n0, n):
                for bits in product((0, 1), repeat=width+n):
                    u, v = bits[:width], bits[width:]
                    word = u+v
                    chosen = n0 if len(word) == n0+n else n
                    assert (word[:chosen], word[chosen:]) == (u, v)
                    assert ((len(word) == n0+n) != (len(word) == n+n)) == (n0 != n)
                    count += 1
    return {'dispatch_including_equal_lengths': count}


def check_trace():
    count = 0
    for bits in product((False, True), repeat=11):
        fresh, entry, *gates = bits
        ok = entry
        for j in range(0, len(gates), 3):
            refresh_l, refresh_r, output = gates[j:j+3]
            ok = ok and refresh_l and refresh_r and output
        assert (not (fresh and ok)) == any(not v for v in bits)
        count += 1
    return {'three_nand_trace_flags': count}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Checks require assertions enabled')
    for check in (check_trace, check_dispatch, check_width):
        print(json.dumps({'check': check.__name__, 'passed': check()}), flush=True)
