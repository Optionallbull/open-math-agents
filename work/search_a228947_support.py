#!/usr/bin/env python3
"""Exact fixed-support search for sigma(N) = N + phi(N)."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from time import perf_counter

@lru_cache(maxsize=500_000)
def is_prime(n):
    """Deterministic Miller--Rabin for every candidate below 2^64."""
    assert n < 2**64
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    if n in small:
        return True
    if n < 2 or any(n % p == 0 for p in small):
        return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

@lru_cache(maxsize=500_000)
def local(p, e):
    pk = p**e
    return F(p * pk - 1, (p - 1) * pk)

def lo_cut(lower, phi, p, remaining):
    a, b = lower.numerator, lower.denominator
    c, d = phi.numerator, phi.denominator
    diff = a*d*(p*p+p+1) - b*p*(d*p+c*(p-1))
    return diff < 0 if remaining > 1 else diff <= 0

def hi_cut(upper, phi, p, remaining):
    a, b = upper.numerator, upper.denominator
    c, d = phi.numerator, phi.denominator
    x, y = p**remaining, (p-1)**remaining
    return a*d*x*x >= b*y*(d*x+c*y)

def lower_bound(lo, hi, test):
    while lo < hi:
        middle = (lo+hi)//2
        if test(middle): hi = middle
        else: lo = middle+1
    return lo

def upper_cut(remaining, upper, phi, lo):
    if not hi_cut(upper, phi, lo, remaining): return lo-1
    hi = 2*lo
    while hi_cut(upper, phi, hi, remaining): lo, hi = hi, 2*hi
    return lower_bound(lo, hi, lambda p: not hi_cut(upper, phi, p, remaining))-1

def support_possible(primes):
    """Necessary divisibility test independent of the even exponents."""
    for p in primes:
        odd_part = (p - 1) // ((p - 1) & -(p - 1))
        if not any(q != p and pow(q, odd_part, p) == 1 for q in primes):
            return False
    return True

def exponent_state_possible(rows):
    """Necessary divisibility test once the complete support is known."""
    for p, _, _ in rows:
        possible = False
        odd_part = (p - 1) // ((p - 1) & -(p - 1))
        for q, e, fixed in rows:
            if q == p:
                continue
            if not fixed:
                if pow(q, odd_part, p) == 1:
                    possible = True
                    break
            elif q % p == 1:
                if (e + 1) % p == 0:
                    possible = True
                    break
            elif pow(q, e + 1, p) == 1:
                possible = True
                break
        if not possible:
            return False
    return True

def solve(factor_count):
    stats, solutions = Counter(), []
    def visit(rows, lower, upper, phi):
        stats['visit'] += 1
        remaining = factor_count-len(rows)
        if not remaining and not exponent_state_possible(rows):
            stats['exponent_state_impossible'] += 1
            return
        target = 1+phi
        if lower > target or remaining and lower == target:
            stats['prune_positive'] += 1
            return
        if not remaining:
            if lower == target:
                solutions.append(tuple((p,e) for p,e,_ in rows))
                return
            if upper <= target:
                stats['prune_negative'] += 1
                return
        if remaining and upper < target:
            stats['prime_nodes'] += 1
            first = 3 if not rows else rows[-1][0]+2
            cutoff = upper_cut(remaining, upper, phi, first)
            if cutoff < first or not lo_cut(lower, phi, cutoff, remaining):
                stats['prime_block_empty'] += 1
                return
            low = lower_bound(first, cutoff, lambda p: lo_cut(lower, phi, p, remaining))
            stats['prime_maximum_hi'] = max(stats['prime_maximum_hi'], cutoff)
            if remaining != 1 or cutoff-low <= 40 or all(fixed for _,_,fixed in rows):
                for p in range(low | 1, cutoff+1, 2):
                    if is_prime(p):
                        if remaining == 1 and not support_possible(
                            tuple(q for q, _, _ in rows) + (p,)
                        ):
                            stats['support_impossible'] += 1
                            continue
                        limit = F(p,p-1)
                        visit(rows+((p,2,False),), lower*local(p,2), upper*limit, phi/limit)
                return
            stats['split_for_prime'] += 1
        possibilities = [(p**(e+1),i) for i,(p,e,fixed) in enumerate(rows) if not fixed]
        assert possibilities
        _, i = min(possibilities)
        p,e,_ = rows[i]
        p_local = local(p,e)
        stats['exponent_nodes'] += 1
        stats['exponent_maximum'] = max(stats['exponent_maximum'],e)
        visit(rows[:i]+((p,e,True),)+rows[i+1:], lower, upper*p_local/F(p,p-1), phi)
        visit(rows[:i]+((p,e+2,False),)+rows[i+1:], lower*local(p,e+2)/p_local, upper, phi)
    visit((),F(1),F(1),F(1))
    return solutions, stats

if __name__ == '__main__':
    for count in (4,5):
        started = perf_counter()
        answer, counters = solve(count)
        print(count, len(answer), answer, dict(counters), f'{perf_counter()-started:.3f}s')
