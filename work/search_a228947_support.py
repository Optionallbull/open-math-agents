#!/usr/bin/env python3
"""Exact fixed-support search for sigma(N) = N + phi(N)."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from time import perf_counter

@lru_cache(maxsize=500_000)
def is_prime(n):
    return n == 2 or n >= 3 and n % 2 and all(n % d for d in range(3, isqrt(n) + 1, 2))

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

def solve(factor_count):
    stats, solutions = Counter(), []
    def visit(rows, lower, upper, phi):
        stats['visit'] += 1
        remaining = factor_count-len(rows)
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
