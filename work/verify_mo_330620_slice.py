from collections import defaultdict
from math import comb

def multiply(poly, factor):
    result = defaultdict(int)
    for (c, e), value in poly.items():
        for (other_c, other_e), other in factor.items():
            result[c + other_c, e + other_e] += value * other
    return {key: value for key, value in result.items() if value}

def numerator(step, power, shift):
    result = {(shift, 0): 1}
    for j in range(1, step + 1):
        for _ in range(power):
            result = multiply(result, {(0, 0): 1, (step, j): -1})
            result = multiply(result, {(0, e): 1 for e in range(0, 6, j)})
    return result

def coefficients():
    # Lift each denominator to (1-q^6)^6 before subtracting.
    result = defaultdict(int, numerator(3, 2, 0))
    for key, weight in numerator(2, 3, 3).items():
        result[key] -= weight
    return {key: weight for key, weight in result.items() if weight}

def bernstein_coefficients(bound, lower, upper, active):
    # For D = bound+T, put I = lower(D) + Z*(upper(D)-lower(D)).
    lp, lq = lower
    up, uq = upper
    width_slope = up - lp
    width_const = width_slope * bound + uq - lq
    total = defaultdict(int)
    for (slope, offset), weight in active.items():
        constant = (lp - slope) * bound + lq - offset
        linear = {
            (0, 0): constant,
            (1, 0): lp - slope,
            (0, 1): width_const,
            (1, 1): width_slope,
        }
        poly = {(0, 0): weight}
        for k in range(1, 6):
            linear[0, 0] = constant + k
            poly = multiply(poly, linear)
        for key, value in poly.items():
            total[key] += value
    # Coefficients scaled by 120 (binomial denominator) and 10
    # (basis change denominator), both positive.
    return [
        sum(total[t, k] * comb(j, k) * (10 // comb(5, k)) for k in range(j + 1))
        for t in range(6) for j in range(6)
    ]

def prove_tail(bound, raw):
    cells = 0
    for r in range(6):
        for s in range(6):
            begin = 3, (3*r - s + 5)//6
            end = 9, (9*r - s)//6 + 1
            terms = defaultdict(int)
            for (slope, offset), weight in raw.items():
                numerator = slope*r + offset - s
                if numerator % 6 == 0:
                    terms[slope, numerator//6] += weight
            terms = {key: weight for key, weight in terms.items() if weight}

            def order(key):
                return key[0]*bound + key[1], key[0]

            cuts = sorted({begin, end} | {
                key for key in terms if order(begin) < order(key) < order(end)
            }, key=order)
            thresholds = sorted(set(terms) | {begin, end}, key=order)
            for u, v in zip(thresholds, thresholds[1:]):
                # Verify that this order persists for every D >= bound.
                if u[0] > v[0]:
                    raise ValueError(f'Unstable threshold order: {r}, {s}, {u}, {v}')
            for lo, next_lo in zip(cuts, cuts[1:]):
                hi = next_lo[0], next_lo[1]-1
                if lo[0] == hi[0] and lo[1] > hi[1]:
                    continue
                # If this interval is initially empty but eventually nonempty,
                # a separate small case is required.
                if lo[0]*bound + lo[1] > hi[0]*bound + hi[1]:
                    raise ValueError(f'Interval initially empty: {r}, {s}, {lo}, {hi}')
                active = {key: weight for key, weight in terms.items() if order(key) <= order(lo)}
                values = bernstein_coefficients(bound, lo, hi, active)
                if any(x < 0 for x in values):
                    neg = [(i//6, i%6, x) for i, x in enumerate(values) if x < 0]
                    raise ValueError(f'Negative certificate: {r}, {s}, {lo}, {hi}: {neg}')
                cells += 1
    return cells

def gaussian_at(upper, lower, width):
    values = [1] + [0] * lower
    for n in range(1, upper + 1):
        for k in range(min(n, lower), 0, -1):
            values[k] += values[k - 1] << (width * (n - k))
    return values[lower]

def check_small(limit):
    terms_checked = 0
    for d in range(limit):
        width = max(comb(3 * (d + 1), 3)**2, comb(2 * (d + 1), 2)**3).bit_length() + 1
        left = gaussian_at(3 * (d + 1), 3, width)**2
        right = gaussian_at(2 * (d + 1), 2, width)**3 << (width * 3 * d)
        mask = (1 << width) - 1
        for i in range(18 * d + 1):
            if (left & mask) < (right & mask):
                raise ValueError(f'Counterexample at d={d}, i={i}')
            left >>= width
            right >>= width
            terms_checked += 1
    return terms_checked

if __name__ == '__main__':
    bound = 20
    cells = prove_tail(bound, coefficients())
    small_terms = check_small(6 * bound)
    print(f'Checked {small_terms} coefficients for 0 <= d < {6 * bound}')
    print(f'Certified {cells} residue intervals for every d >= {6 * bound}')
