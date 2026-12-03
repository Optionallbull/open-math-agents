from collections import defaultdict
from math import comb, lcm
from multiprocessing import Pool


def multiply(poly, factor):
    result = defaultdict(int)
    for first, value in poly.items():
        for second, other in factor.items():
            key = tuple(x + y for x, y in zip(first, second))
            result[key] += value * other
    return {key: value for key, value in result.items() if value}


def lifted_numerator(a, step, power, shift, period):
    result = {(shift, 0): 1}
    for exponent in range(1, step * a + 1):
        for _ in range(power):
            result = multiply(
                result, {(0, 0): 1, (step, exponent): -1}
            )
            result = multiply(
                result,
                {(0, offset): 1 for offset in range(0, period, exponent)},
            )
    return result


def difference_numerator(a, j, k, period):
    shift = a * j * k * (k - j) // 2
    result = defaultdict(int, lifted_numerator(a, k, j, 0, period))
    for key, weight in lifted_numerator(a, j, k, shift, period).items():
        result[key] -= weight
    return {key: weight for key, weight in result.items() if weight}


def bernstein_coefficients(bound, lower, upper, active, degree):
    lower_slope, lower_constant = lower
    upper_slope, upper_constant = upper
    width_slope = upper_slope - lower_slope
    width_constant = (
        width_slope * bound + upper_constant - lower_constant
    )
    total = defaultdict(int)
    for (slope, offset), weight in active.items():
        constant = (
            (lower_slope - slope) * bound + lower_constant - offset
        )
        linear = {
            (0, 0): constant,
            (1, 0): lower_slope - slope,
            (0, 1): width_constant,
            (1, 1): width_slope,
        }
        polynomial = {(0, 0): weight}
        for increment in range(1, degree + 1):
            linear[0, 0] = constant + increment
            polynomial = multiply(polynomial, linear)
        for key, value in polynomial.items():
            total[key] += value

    scale = 1
    for power in range(degree + 1):
        scale = lcm(scale, comb(degree, power))
    return [
        sum(
            total[t_power, z_power]
            * comb(index, z_power)
            * (scale // comb(degree, z_power))
            for z_power in range(index + 1)
        )
        for t_power in range(degree + 1)
        for index in range(degree + 1)
    ]


def ceil_div(numerator, denominator):
    return -((-numerator) // denominator)


def prove_tail(a, j, k, bound, selected_d_residue=None):
    period = 1
    for value in range(1, k * a + 1):
        period = lcm(period, value)
    raw = difference_numerator(a, j, k, period)
    denominator_power = a * j * k
    degree = denominator_power - 1
    shift = a * j * k * (k - j) // 2
    full_degree_slope = a * j * k * k
    cells = 0

    d_residues = (
        range(2 * period)
        if selected_d_residue is None
        else [selected_d_residue]
    )
    for d_residue in d_residues:
        for i_residue in range(period):
            begin = (
                2 * shift,
                ceil_div(shift * d_residue - i_residue, period),
            )
            end = (
                full_degree_slope,
                (full_degree_slope * d_residue - 2 * i_residue)
                // (2 * period)
                + 1,
            )
            terms = defaultdict(int)
            for (slope, offset), weight in raw.items():
                numerator = slope * d_residue + offset - i_residue
                if numerator % period == 0:
                    terms[2 * slope, numerator // period] += weight
            terms = {key: weight for key, weight in terms.items() if weight}

            def order(key):
                return key[0] * bound + key[1], key[0], key[1]

            thresholds = sorted(set(terms) | {begin, end}, key=order)
            for first, second in zip(thresholds, thresholds[1:]):
                if first[0] > second[0]:
                    raise ValueError(
                        f"Unstable threshold order at bound {bound}: "
                        f"{d_residue}, {i_residue}, {first}, {second}"
                    )
            cuts = [
                key
                for key in thresholds
                if order(begin) <= order(key) <= order(end)
            ]
            for lower, next_lower in zip(cuts, cuts[1:]):
                upper = next_lower[0], next_lower[1] - 1
                if order(lower) > order(upper):
                    continue
                active = {
                    key: weight
                    for key, weight in terms.items()
                    if order(key) <= order(lower)
                }
                values = bernstein_coefficients(
                    bound, lower, upper, active, degree
                )
                if any(value < 0 for value in values):
                    raise ValueError(
                        f"Negative certificate at {d_residue}, {i_residue}, "
                        f"{lower}, {upper}"
                    )
                cells += 1
    return period, cells


def gaussian_packed(n, k, width):
    values = [1] + [0] * k
    for upper in range(1, n + 1):
        for lower in range(min(upper, k), 0, -1):
            values[lower] += values[lower - 1] << (
                width * (upper - lower)
            )
    return values[k]


def check_small(limit):
    coefficients = 0
    for d in range(limit):
        left_total = comb(4 * (d + 1), 4) ** 3
        right_total = comb(3 * (d + 1), 3) ** 4
        width = max(left_total, right_total).bit_length() + 1
        left = gaussian_packed(4 * (d + 1), 4, width) ** 3
        right = gaussian_packed(3 * (d + 1), 3, width) ** 4
        right <<= width * (6 * d)
        mask = (1 << width) - 1
        # The aligned difference is symmetric about degree 24*d.
        for coefficient in range(24 * d + 1):
            if (left & mask) < (right & mask):
                raise ValueError(
                    f"Counterexample at d={d}, i={coefficient}"
                )
            left >>= width
            right >>= width
            coefficients += 1
    return coefficients


def prove_residue(residue):
    return prove_tail(
        a=1, j=3, k=4, bound=5, selected_d_residue=residue
    )[1]


if __name__ == "__main__":
    period = 12
    with Pool(processes=6) as workers:
        cells = sum(workers.map(prove_residue, range(2 * period)))
    coefficients = check_small(2 * period * 5)
    print(
        f"Certified {cells} residue intervals for a=1, j=3, k=4, "
        f"d >= {2 * period * 5}"
    )
    print(
        f"Verified {coefficients} coefficients for a=1, j=3, k=4, "
        f"0 <= d < {2 * period * 5}"
    )
