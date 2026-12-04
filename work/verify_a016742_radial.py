"""Check the line-support restriction and the order-36 witness."""

from itertools import product


def check_line_support(q):
    supported_counts = []
    valid_parameters = []
    for selected in range(q + 2):
        for negative_origin in (0, 1):
            values = [selected - negative_origin - q] * selected
            values += [selected - negative_origin] * (q + 1 - selected)
            if all(value % q == 0 for value in values):
                valid_parameters.append((selected, negative_origin))
                supported_counts.append(sum(value != 0 for value in values))
    assert valid_parameters == [(0, 0), (1, 1), (q, 0), (q + 1, 1)]
    assert max(supported_counts) == 1
    for h in range(1, 5):
        assert ((q + 1) * 4 ** (h - 1) <= 4 ** h) == (q == 3)


def check_order_36():
    indices = list(product(range(4), range(3), range(3)))
    matrix = []
    for k, i, j in indices:
        row = []
        for l, x, y in indices:
            layer, u, v = k ^ l, (x - i) % 3, (y - j) % 3
            on_line = (u == 0, v == 0, u == v, (u + v) % 3 == 0)[layer]
            row.append((1 - 2 * (layer == 0)) * (1 - 2 * on_line))
        matrix.append(row)
    assert all(sum(row) == 6 for row in matrix)
    assert all(sum(column) == 6 for column in zip(*matrix))
    for i, row in enumerate(matrix):
        for j, other in enumerate(matrix):
            assert sum(a * b for a, b in zip(row, other)) == 36 * (i == j)


if __name__ == "__main__":
    for q in range(3, 102, 2):
        check_line_support(q)
    print("Checked radial support arithmetic at all odd q from 3 to 101")
    check_order_36()
    print("Checked all row sums, column sums and 1,296 Gram entries at order 36")
