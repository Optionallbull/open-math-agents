"""Replay four-positive-cubes certificates from a whitespace-delimited stream."""

import sys

CUTOFF = 7373170279850


def verify(count, lines):
    seen = 0
    for line in lines:
        n, *roots = map(int, line.split())
        seen += 1
        if (
            seen > count
            or n != CUTOFF + seen
            or len(roots) != 4
            or min(roots) <= 0
            or sum(root**3 for root in roots) != n
        ):
            raise ValueError(f"invalid witness at row {seen}: {line.rstrip()}")
    if seen != count:
        raise ValueError(f"expected {count} witnesses, got {seen}")
    print(f"verified all {seen} integers in [{CUTOFF + 1}, {CUTOFF + seen}]")


if __name__ == "__main__":
    if len(sys.argv) != 2 or not 1 <= int(sys.argv[1]) <= 1_000_000:
        raise SystemExit("usage: verify_a003327.py COUNT < witnesses.txt")
    verify(int(sys.argv[1]), sys.stdin)
