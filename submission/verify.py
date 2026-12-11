"""Check the finite arithmetic in the PC-5395 nonexistence proof."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


RAYS = {
    333: (3, 3, 2, 2, 2, 5, 4, 4, 5, 5, 5, 4, 4, 4, 4, 6, 6, 6, 5, 5, 6, 5, 6, 6, 5, 6, 6, 6, 6, 6, 6),
    419: (4, 3, 3, 2, 2, 6, 6, 6, 6, 6, 5, 5, 5, 5, 4, 8, 8, 8, 8, 8, 6, 7, 8, 6, 6, 8, 8, 8, 8, 8, 8),
    612: (3, 2, 2, 2, 2, 5, 4, 4, 5, 4, 4, 4, 4, 4, 4, 6, 6, 5, 5, 6, 6, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6),
    874: (4, 3, 3, 2, 2, 5, 5, 5, 5, 6, 4, 4, 5, 5, 4, 6, 6, 6, 6, 6, 5, 6, 6, 5, 5, 6, 6, 6, 6, 6, 6),
    1313: (3, 3, 3, 3, 2, 5, 5, 6, 5, 6, 5, 5, 5, 5, 5, 7, 7, 6, 7, 6, 6, 7, 6, 7, 7, 7, 7, 7, 7, 7, 7),
}
A, B, C, D, E = VARIABLES = (1, 2, 4, 8, 16)
SUBSETS = tuple(sum(s) for size in range(1, 6) for s in combinations(VARIABLES, size))


def information(a, b, given=0):
    return [(a | given, 1), (b | given, 1), (a | b | given, -1), (given, -1)]


def value(h, row):
    return sum(h[subset] * coefficient for subset, coefficient in row)


def shannon_rows(nodes):
    full = sum(nodes)
    rows = [[(full, 1), (full ^ node, -1)] for node in nodes]
    rows.extend(information(a, b, given)
                for a, b in combinations(nodes, 2)
                for given in range(full + 1) if not given & (a | b))
    return rows


def check_extreme_ray(h):
    pivots = {}
    for expression in shannon_rows(VARIABLES):
        slack = value(h, expression)
        assert slack >= 0
        if slack:
            continue
        row = defaultdict(Fraction)
        for subset, coefficient in expression:
            if subset:
                row[subset] += coefficient
        for column in SUBSETS:
            leading = row[column]
            if not leading:
                continue
            if column not in pivots:
                pivots[column] = {i: c / leading for i, c in row.items() if c}
                break
            for i, c in pivots[column].items():
                row[i] -= leading * c
    assert h[31] > 0 and len(pivots) == 30


def check_certificate(h, entry):
    common_pairs = entry["common_pairs"]
    nodes = (*VARIABLES, *(32 << j for j in range(len(common_pairs))))
    shannon = shannon_rows(nodes)
    equations = [[(subset, 1)] for subset in SUBSETS]
    rhs = [h[subset] for subset in SUBSETS]
    for i, (a, b, candidates) in enumerate(common_pairs):
        common = 32 << i
        assert 0 < a < 32 and 0 < b < 32
        for subset in (a, b):
            equations.append([(subset | common, 1), (subset, -1)])
            rhs.append(0)
        for c in candidates:
            assert 0 < c < 32 and not c & (a | b)
            assert value(h, information(c, a, b)) == 0
            assert value(h, information(c, b, a)) == 0
            equations.append(information(c, a | b, common))
            rhs.append(0)

    certificate = entry["certificate"]
    total = defaultdict(Fraction)
    for label, rows in (("shannon", shannon), ("equalities", equations)):
        for index, weight in certificate[label]:
            assert 0 <= index < len(rows)
            weight = Fraction(weight)
            assert label != "shannon" or weight >= 0
            for subset, coefficient in rows[index]:
                total[subset] += weight * coefficient

    assert all(coefficient == 0 for subset, coefficient in total.items() if subset)
    constant = sum(rhs[index] * Fraction(weight) for index, weight in certificate["equalities"])
    assert constant == certificate["constant"] == 1


def check_1313(h):
    zero = [information(C, A, B | E), information(C, B, A | E),
            information(B, D, A | E), information(C, D, A | E),
            information(E, B | D), information(E, C | D), information(B, C)]
    assert all(value(h, row) == 0 for row in zero)
    assert value(h, information(A, B, E)) == value(h, information(C, A | B, E)) == 2
    assert value(h, information(B, D)) == 1


def verify():
    path = Path(__file__).with_name("nonexistence-certificates.json")
    results = json.loads(path.read_text(encoding="utf-8"))
    for ray, vector in RAYS.items():
        h = {0: 0, **dict(zip(SUBSETS, vector, strict=True))}
        check_extreme_ray(h)
        if ray == 1313:
            check_1313(h)
            print(f"{ray}: exact entropy identities for the conditional-law proof verified")
            continue
        entries = results[str(ray)]
        assert entries
        for entry in entries:
            check_certificate(h, entry)
        print(f"{ray}: {len(entries)} exact Shannon contradiction(s) verified")


if __name__ == "__main__":
    verify()
