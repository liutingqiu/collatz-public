#!/usr/bin/env python3
"""Recompute the bounded odd-word divisibility screen with exact integers."""
from __future__ import annotations

import itertools
import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def compositions(total: int, length: int):
    for cuts in itertools.combinations(range(1, total), length - 1):
        points = (0, *cuts, total)
        yield tuple(points[index + 1] - points[index] for index in range(length))


def coefficient_direct(word: tuple[int, ...]) -> int:
    prefix = 0
    result = 0
    for index, exponent in enumerate(word):
        result += 3 ** (len(word) - 1 - index) * 2 ** prefix
        prefix += exponent
    return result


def coefficient_horner(word: tuple[int, ...]) -> int:
    prefix = 0
    result = 0
    for exponent in word:
        result = 3 * result + 2 ** prefix
        prefix += exponent
    return result


def window(length: int) -> tuple[int, int]:
    lower = 0
    while 2 ** lower <= 3 ** length:
        lower += 1
    upper = 0
    while 2 ** upper * 3 ** length <= 10 ** length:
        upper += 1
    return lower, upper - 1


def row(length: int, exponent_sum: int) -> dict:
    denominator = 2 ** exponent_sum - 3 ** length
    count = 0
    single_hits = 0
    rotation_hits = 0
    gcd_distribution: dict[str, int] = {}
    for word in compositions(exponent_sum, length):
        count += 1
        direct = coefficient_direct(word)
        assert direct == coefficient_horner(word)
        coefficients = [coefficient_direct(word[index:] + word[:index])
                        for index in range(length)]
        rotation_gcd = math.gcd(*coefficients)
        common = math.gcd(denominator, rotation_gcd)
        key = str(common)
        gcd_distribution[key] = gcd_distribution.get(key, 0) + 1
        if direct % denominator == 0:
            single_hits += 1
        if rotation_gcd % denominator == 0:
            rotation_hits += 1
    assert count == math.comb(exponent_sum - 1, length - 1)
    return {'k': length, 'S': exponent_sum, 'D': denominator,
            'composition_count': count,
            'single_orientation_hit_count': single_hits,
            'all_rotation_hit_count': rotation_hits,
            'gcd_D_gcdrot_distribution': gcd_distribution}


def main() -> int:
    rows = []
    for length in range(1, 11):
        lower, upper = window(length)
        for exponent_sum in range(lower, upper + 1):
            rows.append(row(length, exponent_sum))
    assert [(item['k'], item['S']) for item in rows] == [
        (3, 5), (5, 8), (6, 10), (7, 12), (8, 13),
        (9, 15), (10, 16), (10, 17)]
    assert sum(item['composition_count'] for item in rows) == 20869
    assert all(item['single_orientation_hit_count'] == 0 and
               item['all_rotation_hit_count'] == 0 for item in rows)
    result = {'status': 'passed', 'rows': rows,
              'compositions': 20869, 'single_orientation_hits': 0,
              'all_rotation_hits': 0, 'complete_collatz_proof': False,
              'scope': 'All positive compositions in the exact product window for k=1..10.'}
    (ROOT / 'evidence/cycle-word-screen.json').write_text(
        json.dumps(result, indent=2) + '\n')
    print(json.dumps({key: result[key] for key in (
        'status', 'compositions', 'single_orientation_hits',
        'all_rotation_hits', 'complete_collatz_proof')}))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
