#!/usr/bin/env python3
"""Check the fixed mod-3 product certificate using only exact integer arithmetic.

This verifier imports no generator. Infinite conclusions require the paper proofs
in docs/MOD3_PRODUCTS.md; arithmetic fixtures alone do not establish them.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
from math import comb, gcd
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
CASE_INDICES = [5, 10, 13, *range(25, 31), 35, 40, *range(221, 239), 1024, 1038, 1039]
EXCLUDED_COUNTS = [13, 30, 35, 40, 1024]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def product(values: list[int]) -> int:
    if not values:
        return 1
    if len(values) == 1:
        return values[0]
    middle = len(values) // 2
    return product(values[:middle]) * product(values[middle:])


def envelope(k: int, non_three: bool) -> tuple[int, int]:
    # Enumerate the allowed integers, independently of the closed rank formula.
    ranks = []
    value = 7
    while len(ranks) < k:
        if not non_three or value % 3:
            ranks.append(value)
        value += 2
    numerator = product([3 * b + 1 for b in ranks])
    denominator = product(ranks)
    common = gcd(numerator, denominator)
    return numerator // common, denominator // common


def verify(certificate: dict) -> dict:
    require(certificate['schema'] == 'public-cycle-mod3-arithmetic-v1', 'certificate schema')
    require(certificate['scope'] == {
        'clock': 'shortcut', 'positive_distinct_cycle': True,
        'rank_requires_L_gt_2': True, 'Collatz_proved': False,
        'new_numerical_exclusions_Lean_checked': False,
    }, 'proof scope and assumptions')
    ranks = [n for n in range(7, 774, 2) if n % 3]
    require(certificate['rank_prefix'] == ranks, 'allowed rank enumeration')
    require(all(b == 7 + 3 * i + i % 2 for i, b in enumerate(ranks)), 'rank formula')
    cases = certificate['cases']
    require(set(cases) == {str(k) for k in CASE_INDICES}, 'fixed parameter set')
    for k in CASE_INDICES:
        numerator, denominator = envelope(k, True)
        old_numerator, old_denominator = envelope(k, False)
        exponent = (3 ** k).bit_length()
        expected = {
            'k': k, 'numerator': numerator, 'denominator': denominator,
            'old_numerator': old_numerator, 'old_denominator': old_denominator,
            'least_power_exponent': exponent,
            'new_power_gap': 2 ** exponent * denominator - numerator,
            'old_power_gap': 2 ** exponent * old_denominator - old_numerator,
            'twice_three_power_gap': numerator - 2 * 3 ** k * denominator,
        }
        require(cases[str(k)] == expected, f'exact rational arithmetic at k={k}')
        require(2 ** (exponent - 1) <= 3 ** k < 2 ** exponent, 'least power exponent')
    require(certificate['excluded_k'] == EXCLUDED_COUNTS, 'fixed excluded counts')
    for k in EXCLUDED_COUNTS:
        require(cases[str(k)]['new_power_gap'] > 0 and
                cases[str(k)]['old_power_gap'] <= 0, 'strictly stronger fixed exclusion')

    require(len(certificate['cones']) == 2, 'two cone specifications')
    for cone, (p, q, start) in zip(certificate['cones'], [(8, 5, 26), (27, 17, 222)]):
        rank = 7 + 3 * start + start % 2
        gap = 2 ** p * rank ** q - (3 * rank + 1) ** q
        bases = []
        for k in range(start, start + q):
            case = cases[str(k)]
            exponent = (p * k + q - 1) // q
            base_gap = 2 ** exponent * case['denominator'] - case['numerator']
            require(base_gap > 0, 'strict cone base')
            bases.append({'k': k, 'exponent': exponent, 'gap': base_gap})
        require(cone == {'p': p, 'q': q, 'K': start, 'b_K': rank,
                         'step_gap': gap, 'bases': bases}, 'complete cone bases and multiplier')
        require(gap > 0, 'strict block multiplier')
        previous = cases[str(start - 1)]
        require(2 ** ((p * (start - 1) + q - 1) // q) * previous['denominator']
                <= previous['numerator'], 'previous cone threshold fails')

    require(certificate['separation'] == {
        'threshold': 17 * 2 ** 18 - 16,
        'polynomial_difference_ascending': [-175, 175, 0],
        'bernoulli_remainder': [0, 0] + [comb(18, i) for i in range(2, 19)],
    }, 'separation algebra and sufficient threshold')
    require(certificate['saturation'] == {'below': 1038, 'above': 1039}, 'saturation indices')
    require(cases['1038']['twice_three_power_gap'] < 0 and
            cases['1039']['twice_three_power_gap'] >= 0, 'adjacent saturation comparisons')
    return {'parameter_points': len(CASE_INDICES), 'rational_envelopes': 2 * len(CASE_INDICES),
            'cone_bases': 22, 'rank_controls': len(ranks),
            'new_numerical_exclusions_Lean_checked': False, 'Collatz_proved': False}


def negative_controls(certificate: dict) -> int:
    mutations = []
    for field, value in [('Collatz_proved', True), ('new_numerical_exclusions_Lean_checked', True),
                         ('rank_requires_L_gt_2', False)]:
        c = copy.deepcopy(certificate)
        c['scope'][field] = value
        mutations.append(c)
    c = copy.deepcopy(certificate); c['rank_prefix'][1] = 9; mutations.append(c)
    c = copy.deepcopy(certificate); c['cases']['13']['numerator'] += 1; mutations.append(c)
    c = copy.deepcopy(certificate); c['cones'][0]['bases'].pop(); mutations.append(c)
    c = copy.deepcopy(certificate); c['cones'][1]['step_gap'] += 1; mutations.append(c)
    c = copy.deepcopy(certificate); c['saturation']['above'] = 1038; mutations.append(c)
    c = copy.deepcopy(certificate); c['separation']['threshold'] -= 1; mutations.append(c)
    for mutated in mutations:
        try:
            verify(mutated)
        except ValueError:
            continue
        raise ValueError('An incorrect certificate was accepted.')
    return len(mutations)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate', type=Path,
                        default=ROOT / 'evidence/cycle-mod3-certificate.json')
    args = parser.parse_args()
    try:
        data = args.certificate.read_bytes()
        certificate = json.loads(data)
        report = verify(certificate)
        report.update(status='passed', negative_controls_rejected=negative_controls(certificate),
                      certificate_sha256=hashlib.sha256(data).hexdigest(),
                      verifier_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      all_parameter_proofs='docs/MOD3_PRODUCTS.md; not proved by these finite checks')
        print(json.dumps(report, indent=2))
        return 0
    except (OSError, KeyError, TypeError, ValueError) as error:
        print(json.dumps({'status': 'failed', 'error': str(error)}))
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
