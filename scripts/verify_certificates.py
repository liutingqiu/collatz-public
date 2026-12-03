#!/usr/bin/env python3
"""Independent certificate checker; does not import the generator.

Replays the parity word from a residue, reconstructs its affine map,
checks each universal descent inequality and checks partition completeness
using disjoint integer intervals after reversing residue bits.
The interval method avoids quadratic pairwise comparisons.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path


def records(path):
    with path.open() as handle:
        for line in handle:
            yield json.loads(line)


def replay(record):
    k, r = record['depth'], record['residue']
    assert k >= 1 and 0 <= r < (1 << k)
    a, b, n, odds = 1, 0, r, 0
    for j in range(k):
        if n % 2:
            n = (3 * n + 1) // 2
            a, b, odds = 3 * a, 3 * b + (1 << j), odds + 1
        else:
            n //= 2
    assert a == 3 ** odds
    assert (a, b, odds) == (record['a'], record['b'], record['odd_steps'])
    assert (a * r + b) == n * (1 << k)
    # Verify the affine map at other points in the infinite cylinder too.
    for multiplier in (1, 2, 7):
        initial = r + multiplier * (1 << k)
        value = initial
        for _ in range(k):
            value = value // 2 if value % 2 == 0 else (3 * value + 1) // 2
        assert value * (1 << k) == a * initial + b
    return a, b


def reversed_bits(r, k):
    value = 0
    for _ in range(k):
        value = 2 * value + r % 2
        r //= 2
    return value


def verify(directory):
    summary = json.loads((directory / 'summary.json').read_text())
    depth = summary['maximum_depth']
    intervals = []
    certified_count = 0
    for record in records(directory / 'descent_certificates.jsonl'):
        k, r = record['depth'], record['residue']
        assert k <= depth
        a, b = replay(record)
        minimum = r if r > 1 else r + (1 << k)
        assert (1 << k) > a
        assert ((1 << k) - a) * minimum > b
        left = reversed_bits(r, k) << (depth - k)
        intervals.append((left, left + (1 << (depth - k))))
        certified_count += 1
    frontier_count = 0
    has_all_odd_obstruction = False
    for record in records(directory / 'frontier.jsonl'):
        k, r = record['depth'], record['residue']
        assert k == depth
        a, b = replay(record)
        minimum = r if r > 1 else r + (1 << k)
        assert not ((1 << k) > a and ((1 << k) - a) * minimum > b)
        left = reversed_bits(r, k)
        intervals.append((left, left + 1))
        frontier_count += 1
        has_all_odd_obstruction |= r == (1 << depth) - 1
    intervals.sort()
    cursor = 0
    for left, right in intervals:
        assert left == cursor, ('gap_or_overlap', cursor, left, right)
        cursor = right
    assert cursor == 1 << depth
    assert certified_count == summary['certificate_count']
    assert frontier_count == summary['frontier_count']
    assert has_all_odd_obstruction
    result = {
        'verified': True,
        'certificate_count': certified_count,
        'frontier_count': frontier_count,
        'max_depth': depth,
        'partition': 'disjoint and exhaustive over every residue modulo 2^max_depth',
        'unresolved_density': str(Fraction(frontier_count, 1 << depth)),
        'all_odd_obstruction_present': has_all_odd_obstruction,
        'scope': 'exact finite residue computation, not a proof of Collatz and not Lean-verified',
    }
    (directory / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=Path('results'))
    verify(parser.parse_args().out)
