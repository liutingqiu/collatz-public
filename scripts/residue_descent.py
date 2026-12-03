#!/usr/bin/env python3
"""Generate exact, disjoint, finite-time descent certificates.

For n = r (mod 2**depth), the first `depth` shortcut-Collatz parities
are fixed and T**depth(n) = (a*n+b)/2**depth.  This program only removes
a class when the affine inequality holds for EVERY n > 1 in that class.
No empirical cutoff and no floating-point logarithms enter a certificate.
"""
from __future__ import annotations

import argparse
import csv
from dataclasses import asdict, dataclass
from fractions import Fraction
import json
from pathlib import Path


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


@dataclass(frozen=True, slots=True)
class State:
    depth: int
    residue: int
    a: int
    b: int
    odd_steps: int

    @property
    def modulus(self) -> int:
        return 1 << self.depth

    def minimum_above_one(self) -> int:
        r, modulus = self.residue, self.modulus
        return r if r > 1 else r + modulus

    def certifies_descent(self) -> bool:
        gap = self.modulus - self.a
        return gap > 0 and gap * self.minimum_above_one() > self.b

    def children(self):
        modulus = self.modulus
        for high_bit in (0, 1):
            r = self.residue + high_bit * modulus
            numerator = self.a * r + self.b
            assert numerator % modulus == 0
            parity = (numerator // modulus) % 2
            yield State(
                self.depth + 1,
                r,
                self.a * (3 if parity else 1),
                3 * self.b + modulus if parity else self.b,
                self.odd_steps + parity,
            )


def generate(max_depth: int, out_dir: Path) -> dict:
    if not 1 <= max_depth <= 36:
        raise ValueError('depth must be between 1 and 36; frontier growth is exponential')
    out_dir.mkdir(parents=True, exist_ok=True)
    frontier = [State(0, 0, 1, 0, 0)]
    rows = []
    certificate_count = 0
    certificate_path = out_dir / 'descent_certificates.jsonl'
    frontier_path = out_dir / 'frontier.jsonl'
    with certificate_path.open('w') as certificates:
        for depth in range(1, max_depth + 1):
            remaining = []
            new_count = 0
            for state in frontier:
                for child in state.children():
                    if child.certifies_descent():
                        certificates.write(json.dumps(asdict(child), sort_keys=True) + '\n')
                        new_count += 1
                    else:
                        remaining.append(child)
            frontier = remaining
            certificate_count += new_count
            density = Fraction(len(frontier), 1 << depth)
            row = {
                'depth': depth,
                'new_certificates': new_count,
                'total_certificates': certificate_count,
                'unresolved_residue_classes': len(frontier),
                'modulus': 1 << depth,
                'unresolved_density_exact': str(density),
                'unresolved_density_decimal': f'{float(density):.12f}',
            }
            rows.append(row)
            print(json.dumps(row, sort_keys=True), flush=True)
    with frontier_path.open('w') as handle:
        for state in frontier:
            handle.write(json.dumps(asdict(state), sort_keys=True) + '\n')
    with (out_dir / 'residue_summary.csv').open('w', newline='') as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    summary = {
        'map': 'T(n)=n/2 if n even, (3n+1)/2 if n odd',
        'domain': 'integers n > 1',
        'certificate_rule': '(2^k-a)>0 and (2^k-a)*min(n>1,n=r mod 2^k)>b',
        'maximum_depth': max_depth,
        'certificate_count': certificate_count,
        'frontier_count': len(frontier),
        'rows': rows,
        'warning': 'Finite residue certification is not a proof of Collatz; every finite depth has an unresolved class.',
    }
    (out_dir / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    return summary


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--depth', type=int, default=24)
    parser.add_argument('--out', type=Path, default=Path('results'))
    args = parser.parse_args()
    generate(args.depth, args.out)
