#!/usr/bin/env python3
"""Small exhaustive cross-checks and boundary regressions for exact research code."""
import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest

from residue_descent import State, generate, step
from verify_certificates import verify


class LabTests(unittest.TestCase):
    def test_affine_map_for_every_prefix_through_depth_nine(self):
        frontier = [State(0, 0, 1, 0, 0)]
        for k in range(1, 10):
            frontier = [child for parent in frontier for child in parent.children()]
            self.assertEqual(len(frontier), 1 << k)
            self.assertEqual(len({s.residue for s in frontier}), 1 << k)
            for state in frontier:
                for lift in (0, 1, 3):
                    n = state.residue + lift * (1 << k)
                    x = n
                    for _ in range(k):
                        x = step(x)
                    self.assertEqual((1 << k) * x, state.a * n + state.b)

    def test_exclude_one_not_the_entire_residue_class(self):
        state = State(2, 1, 3, 1, 1)
        self.assertEqual(state.minimum_above_one(), 5)
        self.assertTrue(state.certifies_descent())

    def test_strict_descent_excludes_equality(self):
        self.assertFalse(State(2, 2, 3, 2, 1).certifies_descent())

    def test_slope_below_one_alone_is_insufficient(self):
        state = State(8, 7, 243, 347, 5)
        self.assertLess(state.a, state.modulus)
        self.assertFalse(state.certifies_descent())

    def test_long_all_odd_prefix(self):
        for k in range(1, 81):
            n = (1 << (k + 1)) - 1
            value = n
            for j in range(1, k + 1):
                self.assertEqual(value % 2, 1)
                value = step(value)
                self.assertGreater(value, n)
                self.assertEqual(value + 1, 3**j * 2**(k + 1 - j))

    def test_exhaustive_small_partition_and_certified_members(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            with contextlib.redirect_stdout(io.StringIO()):
                generate(12, out)
                verify(out)
            certs = [json.loads(line) for line in (out / 'descent_certificates.jsonl').read_text().splitlines()]
            # This validates concrete representatives independently of affine arithmetic.
            for n in range(2, (1 << 13) + 2):
                matching = [s for s in certs if n % (1 << s['depth']) == s['residue']]
                self.assertLessEqual(len(matching), 1)
                if matching:
                    value = n
                    for _ in range(matching[0]['depth']):
                        value = step(value)
                    self.assertLess(value, n)
            # Make sure independent verification actually rejects a corrupted coefficient.
            path = out / 'descent_certificates.jsonl'
            lines = path.read_text().splitlines()
            record = json.loads(lines[0])
            record['b'] += 1
            lines[0] = json.dumps(record)
            path.write_text('\n'.join(lines) + '\n')
            with self.assertRaises(AssertionError):
                verify(out)


if __name__ == '__main__':
    unittest.main(verbosity=2)
