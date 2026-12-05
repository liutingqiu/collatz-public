#!/usr/bin/env python3
"""Replay the finite repeated-word boundary and raw/shortcut clock checks."""
from __future__ import annotations

import itertools
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def prefix_coeff(word: tuple[int, ...]) -> int:
    prefix = 0
    result = 0
    for exponent in word:
        result = 3 * result + 2 ** prefix
        prefix += exponent
    return result


def word_row(word: tuple[int, ...]) -> dict | None:
    denominator = 2 ** sum(word) - 3 ** len(word)
    coefficient = prefix_coeff(word)
    if denominator <= 0 or coefficient % denominator:
        return None
    initial_state = coefficient // denominator
    states = [initial_state]
    for exponent in word:
        numerator = 3 * states[-1] + 1
        if numerator % (2 ** exponent) or numerator % (2 ** (exponent + 1)) == 0:
            raise AssertionError((word, state, exponent))
        states.append(numerator // (2 ** exponent))
    full = []
    for state, exponent in zip(states[:-1], word):
        full.append(state)
        numerator = 3 * state + 1
        full.extend(numerator // (2 ** r) for r in range(1, exponent))
    expected = [value // 2 if value % 2 == 0 else (3 * value + 1) // 2
                for value in full]
    if expected != full[1:] + full[:1] or states[-1] != initial_state:
        raise AssertionError((word, states, full))
    return {'word': list(word), 'x': states[0], 'full_states': full,
            'full_pairwise': len(full) == len(set(full))}


def main() -> int:
    rows = []
    tested = 0
    for length in range(1, 7):
        for word in itertools.product(range(1, 5), repeat=length):
            tested += 1
            row = word_row(word)
            if row is not None:
                rows.append(row)
    assert tested == 5460
    assert [row['word'] for row in rows] == [[2], [2, 2], [2, 2, 2],
                                             [2, 2, 2, 2], [2, 2, 2, 2, 2],
                                             [2, 2, 2, 2, 2, 2]]
    assert rows[0]['full_pairwise'] and all(not row['full_pairwise'] for row in rows[1:])
    result = {'status': 'passed', 'words_tested': tested, 'reverse_hits': len(rows),
              'rows': rows, 'complete_collatz_proof': False,
              'scope': 'Finite exact replay for exponents 1..4 and lengths 1..6.'}
    (ROOT / 'evidence/word-replay.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': 'passed', 'words_tested': tested,
                      'reverse_hits': len(rows), 'complete_collatz_proof': False}))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
