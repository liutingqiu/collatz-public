#!/usr/bin/env python3
"""Rebuild the small-cycle dependency closure in a fresh directory at trust 0."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from validate_release import sanitize


ROOT = Path(__file__).resolve().parents[1]
MODULES = [
    'Basic', 'Cycle', 'FiveSumEight', 'FiveProduct', 'FiveShortcut',
    'OddCycleBridge', 'SixSevenOddCycle',
]
FOUNDATIONS = {'propext', 'Classical.choice', 'Quot.sound'}
EXPECTED = {
    'FiveProductPreflight.no_positive_composition_sum_eight': {'propext', 'Quot.sound'},
    'FiveProductConstruction.product_identity': {'propext'},
    'FiveProductConstruction.affine_closing': {'propext', 'Quot.sound'},
    **{f'FiveProductConstruction.{name}': FOUNDATIONS for name in [
        'product_power_bounds', 'exponent_sum_eight', 'no_closed_chain_ge_three',
        'positive_odd_closed_chain_contains_one', 'no_five_odds_ordered',
        'no_shortcut_cycle_five_odds',
    ]},
    'FiveOddCycleBridge.odd_term_ge_seven': {'propext', 'Quot.sound'},
    **{f'SixSevenOddCycle.{name}': FOUNDATIONS for name in [
        'cycle_power_bounds', 'no_positive_cycle_exactly_six_odds',
        'no_positive_cycle_exactly_seven_odds', 'no_cycle_exactly_six_odds',
        'no_cycle_exactly_seven_odds',
    ]},
    'SixSevenOddCycle.six_exact_arithmetic': set(),
    'SixSevenOddCycle.seven_exact_arithmetic': set(),
}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-bin', type=Path)
    args = parser.parse_args()
    executable = args.lean_bin / 'lean' if args.lean_bin else shutil.which('lean')
    if not executable:
        parser.error('Lean 4.19.0 is required; set --lean-bin or PATH.')
    lean = Path(executable).resolve()
    if not lean.is_file():
        parser.error('The selected Lean executable does not exist.')
    evidence = ROOT / 'evidence'
    evidence.mkdir(exist_ok=True)
    sources = [f'CollatzResearch/{name}.lean' for name in MODULES] + ['CycleAudit.lean']
    before = {name: hashlib.sha256((ROOT / 'formal' / name).read_bytes()).hexdigest()
              for name in sources}
    report = {
        'status': 'running', 'clean_dependency_build': True, 'trust_level': 0,
        'compiler_sha256': hashlib.sha256(lean.read_bytes()).hexdigest(),
        'source_sha256': {f'formal/{name}': value for name, value in before.items()},
        'steps': [],
        'scope': 'Exact five, six and seven odd-state simple shortcut-cycle exclusions; no universal convergence claim.',
    }
    logs = []

    def save() -> None:
        (evidence / 'cycle-validation.json').write_text(json.dumps(report, indent=2) + '\n')
        (evidence / 'cycle-rebuild.log').write_text('\n'.join(logs).rstrip() + '\n')

    try:
        with tempfile.TemporaryDirectory(prefix='collatz-cycle-build-') as directory:
            build = Path(directory)
            env = {'PATH': str(lean.parent) + os.pathsep + os.defpath,
                   'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8', 'LEAN_PATH': str(build)}

            def run(arguments: list[str], display: str) -> str:
                command = [str(lean), '--trust=0', *arguments]
                proc = subprocess.run(command, cwd=ROOT / 'formal', env=env,
                                      text=True, capture_output=True)
                output = sanitize(proc.stdout + proc.stderr, lean.parent).replace(str(build), '<build>')
                report['steps'].append({'command': display, 'exit_code': proc.returncode})
                logs.append(f'$ {display}\n{output}\n')
                save()
                print(f'{display}: exit {proc.returncode}', flush=True)
                if proc.returncode:
                    raise RuntimeError(f'Cycle check failed: {display}')
                if re.search(r'\b(sorryAx|Lean\.ofReduceBool)\b', output):
                    raise RuntimeError('Unexpected axiom in the new cycle dependency closure.')
                return output

            version = run(['--version'], 'lean --trust=0 --version').strip()
            if not re.search(r'version 4\.19\.0(?:,|\s|\))', version):
                raise RuntimeError('Lean version does not match 4.19.0.')
            report['lean_version'] = version
            for name in MODULES:
                output = build / 'CollatzResearch' / f'{name}.olean'
                output.parent.mkdir(parents=True, exist_ok=True)
                run(['-o', str(output), f'CollatzResearch/{name}.lean'],
                    f'lean --trust=0 -o <build>/CollatzResearch/{name}.olean CollatzResearch/{name}.lean')
            audit = run(['CycleAudit.lean'], 'lean --trust=0 CycleAudit.lean')
            (evidence / 'cycle-axioms.log').write_text(audit)
            matches = re.findall(
                r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", audit)
            observed = {}
            for name, axioms in matches:
                if name in observed:
                    raise RuntimeError('Duplicate axiom-audit declaration.')
                observed[name] = {item.strip() for item in axioms.split(',') if item.strip()}
            if observed != EXPECTED:
                raise RuntimeError('Axiom audit does not match the complete expected declaration set.')
            report['axioms'] = {name: sorted(values) for name, values in observed.items()}
            report['audited_declarations'] = len(observed)
            report['trivial_cycle_boundary_checked'] = True
            if any(hashlib.sha256((ROOT / 'formal' / name).read_bytes()).hexdigest() != value
                   for name, value in before.items()):
                raise RuntimeError('A source file changed during validation.')
            report['source_files_unchanged'] = True
            report['status'] = 'passed'
    except (OSError, RuntimeError) as error:
        report['status'] = 'failed'
        report['error'] = sanitize(str(error), lean.parent)
        save()
        return 1
    save()
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
