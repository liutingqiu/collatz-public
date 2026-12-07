#!/usr/bin/env python3
"""Rebuild the actual-cycle mod-3 closure from source and audit all new theorems."""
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
    'DistinctProduct', 'CycleMod3Adapter', 'CycleMod3RunIntervals',
    'NonThreeExclusions', 'Fixed1024',
]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-bin', type=Path)
    args = parser.parse_args()
    executable = args.lean_bin / 'lean' if args.lean_bin else shutil.which('lean')
    if not executable or not Path(executable).is_file():
        parser.error('Lean 4.19.0 is required; set --lean-bin or PATH.')
    lean = Path(executable).resolve()
    expected_file = ROOT / 'evidence/cycle-mod3-expected-axioms.json'
    expected = {k: set(v) for k, v in json.loads(expected_file.read_text()).items()}
    if len(expected) != 94 or any(v - {'propext', 'Quot.sound', 'Classical.choice'}
                                  for v in expected.values()):
        raise ValueError('Unexpected audit specification.')
    source_names = [f'CollatzResearch/{n}.lean' for n in MODULES] + ['CycleMod3Audit.lean']
    before = {n: hashlib.sha256((ROOT / 'formal' / n).read_bytes()).hexdigest()
              for n in source_names}
    report = {
        'status': 'running', 'trust_level': 0, 'fresh_project_dependency_build': True,
        'project_modules_rebuilt': len(MODULES), 'steps': [],
        'source_sha256': {f'formal/{n}': v for n, v in before.items()},
        'expected_axioms_sha256': hashlib.sha256(expected_file.read_bytes()).hexdigest(),
        'scope': 'Actual simple shortcut-cycle mod-3/product/rank interfaces, fixed counts 13,30,35,40,1024 and the two stated unbounded cone exclusions; no full Collatz proof.',
    }
    evidence = ROOT / 'evidence'
    logs = []

    def save() -> None:
        (evidence / 'cycle-mod3-validation.json').write_text(json.dumps(report, indent=2) + '\n')
        (evidence / 'cycle-mod3-rebuild.log').write_text('\n'.join(logs).rstrip() + '\n')

    try:
        with tempfile.TemporaryDirectory(prefix='collatz-mod3-') as tmp:
            build = Path(tmp)
            env = {'PATH': str(lean.parent) + os.pathsep + os.defpath,
                   'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8', 'LEAN_PATH': str(build)}

            def run(arguments: list[str], display: str) -> str:
                proc = subprocess.run([str(lean), '--trust=0', *arguments],
                                      cwd=ROOT / 'formal', env=env, text=True,
                                      capture_output=True, timeout=180)
                output = sanitize(proc.stdout + proc.stderr, lean.parent).replace(tmp, '<build>')
                report['steps'].append({'command': display, 'exit_code': proc.returncode})
                logs.append(f'$ {display}\n{output}')
                save()
                print(f'{display}: exit {proc.returncode}', flush=True)
                if proc.returncode:
                    raise RuntimeError(f'Mod-3 rebuild failed: {display}')
                if re.search(r'\b(sorryAx|Lean\.ofReduceBool)\b', output):
                    raise RuntimeError('Forbidden axiom in the mod-3 dependency closure.')
                return output

            version = run(['--version'], 'lean --trust=0 --version').strip()
            if not re.search(r'version 4\.19\.0(?:,|\s|\))', version):
                raise RuntimeError('Lean version does not match 4.19.0.')
            report['lean_version'] = version
            for name in MODULES:
                dest = build / 'CollatzResearch' / f'{name}.olean'
                dest.parent.mkdir(parents=True, exist_ok=True)
                run(['-o', str(dest), f'CollatzResearch/{name}.lean'],
                    f'lean --trust=0 -o <build>/CollatzResearch/{name}.olean CollatzResearch/{name}.lean')
            audit = run(['CycleMod3Audit.lean'], 'lean --trust=0 CycleMod3Audit.lean')
            (evidence / 'cycle-mod3-axioms.log').write_text(audit)
            observed = {}
            for name, axioms in re.findall(
                    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", audit):
                if name in observed:
                    raise RuntimeError('Duplicate axiom declaration in audit.')
                observed[name] = {a.strip() for a in axioms.split(',') if a.strip()}
            if observed != expected:
                raise RuntimeError('The complete expected declaration and axiom sets do not match.')
            if any(hashlib.sha256((ROOT / 'formal' / n).read_bytes()).hexdigest() != v
                   for n, v in before.items()):
                raise RuntimeError('A source file changed during validation.')
            report.update(status='passed', audited_declarations=len(observed),
                          source_files_unchanged=True,
                          axioms={k: sorted(v) for k, v in observed.items()})
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as error:
        report.update(status='failed', error=sanitize(str(error), lean.parent))
        save()
        return 1
    save()
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
