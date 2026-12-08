#!/usr/bin/env python3
"""Rebuild finite-prefix and conditional signed-tail results with Lean 4.19.0."""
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
MODULES = ['Basic', 'Cycle', 'PrefixDivisibility', 'FixedDenominatorCollision',
           'SignedTailMinimum', 'SignedTailControls']
SELECTED = MODULES[2:]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-bin', type=Path)
    args = parser.parse_args()
    executable = args.lean_bin / 'lean' if args.lean_bin else shutil.which('lean')
    if not executable or not Path(executable).is_file():
        parser.error('Lean 4.19.0 is required; set --lean-bin or PATH.')
    lean = Path(executable).resolve()
    expected_file = ROOT / 'evidence/prefix-tail-expected-axioms.json'
    expected = {k: set(v) for k, v in json.loads(expected_file.read_text()).items()}
    if len(expected) != 48 or any(v - {'propext', 'Quot.sound', 'Classical.choice'}
                                  for v in expected.values()):
        raise ValueError('Unexpected prefix/tail audit specification.')
    declared = set()
    namespaces = {'PrefixDivisibility': 'CollatzResearch.JointSpacing',
                  'FixedDenominatorCollision': 'CollatzResearch.FixedDenominatorCollision',
                  'SignedTailMinimum': 'CollatzResearch.SignedTailMinimum',
                  'SignedTailControls': 'CollatzResearch.SignedTailMinimum.Controls'}
    for name in SELECTED:
        text = (ROOT / 'formal/CollatzResearch' / f'{name}.lean').read_text()
        declared.update(namespaces[name] + '.' + n
                        for n in re.findall(r'^theorem\s+(\w+)', text, re.M))
    if declared != set(expected):
        raise ValueError('Audit does not cover exactly the selected theorem declarations.')
    sources = [f'CollatzResearch/{n}.lean' for n in MODULES] + ['PrefixTailAudit.lean']
    before = {n: hashlib.sha256((ROOT / 'formal' / n).read_bytes()).hexdigest()
              for n in sources}
    report = {
        'status': 'running', 'trust_level': 0, 'fresh_project_dependency_build': True,
        'project_modules_rebuilt': len(MODULES), 'steps': [],
        'source_sha256': {f'formal/{n}': v for n, v in before.items()},
        'expected_axioms_sha256': hashlib.sha256(expected_file.read_bytes()).hexdigest(),
        'scope': 'Finite shared-prefix arithmetic and signed tail minima conditional on actual-orbit injectivity; no global convergence claim.',
    }
    evidence = ROOT / 'evidence'
    logs = []

    def save() -> None:
        (evidence / 'prefix-tail-validation.json').write_text(json.dumps(report, indent=2) + '\n')
        (evidence / 'prefix-tail-rebuild.log').write_text('\n'.join(logs).rstrip() + '\n')

    try:
        with tempfile.TemporaryDirectory(prefix='collatz-prefix-tail-') as tmp:
            build = Path(tmp)
            env = {'PATH': str(lean.parent) + os.pathsep + os.defpath,
                   'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8',
                   'LEAN_PATH': str(build), 'LEAN_SRC_PATH': str(build)}

            def run(arguments: list[str], display: str) -> str:
                proc = subprocess.run([str(lean), '--trust=0', *arguments],
                                      cwd=ROOT / 'formal', env=env, text=True,
                                      capture_output=True, timeout=240)
                output = sanitize(proc.stdout + proc.stderr, lean.parent).replace(tmp, '<build>')
                report['steps'].append({'command': display, 'exit_code': proc.returncode})
                logs.append(f'$ {display}\n{output}')
                save()
                print(f'{display}: exit {proc.returncode}', flush=True)
                if proc.returncode:
                    raise RuntimeError(f'Prefix/tail rebuild failed: {display}')
                return output

            version = run(['--version'], 'lean --trust=0 --version').strip()
            if not re.search(r'version 4\.19\.0(?:,|\s|\))', version):
                raise RuntimeError('Lean version does not match 4.19.0.')
            report['lean_version'] = version
            report['lean_commit'] = run(['--githash'], 'lean --trust=0 --githash').strip()
            for name in MODULES:
                dest = build / 'CollatzResearch' / f'{name}.olean'
                dest.parent.mkdir(parents=True, exist_ok=True)
                run(['-o', str(dest), f'CollatzResearch/{name}.lean'],
                    f'lean --trust=0 -o <build>/CollatzResearch/{name}.olean CollatzResearch/{name}.lean')
            audit = run(['PrefixTailAudit.lean'], 'lean --trust=0 PrefixTailAudit.lean')
            (evidence / 'prefix-tail-axioms.log').write_text(audit)
            observed = {}
            for name, axioms in re.findall(
                    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", audit):
                if name in observed:
                    raise RuntimeError('Duplicate declaration in prefix/tail audit.')
                observed[name] = {a.strip() for a in axioms.split(',') if a.strip()}
            if observed != expected:
                raise RuntimeError('Complete prefix/tail declaration and axiom sets do not match.')
            rechecked = re.findall(r'^KERNEL_VALUE_OK (\S+)$', audit, re.M)
            rejected = re.findall(r'^INVALID_VALUE_REJECTED (\S+)$', audit, re.M)
            if len(rechecked) != 48 or set(rechecked) != set(expected):
                raise RuntimeError('Actual theorem proof-value audit is incomplete.')
            if len(rejected) != 48 or set(rejected) != set(expected):
                raise RuntimeError('Invalid proof-value controls are incomplete.')
            if any(hashlib.sha256((ROOT / 'formal' / n).read_bytes()).hexdigest() != v
                   for n, v in before.items()):
                raise RuntimeError('A prefix/tail source changed during validation.')
            report.update(status='passed', audited_declarations=len(observed),
                          actual_proof_values_checked=len(rechecked),
                          invalid_proof_values_rejected=len(rejected),
                          final_interfaces_checked=7, source_files_unchanged=True,
                          native_reduction_in_selected_dependencies=False,
                          axioms={k: sorted(v) for k, v in observed.items()})
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as error:
        report.update(status='failed', error=sanitize(str(error), lean.parent))
        save()
        return 1
    save()
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
