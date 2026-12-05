#!/usr/bin/env python3
"""Rebuild the published odd-word interfaces and their finite boundary checks."""
from __future__ import annotations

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
FOUNDATION_MODULES = ['Basic', 'Cycle', 'Syracuse']
MODULES = ['CycleWordForward', 'CycleWordReverse', 'CycleWordInterface', 'RawShortcutBridge']
FOUNDATIONS = {'propext', 'Classical.choice', 'Quot.sound'}
EXPECTED = {
    'CollatzWordBridge.closed_word_implies_divisibility': {'propext', 'Quot.sound'},
    'CollatzWordBridge.all_two_word_divisibility': {'propext', 'Quot.sound'},
    'CollatzWordReverse.reverse_closed_word_from_dvd': {'propext', 'Quot.sound'},
    'CollatzWordReverse.reverse_closed_word_exact': {'propext', 'Quot.sound'},
    'CollatzInterface.odd_boundary_pairwise': {'propext'},
    'RawShortcutBridge.pointwise_reachability': FOUNDATIONS,
    'RawShortcutBridge.universal_reachability': FOUNDATIONS,
    'RawShortcutBridge.odd_step_clock': {'propext', 'Quot.sound'},
    'RawShortcutBridge.even_step_clock': set(),
}


def main() -> int:
    executable = shutil.which('lean')
    if not executable:
        raise SystemExit('Lean 4.19.0 is required; put it on PATH.')
    lean = Path(executable).resolve()
    evidence = ROOT / 'evidence'
    sources = [f'CollatzResearch/{name}.lean' for name in MODULES] + ['WordAudit.lean']
    before = {name: hashlib.sha256((ROOT / 'formal' / name).read_bytes()).hexdigest()
              for name in sources}
    report = {'status': 'running', 'clean_dependency_build': True, 'trust_level': 0,
              'source_sha256': {f'formal/{name}': value for name, value in before.items()},
              'steps': [], 'scope': 'Odd-word divisibility interfaces, least-period boundary, and raw/shortcut reachability bridge.'}
    logs = []

    def save() -> None:
        (evidence / 'word-validation.json').write_text(json.dumps(report, indent=2) + '\n')
        (evidence / 'word-rebuild.log').write_text('\n'.join(logs).rstrip() + '\n')

    try:
        with tempfile.TemporaryDirectory(prefix='collatz-word-build-') as directory:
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
                if proc.returncode:
                    raise RuntimeError(f'Word check failed: {display}')
                if re.search(r'\b(sorryAx|Lean\.ofReduceBool)\b', output):
                    raise RuntimeError('Unexpected axiom in the word dependency closure.')
                return output

            version = run(['--version'], 'lean --trust=0 --version').strip()
            if not re.search(r'version 4\.19\.0(?:,|\s|\))', version):
                raise RuntimeError('Lean version does not match 4.19.0.')
            report['lean_version'] = version
            for name in FOUNDATION_MODULES + MODULES:
                output = build / 'CollatzResearch' / f'{name}.olean'
                output.parent.mkdir(parents=True, exist_ok=True)
                run(['-o', str(output), f'CollatzResearch/{name}.lean'],
                    f'lean --trust=0 -o <build>/CollatzResearch/{name}.olean CollatzResearch/{name}.lean')
            audit = run(['WordAudit.lean'], 'lean --trust=0 WordAudit.lean')
            (evidence / 'word-axioms.log').write_text(audit)
            matches = re.findall(
                r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", audit)
            observed = {}
            for name, axioms in matches:
                if name in observed:
                    raise RuntimeError('Duplicate word axiom-audit declaration.')
                observed[name] = {item.strip() for item in axioms.split(',') if item.strip()}
            if observed != EXPECTED:
                raise RuntimeError('Word axiom audit does not match expected declarations.')
            report['axioms'] = {name: sorted(values) for name, values in observed.items()}
            report['audited_declarations'] = len(observed)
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
