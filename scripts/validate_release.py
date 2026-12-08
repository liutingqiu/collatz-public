#!/usr/bin/env python3
"""Rebuild curated sources and record relative, identity-free evidence."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]


def sanitize(text: str, tool_bin: Path) -> str:
    for value, replacement in sorted(
        [(str(ROOT), '<repository>'), (str(tool_bin), '<toolchain>'),
         (str(Path.home()), '<home>')], key=lambda item: -len(item[0])
    ):
        text = text.replace(value, replacement)
    text = re.sub(r'/home/[A-Za-z0-9_.-]+', '<home>', text)
    text = re.sub(r'/Users/[A-Za-z0-9_.-]+', '<home>', text)
    text = re.sub(r'(Lean \(version [^,]+), [^,]+, commit ', r'\1, <platform>, commit ', text)
    return text


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-bin', type=Path)
    parser.add_argument('--depth', type=int, default=24)
    args = parser.parse_args()
    if args.lean_bin:
        tool_bin = args.lean_bin.resolve()
    else:
        executable = shutil.which('lean')
        if not executable:
            parser.error('Lean 4.19.0 is required; set --lean-bin or PATH.')
        tool_bin = Path(executable).resolve().parent
    lean, lake = tool_bin / 'lean', tool_bin / 'lake'
    if not lean.is_file() or not lake.is_file():
        parser.error('The selected bin directory must contain lean and lake.')
    if not 1 <= args.depth <= 36:
        parser.error('Depth must be between 1 and 36.')

    evidence = ROOT / 'evidence'
    evidence.mkdir(exist_ok=True)
    artifacts = ROOT / '.artifacts' / f'residue-depth-{args.depth}'
    env = os.environ.copy()
    env['PATH'] = str(tool_bin) + os.pathsep + env.get('PATH', '')
    report = {'status': 'running', 'steps': [], 'source_sha256': {}}
    for path in sorted((ROOT / 'formal').rglob('*.lean')):
        if '.lake' not in path.parts:
            report['source_sha256'][path.relative_to(ROOT).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()

    def save() -> None:
        (evidence / 'validation.json').write_text(json.dumps(report, indent=2) + '\n')

    def run(command: list[str], display: str, cwd: Path, log: str) -> str:
        proc = subprocess.run(command, cwd=cwd, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = sanitize(proc.stdout, tool_bin)
        (evidence / log).write_text(output)
        report['steps'].append({'command': display, 'exit_code': proc.returncode, 'log': log})
        save()
        print(f'{display}: exit {proc.returncode}', flush=True)
        if proc.returncode:
            print(output[-6000:])
            raise RuntimeError(f'Validation failed: {display}')
        return output

    try:
        version = run([str(lean), '--version'], 'lean --version', ROOT, 'toolchain.log').strip()
        report['lean_version'] = version
        if not re.search(r'version 4\.19\.0(?:,|\s|\))', version):
            raise RuntimeError('The actual Lean version does not match 4.19.0.')
        report['clean_lean_build'] = not (ROOT / 'formal/.lake/build').exists()
        run([str(lake), 'build', 'CollatzResearch'], 'lake build CollatzResearch', ROOT / 'formal', 'lean-build.log')
        audit = run([str(lake), 'env', 'lean', 'Audit.lean'], 'lake env lean Audit.lean', ROOT / 'formal', 'axioms.log')
        if 'sorryAx' in audit:
            raise RuntimeError('The audited theorem dependencies include sorryAx.')
        report['native_reduction_in_audited_dependencies'] = 'Lean.ofReduceBool' in audit
        run([sys.executable, 'scripts/check_cycle_results.py', '--lean-bin', str(tool_bin)],
            'python3 scripts/check_cycle_results.py --lean-bin <toolchain>', ROOT, 'cycle-check.log')
        run([sys.executable, 'scripts/check_mod3_results.py', '--lean-bin', str(tool_bin)],
            'python3 scripts/check_mod3_results.py --lean-bin <toolchain>', ROOT, 'cycle-mod3-check.log')
        run([sys.executable, 'scripts/verify_mod3_certificate.py'],
            'python3 scripts/verify_mod3_certificate.py', ROOT, 'cycle-mod3-arithmetic.log')
        run([sys.executable, 'scripts/check_clock_results.py', '--lean-bin', str(tool_bin)],
            'python3 scripts/check_clock_results.py --lean-bin <toolchain>', ROOT, 'clock-check.log')
        run([sys.executable, 'scripts/check_prefix_tail_results.py', '--lean-bin', str(tool_bin)],
            'python3 scripts/check_prefix_tail_results.py --lean-bin <toolchain>', ROOT, 'prefix-tail-check.log')
        run([sys.executable, 'scripts/check_word_results.py'],
            'python3 scripts/check_word_results.py', ROOT, 'word-check.log')
        run([sys.executable, 'scripts/check_word_replay.py'],
            'python3 scripts/check_word_replay.py', ROOT, 'word-replay.log')
        run([sys.executable, 'scripts/check_cycle_word_screen.py'],
            'python3 scripts/check_cycle_word_screen.py', ROOT, 'cycle-word-screen.log')
        report['python_version'] = '.'.join(map(str, sys.version_info[:3]))
        run([sys.executable, 'scripts/test_lab.py'], 'python3 scripts/test_lab.py', ROOT, 'python-tests.log')
        run([sys.executable, 'scripts/test_publication.py'], 'python3 scripts/test_publication.py', ROOT, 'publication-tests.log')
        relative_artifacts = artifacts.relative_to(ROOT).as_posix()
        run([sys.executable, 'scripts/residue_descent.py', '--depth', str(args.depth), '--out', relative_artifacts],
            f'python3 scripts/residue_descent.py --depth {args.depth} --out {relative_artifacts}', ROOT, 'residue-generation.log')
        run([sys.executable, 'scripts/verify_certificates.py', '--out', relative_artifacts],
            f'python3 scripts/verify_certificates.py --out {relative_artifacts}', ROOT, 'residue-verification.log')
        for src, dest in [('summary.json', 'residue-summary.json'), ('verification.json', 'residue-verification.json')]:
            shutil.copyfile(artifacts / src, evidence / dest)
        report['status'] = 'passed'
    except (OSError, RuntimeError) as error:
        report['status'] = 'failed'
        report['error'] = sanitize(str(error), tool_bin)
        save()
        return 1
    save()
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
