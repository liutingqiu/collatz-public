#!/usr/bin/env python3
"""Check staged files, all reachable history, and collective commit identity.

Private denylist values are read locally and never included in output.
This is an automated screening step, not a guarantee that all secrets are detected.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import unicodedata


ROOT = Path(__file__).resolve().parents[1]
AUTHOR = 'Collatz Research contributors'
EMAIL = 'contributors@example.invalid'
PATTERNS = {
    'personal_home_path': re.compile(r'(?:/home/|/Users/)[A-Za-z0-9_.-]+(?:/|\b)|[A-Za-z]:[\\/]Users[\\/][A-Za-z0-9_.-]+'),
    'email_address': re.compile(r'[A-Za-z0-9.!#$%&*+/=?^_`{|}~-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+'),
    'private_key': re.compile(r'-----BEGIN (?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----'),
    'access_token': re.compile(r'\b(?:gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|AKIA[A-Z0-9]{16}|sk-[A-Za-z0-9_-]{24,})\b'),
    'conversation_identifier': re.compile(r'\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b', re.I),
    'private_app_link': re.compile(r'(?:codex|plugin|file)://'),
    'network_address': re.compile(r'(?<![\w.])(?:\d{1,3}\.){3}\d{1,3}(?![\w.])'),
    'credential_assignment': re.compile(r'''(?im)^\s*(?:export\s+)?[A-Za-z_]*(?:TOKEN|PASSWORD|API_KEY|SECRET_KEY|ACCESS_KEY)[A-Za-z_]*\s*[:=]\s*["']?[A-Za-z0-9_./+=-]{12,}'''),
}
EXCLUDED_PARTS = {'.tools', '.artifacts', '.lake', '__pycache__', 'node_modules'}
SENSITIVE_SUFFIXES = {'.pem', '.key', '.p12', '.pfx', '.kdbx'}


def git(*args: str, check: bool = True) -> subprocess.CompletedProcess:
    return subprocess.run(['git', *args], cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, check=check)


def normalized(text: str) -> str:
    return unicodedata.normalize('NFKC', text).casefold()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--denylist', type=Path)
    parser.add_argument('--report', type=Path)
    parser.add_argument('--for-push', metavar='REMOTE_URL')
    args = parser.parse_args()
    git_dir = Path(git('rev-parse', '--absolute-git-dir').stdout.decode().strip())
    report_path = args.report or git_dir / 'publication-check.json'
    denylist_path = args.denylist or git_dir / 'publication-denylist.json'
    terms = []
    if denylist_path.is_file():
        terms = [normalized(value) for value in json.loads(denylist_path.read_text()).get('terms', []) if value]
    issues = []
    scanned_objects = set()

    def issue(location: str, rule: str) -> None:
        entry = {'location': location, 'rule': rule}
        if entry not in issues:
            issues.append(entry)

    def safe_location(path: str) -> str:
        if any(term in normalized(path) for term in terms):
            return '<redacted-path>'
        if any(pattern.search(path) for pattern in PATTERNS.values()):
            return '<redacted-path>'
        return path

    def excluded_path(path: str) -> bool:
        return (bool(set(Path(path).parts) & EXCLUDED_PARTS)
                or Path(path).name.startswith('.env')
                or Path(path).suffix.lower() in SENSITIVE_SUFFIXES)

    def scan(data: bytes, location: str) -> None:
        text = data.decode('utf-8', errors='replace')
        folded = normalized(text)
        if any(term in folded for term in terms):
            issue(location, 'private_identity_denylist')
        for rule, pattern in PATTERNS.items():
            for match in pattern.finditer(text):
                if rule == 'email_address' and match.group(0).lstrip('`') == EMAIL:
                    continue
                issue(location, rule)
                break

    if args.for_push is not None:
        config_path = git_dir / 'publication-config.json'
        config = json.loads(config_path.read_text()) if config_path.is_file() else {}
        if not config.get('public_owner_approved') or not config.get('public_remote'):
            issue('<destination>', 'publication_destination_not_approved')
        elif args.for_push != config['public_remote']:
            issue('<destination>', 'publication_destination_mismatch')
        scan(args.for_push.encode(), '<destination>')
        if not terms:
            issue('<destination>', 'private_identity_check_not_configured')

    staged = git('ls-files', '--stage', '-z').stdout.split(b'\0')
    file_count = 0
    manifest = hashlib.sha256()
    for entry in staged:
        if not entry:
            continue
        metadata, raw_path = entry.split(b'\t', 1)
        mode, oid, stage = metadata.decode().split()
        path = raw_path.decode('utf-8', errors='replace')
        file_count += 1
        # Never print a filename that itself contains a denied identity.
        location = safe_location(path)
        scan(raw_path, location)
        if excluded_path(path):
            issue(location, 'excluded_file')
        if mode != '100644' and mode != '100755':
            issue(location, 'non_regular_or_unmerged_file')
            continue
        if stage != '0':
            issue(location, 'unmerged_file')
        data = git('cat-file', 'blob', oid).stdout
        if b'\0' in data:
            issue(location, 'binary_requires_manual_review')
        scan(data, location)
        scanned_objects.add(oid)
        if path != 'evidence/publication-check.json':
            manifest.update(raw_path + b'\0' + hashlib.sha256(data).digest())

    refs = git('rev-list', '--all', check=False)
    commits = refs.stdout.decode().splitlines() if refs.returncode == 0 else []
    for commit in commits:
        raw = git('cat-file', 'commit', commit).stdout
        scan(raw, '<commit>')
        headers = raw.split(b'\n\n', 1)[0].decode('utf-8', errors='replace')
        for role in ['author', 'committer']:
            match = re.search(r'^' + role + r' (.*?) <(.*?)> \d+ ([+-]\d{4})$', headers, re.M)
            if not match or match.groups() != (AUTHOR, EMAIL, '+0000'):
                issue('<commit>', 'non_collective_commit_identity_or_timezone')
        if '\ngpgsig ' in '\n' + headers:
            issue('<commit>', 'personal_signature_requires_review')
    objects = git('rev-list', '--objects', '--all', check=False)
    if objects.returncode == 0:
        for row in objects.stdout.splitlines():
            oid = row.split(b' ', 1)[0].decode()
            raw_path = row.split(b' ', 1)[1] if b' ' in row else b''
            scan(raw_path, '<history-path>')
            if raw_path and excluded_path(raw_path.decode('utf-8', errors='replace')):
                issue('<history-path>', 'excluded_file')
            if oid in scanned_objects:
                continue
            kind = git('cat-file', '-t', oid).stdout.strip()
            if kind in {b'blob', b'tag'}:
                content = git('cat-file', kind.decode(), oid).stdout
                scan(content, '<history-object>')
                if b'\0' in content:
                    issue('<history-object>', 'binary_requires_manual_review')
                if kind == b'tag':
                    header = content.split(b'\n\n', 1)[0].decode('utf-8', errors='replace')
                    tagger = re.search(r'^tagger (.*?) <(.*?)> \d+ ([+-]\d{4})$', header, re.M)
                    if not tagger or tagger.groups() != (AUTHOR, EMAIL, '+0000'):
                        issue('<tag>', 'non_collective_tag_identity_or_timezone')
                scanned_objects.add(oid)

    report = {'status': 'passed' if not issues else 'failed',
              'staged_files_checked': file_count,
              'reachable_commits_checked': len(commits),
              'private_denylist_applied': bool(terms),
              'staged_manifest_sha256_excluding_report': manifest.hexdigest(),
              'issues': issues,
              'scope': 'Automated staged-content and reachable-history screening; publication also requires material review and destination verification.'}
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))
    return 0 if not issues else 1


if __name__ == '__main__':
    raise SystemExit(main())
