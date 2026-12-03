#!/usr/bin/env python3
"""Exercise publication checks against staged and historical disclosures."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


SCANNER = Path(__file__).with_name('check_publication.py')


class PublicationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / 'scripts').mkdir()
        shutil.copyfile(SCANNER, self.root / 'scripts/check_publication.py')
        self.run_git('init', '--initial-branch=main')
        self.run_git('config', 'user.name', 'Collatz Research contributors')
        self.run_git('config', 'user.email', 'contributors@example.invalid')
        self.run_git('config', 'commit.gpgsign', 'false')
        (self.root / '.git/publication-denylist.json').write_text(json.dumps({'terms': ['synthetic-private-identity']}))
        (self.root / 'result.txt').write_text('A local mathematical result.\n')
        self.run_git('add', 'scripts/check_publication.py', 'result.txt')

    def run_git(self, *args):
        env = os.environ.copy()
        env.update({'GIT_AUTHOR_DATE': '2000-01-01T00:00:00+00:00',
                    'GIT_COMMITTER_DATE': '2000-01-01T00:00:00+00:00'})
        return subprocess.run(['git', '-c', 'core.hooksPath=/dev/null', *args], cwd=self.root,
                              env=env, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    def check(self, *args):
        proc = subprocess.run([sys.executable, 'scripts/check_publication.py', *args],
                              cwd=self.root, capture_output=True, text=True)
        report = json.loads((self.root / 'evidence/publication-check.json').read_text())
        return proc, report

    def test_neutral_staged_content_passes(self):
        proc, report = self.check()
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertEqual(report['status'], 'passed')

    def test_reserved_collective_email_in_markdown_passes(self):
        (self.root / 'result.txt').write_text('Collective identity: `contributors@example.invalid`.\n')
        self.run_git('add', 'result.txt')
        proc, report = self.check()
        self.assertEqual(proc.returncode, 0, proc.stdout)

    def test_staged_email_is_rejected_without_echoing_it(self):
        value = 'someone' + '@' + 'example.test'
        (self.root / 'result.txt').write_text(value)
        self.run_git('add', 'result.txt')
        proc, report = self.check()
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn('email_address', [item['rule'] for item in report['issues']])
        self.assertNotIn(value, proc.stdout)

    def test_removed_historical_disclosure_is_still_rejected(self):
        value = 'synthetic-private-identity'
        (self.root / 'result.txt').write_text(value)
        self.run_git('add', 'result.txt')
        self.run_git('commit', '-m', 'Initial sample')
        (self.root / 'result.txt').write_text('A sanitized replacement.\n')
        self.run_git('add', 'result.txt')
        self.run_git('commit', '-m', 'Replace sample')
        proc, report = self.check()
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn('private_identity_denylist', [item['rule'] for item in report['issues']])
        self.assertNotIn(value, proc.stdout)

    def test_unapproved_commit_author_is_rejected(self):
        self.run_git('config', 'user.name', 'Unapproved Person')
        self.run_git('commit', '-m', 'Sample')
        proc, report = self.check()
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn('non_collective_commit_identity_or_timezone', [item['rule'] for item in report['issues']])

    def test_unconfigured_push_destination_is_rejected(self):
        proc, report = self.check('--for-push', 'https://example.invalid/research.git')
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn('publication_destination_not_approved', [item['rule'] for item in report['issues']])

    def test_approved_github_identity_can_be_public(self):
        destination = 'https://github.com/approved-owner/public-math.git'
        (self.root / '.git/publication-config.json').write_text(json.dumps({
            'public_owner_approved': True, 'public_remote': destination}))
        proc, report = self.check('--for-push', destination)
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertEqual(report['status'], 'passed')

    def test_network_address_is_rejected_without_echoing_it(self):
        address = '.'.join(['192', '168', '51', '17'])
        (self.root / 'result.txt').write_text(address)
        self.run_git('add', 'result.txt')
        proc, report = self.check()
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn('network_address', [item['rule'] for item in report['issues']])
        self.assertNotIn(address, proc.stdout)

    def test_sensitive_file_is_rejected_even_when_force_added(self):
        name = 'sample' + '.p' + 'em'
        (self.root / name).write_text('Do not publish credential containers.\n')
        self.run_git('add', name)
        proc, report = self.check()
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn('excluded_file', [item['rule'] for item in report['issues']])

    def test_linked_worktree_uses_its_resolved_git_metadata(self):
        self.run_git('commit', '-m', 'Initial sample')
        linked = self.root / 'linked'
        self.run_git('worktree', 'add', '-b', 'curation', str(linked))
        metadata = Path(subprocess.check_output(
            ['git', 'rev-parse', '--absolute-git-dir'], cwd=linked, text=True).strip())
        (metadata / 'publication-denylist.json').write_text(json.dumps({
            'terms': ['linked-private-marker']}))
        (linked / 'result.txt').write_text('linked-private-marker')
        subprocess.run(['git', 'add', 'result.txt'], cwd=linked, check=True)
        proc = subprocess.run([sys.executable, 'scripts/check_publication.py',
            '--report', str(metadata / 'publication-check.json')],
            cwd=linked, capture_output=True, text=True)
        report = json.loads((metadata / 'publication-check.json').read_text())
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn('private_identity_denylist', [item['rule'] for item in report['issues']])
        self.assertNotIn('linked-private-marker', proc.stdout)


if __name__ == '__main__':
    unittest.main(verbosity=2)
