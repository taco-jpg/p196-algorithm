#!/usr/bin/env python3
"""Offline contracts for the inactive workflow; never runs native tools."""
import ast
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile
import unittest
import yaml

ROOT = Path(__file__).resolve().parent
TEMPLATE = ROOT / 'subject-migration.yml.in'


class WorkflowContracts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = TEMPLATE.read_text()
        cls.workflow = yaml.load(cls.raw, Loader=yaml.BaseLoader)
        cls.jobs = cls.workflow['jobs']

    def step(self, job, name):
        return next(s for s in self.jobs[job]['steps'] if s.get('id') == name)

    def shell(self, step, cwd, env):
        return subprocess.run(['bash', '--noprofile', '--norc', '-e', '-o', 'pipefail', '-c', step['run']],
                              cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              timeout=15, check=False)

    def environment(self, temp, job='source'):
        return {
            'PATH': os.environ['PATH'], 'PYTHONDONTWRITEBYTECODE': '1',
            'P196_EVIDENCE': str(Path(temp) / 'evidence'), 'P196_CONTROL': str(ROOT),
            'GITHUB_WORKSPACE': str(temp), 'GITHUB_JOB': job, 'GITHUB_SHA': 'a' * 40,
            'GITHUB_RUN_ID': '123', 'GITHUB_RUN_ATTEMPT': '1',
            'P196_CANDIDATE_COMMIT': 'CANDIDATE_COMMIT_PENDING',
            'P196_CANDIDATE_TREE': 'CANDIDATE_TREE_PENDING',
            'P196_TRANSPORT_MANIFEST_SHA256': 'MANIFEST_SHA256_PENDING',
            'GITHUB_OUTPUT': str(Path(temp) / 'outputs'),
        }

    def test_pending_identities_and_inactive_extension(self):
        self.assertEqual(TEMPLATE.suffix, '.in')
        env = self.workflow['env']
        for name, value in [('P196_CANDIDATE_COMMIT', 'CANDIDATE_COMMIT_PENDING'),
                            ('P196_CANDIDATE_TREE', 'CANDIDATE_TREE_PENDING'),
                            ('P196_TRANSPORT_MANIFEST_SHA256', 'MANIFEST_SHA256_PENDING')]:
            self.assertEqual(env[name], value)
        self.assertEqual(self.workflow['on']['push']['branches'], ['maintenance/subject-migration-20261224'])
        self.assertNotIn('workflow_dispatch', self.workflow['on'])

    def test_only_source_can_write_and_no_main_publication_is_scheduled(self):
        self.assertEqual(self.workflow['permissions'], {'contents': 'read'})
        self.assertEqual(self.jobs['source']['permissions'], {'contents': 'write'})
        for name in ('organization', 'native'):
            self.assertNotIn('permissions', self.jobs[name])
        self.assertNotIn('git push', self.raw)
        self.assertNotIn('refs/heads/main', self.raw)

    def test_immutable_control_checkout_precedes_candidate(self):
        for name, job in self.jobs.items():
            steps = job['steps']
            self.assertEqual(steps[0]['id'], 'initialize')
            self.assertEqual(steps[1]['id'], 'control_checkout')
            control = steps[1]['with']
            self.assertEqual(control['ref'], '${{ github.sha }}')
            self.assertEqual(control['path'], '.migration-control')
            self.assertEqual(control['sparse-checkout'], 'docs/audit/migrations/source-transport')
            if name != 'source':
                self.assertEqual(steps[2]['with']['ref'], '${{ needs.source.outputs.candidate }}')
                self.assertEqual(steps[2]['with']['path'], 'repository')
                self.assertEqual(control['persist-credentials'], 'false')

    def test_native_requires_transport_and_organization_success(self):
        self.assertEqual(self.jobs['organization']['needs'], 'source')
        self.assertEqual(self.jobs['native']['needs'], ['source', 'organization'])
        self.assertNotIn('if', self.jobs['native'])

    def test_all_shells_parse_with_explicit_bash_pipefail(self):
        self.assertEqual(self.workflow['defaults']['run']['shell'], 'bash --noprofile --norc -e -o pipefail {0}')
        for name, job in self.jobs.items():
            for step in job['steps']:
                self.assertNotIn('continue-on-error', step)
                if 'run' in step:
                    with self.subTest(job=name, step=step['id']):
                        result = subprocess.run(['bash', '--noprofile', '--norc', '-n'],
                                                input=step['run'].encode(), capture_output=True)
                        self.assertEqual(result.returncode, 0, result.stderr.decode())
                        self.assertNotIn('shell', step)

    def test_step_bounds_leave_headroom_and_preserve_native_window(self):
        for name, job in self.jobs.items():
            total = sum(int(s['timeout-minutes']) for s in job['steps'])
            self.assertLess(total, int(job['timeout-minutes']), name)
        organization = self.jobs['organization']
        self.assertGreaterEqual(int(organization['timeout-minutes']) -
                                sum(int(s['timeout-minutes']) for s in organization['steps']), 5)
        self.assertEqual(self.jobs['native']['timeout-minutes'], '360')
        self.assertEqual(self.step('native', 'canonical_gate')['timeout-minutes'], '330')
        canonical = self.step('native', 'canonical_gate')['run'].rsplit(
            'python3 "$P196_CONTROL/run_phase.py"', 1)[1]
        self.assertIn('canonical-verification --', canonical)
        self.assertNotIn('--timeout', canonical)

    def test_source_import_binds_commit_tree_manifest_and_receipt(self):
        step = self.step('source', 'source_import')
        self.assertEqual(step['working-directory'], '.migration-control')
        for argument in ('"$P196_CONTROL/import_source_bundle.py"', '"$P196_CONTROL/manifest.json"',
                         '--sha256 "$P196_TRANSPORT_MANIFEST_SHA256"',
                         '--expected-commit "$P196_CANDIDATE_COMMIT"',
                         '--expected-tree "$P196_CANDIDATE_TREE"',
                         '--receipt "$P196_EVIDENCE/source-transport.json"'):
            self.assertIn(argument, step['run'])
        self.assertIn('--timeout 720 source-import --', step['run'])

    def test_publication_uses_checked_helper_and_verified_output(self):
        step = self.step('source', 'publish')
        for argument in ('"$P196_CONTROL/publish_candidate.py"', '--manifest "$P196_CONTROL/manifest.json"',
                         '--manifest-sha256 "$P196_TRANSPORT_MANIFEST_SHA256"',
                         '--transport-receipt "$P196_EVIDENCE/source-transport.json"',
                         '--expected-commit "$P196_CANDIDATE_COMMIT"', '--expected-tree "$P196_CANDIDATE_TREE"'):
            self.assertIn(argument, step['run'])
        self.assertEqual(self.jobs['source']['outputs']['candidate'], '${{ steps.publish.outputs.candidate }}')
        self.assertNotIn('GITHUB_OUTPUT', step['run'])

    def test_precheckout_receipts_run_without_repository_or_helpers(self):
        for job in self.jobs:
            with self.subTest(job=job), tempfile.TemporaryDirectory() as temp:
                env = self.environment(temp, job)
                env['P196_CONTROL'] = str(Path(temp) / 'absent-control-checkout')
                result = self.shell(self.step(job, 'initialize'), temp, env)
                self.assertEqual(result.returncode, 0, result.stdout.decode())
                receipt = json.loads((Path(env['P196_EVIDENCE']) / 'job-started.json').read_text())
                self.assertEqual(receipt['status'], 'started-before-checkout')
                self.assertEqual(receipt['control_commit'], env['GITHUB_SHA'])
                self.assertEqual(receipt['native_verification'], 'not-run')
                self.assertIs(receipt['main_updated'], False)

    def test_failed_checkout_outcomes_retained_without_action_outputs(self):
        for job in self.jobs:
            with self.subTest(job=job), tempfile.TemporaryDirectory() as temp:
                env = self.environment(temp, job)
                env['P196_STEP_RESULTS'] = json.dumps({
                    'initialize': {'outcome': 'success', 'conclusion': 'success'},
                    'control_checkout': {'outcome': 'failure', 'conclusion': 'failure',
                                         'outputs': {'secret': 'MUST_NOT_BE_STORED'}},
                    'canonical_gate': {'outcome': 'skipped', 'conclusion': 'skipped'},
                })
                result = self.shell(self.step(job, 'outcomes'), temp, env)
                self.assertEqual(result.returncode, 0, result.stdout.decode())
                path = Path(env['P196_EVIDENCE']) / 'job-outcomes.json'
                self.assertNotIn('MUST_NOT_BE_STORED', path.read_text())
                receipt = json.loads(path.read_text())
                self.assertEqual(receipt['steps']['control_checkout']['outcome'], 'failure')
                self.assertEqual(receipt['steps']['canonical_gate']['outcome'], 'skipped')
                self.assertNotEqual(receipt['native_verification'], 'passed')

    def test_pending_pins_reject_before_git_changes_and_keep_raw_failure_evidence(self):
        for name, phase, inner in (
                ('source_import', 'source-import', 'source-transport.json'),
                ('publish', 'review-ref-publication', 'review-ref-publication-receipt.json')):
            with self.subTest(step=name), tempfile.TemporaryDirectory() as temp:
                env = self.environment(temp)
                result = self.shell(self.step('source', name), temp, env)
                self.assertNotEqual(result.returncode, 0)
                evidence = Path(env['P196_EVIDENCE'])
                receipt = json.loads((evidence / (phase + '.json')).read_text())
                self.assertEqual(receipt['status'], 'failed')
                self.assertEqual(receipt['returncode'], result.returncode)
                self.assertTrue((evidence / (phase + '.log')).is_file())
                self.assertIs(json.loads((evidence / inner).read_text())['main_updated'], False)
                self.assertFalse(Path(env['GITHUB_OUTPUT']).exists())

    def test_all_organization_gates_use_candidate_root_and_canonical_history(self):
        commands = {
            'historical_inputs': 'python3 tools/checkpoint_history.py',
            'maintenance_tests': "python3 -B -m unittest discover -s tools",
            'repository_layout': 'python3 tools/check_repository_layout.py --check',
            'physical_migration': 'python3 tools/physical_migration.py --check',
            'research_catalog': 'python3 tools/research_catalog.py --check',
            'catalog_payloads': 'python3 tools/audit_catalog_payloads.py --root . --output',
            'references': 'python3 tools/check_references.py --check',
            'checkpoints': 'python3 tools/audit_checkpoints.py --check',
            'preservation': 'python3 tools/audit_preservation.py --check',
        }
        for name, command in commands.items():
            step = self.step('organization', name)
            self.assertEqual(step['working-directory'], 'repository')
            self.assertIn(command, step['run'])
            self.assertIn('"$P196_CONTROL/run_phase.py"', step['run'])
            self.assertIn('--timeout', step['run'])
        self.assertNotIn('fetch_history.py', self.raw)
        self.assertNotIn('rglob(', self.raw)

    def test_candidate_identity_checks_commit_tree_and_clean_worktree(self):
        for job in ('organization', 'native'):
            step = self.step(job, 'candidate_identity')
            self.assertEqual(step['working-directory'], 'repository')
            for text in ('git rev-parse HEAD', 'git rev-parse HEAD^{tree}',
                         'git status --porcelain=v1 --untracked-files=all'):
                self.assertIn(text, step['run'])

    def test_exact_runtime_helper_cli_and_official_identity_contract(self):
        step = self.step('native', 'runtime_prepare')
        self.assertEqual(step['working-directory'], 'repository')
        for text in ('--timeout 540 runtime-setup --', '"$P196_CONTROL/prepare_runtime.py"',
                     '--repo "$GITHUB_WORKSPACE/repository"',
                     '--evidence-dir "$P196_EVIDENCE/runtime"', '--github-env "$GITHUB_ENV"'):
            self.assertIn(text, step['run'])
        self.assertIn('unpinned elan manager', self.step('native', 'elan_install')['name'])
        self.assertEqual(self.jobs['native']['env']['ELAN_HOME'], '${{ runner.temp }}/p196-elan')
        values = {}
        for node in ast.parse((ROOT / 'prepare_runtime.py').read_text()).body:
            if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
                try:
                    values[node.targets[0].id] = ast.literal_eval(node.value)
                except (ValueError, TypeError):
                    pass
        self.assertEqual(values['TOOLCHAIN'], 'leanprover/lean4:v4.19.0')
        self.assertEqual(values['LEAN_COMMIT'], '6caaee842e9495688c1567e78c0e68dbb96942aa')
        self.assertEqual(values['CHECKER_COMMIT'], 'e11f65c651edd58d68ba260015d2bfde5102cd7f')
        self.assertEqual(values['WALL_SECONDS'], 1200)

    def test_cache_namespace_and_restore_prefix_are_exact_candidate_scoped(self):
        restore = self.step('native', 'cache_restore')['with']
        save = self.step('native', 'cache_save')['with']
        prefix = "lake-${{ hashFiles('repository/lean/lean-toolchain') }}-subject-migration-${{ needs.source.outputs.candidate }}-"
        self.assertEqual(restore['path'], 'repository/lean/.lake')
        self.assertEqual(save['path'], restore['path'])
        self.assertEqual(restore['key'], prefix + '${{ github.run_id }}-${{ github.run_attempt }}')
        self.assertEqual(save['key'], restore['key'])
        self.assertEqual(restore['restore-keys'].splitlines(), [prefix])
        self.assertIn('always()', self.step('native', 'cache_save')['if'])

    def test_native_gate_preserves_threads_resources_and_full_report(self):
        env = self.jobs['native']['env']
        for key in ('LEAN_NUM_THREADS', 'KERNEL_REPLAY_JOBS', 'KERNEL_REPLAY_BATCH_SIZE', 'KERNEL_REPLAY_CHUNK_SIZE'):
            self.assertEqual(env[key], '1')
        self.assertEqual(env['KERNEL_REPLAY_BUDGET_MIN'], '270')
        step = self.step('native', 'canonical_gate')
        self.assertEqual(step['working-directory'], 'repository')
        for text in ('ulimit -v 8388608', 'ulimit -s 65536', 'ulimit -t 1200', 'canonical-verification --',
                     'python3 tools/verify.py --report-json "$P196_EVIDENCE/native-verification.json"'):
            self.assertIn(text, step['run'])
        for bypass in ('--changed', '--rules-only', '||'):
            self.assertNotIn(bypass, step['run'])

    def test_recursive_artifacts_and_outcomes_always_run_after_failed_setup(self):
        for name, job in self.jobs.items():
            self.assertEqual(job['steps'][-1]['id'], 'evidence_upload')
            self.assertEqual(job['steps'][-2]['id'], 'outcomes')
            for identifier in ('outcomes', 'evidence_upload'):
                self.assertEqual(self.step(name, identifier)['if'], 'always()')
            artifact = self.step(name, 'evidence_upload')['with']
            self.assertEqual(artifact['path'], '${{ runner.temp }}/physical-migration-' + name + '/')
            self.assertEqual(artifact['if-no-files-found'], 'error')
            self.assertEqual(artifact['retention-days'], '30')

    def test_phase_receipts_cannot_overwrite_inner_reports(self):
        for name, job in self.jobs.items():
            phases = set()
            for step in job['steps']:
                script = step.get('run', '')
                if '"$P196_CONTROL/run_phase.py"' not in script:
                    continue
                for invocation in script.split('python3 "$P196_CONTROL/run_phase.py"')[1:]:
                    found = re.search(r'--timeout\s+\d+\s+([A-Za-z0-9-]+)\s+--', invocation)
                    if found is None:
                        found = re.search(r'(?m)^\s*(canonical-verification)\s+--', invocation)
                    self.assertIsNotNone(found, step['id'])
                    phase = found.group(1)
                    self.assertNotIn(phase, phases, name)
                    phases.add(phase)
                    outputs = re.findall(r'--(?:receipt|output|report-json)\s+"\$P196_EVIDENCE/([^"/]+)"', invocation)
                    for output in outputs:
                        self.assertNotIn(output, (phase + '.json', phase + '.log'), step['id'])

    def test_helper_source_hashes_match_frozen_candidate(self):
        pins = {
            'run_phase.py': 'f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429',
            'prepare_runtime.py': '015cdaa60a090a1412ce2e146d52ddf6aa4814588c43e3d3887c8dfe4b122222',
        }
        for path, expected in pins.items():
            self.assertEqual(hashlib.sha256((ROOT / path).read_bytes()).hexdigest(), expected)

    def test_actual_gate_shell_clears_selectors_before_synthetic_verifier(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'lean').mkdir()
            (root / 'tools').mkdir()
            (root / 'lean/lean-toolchain').write_text('leanprover/lean4:v4.19.0\n')
            (root / 'tools/verify.py').write_text(
                'import os\nfrom pathlib import Path\n'
                'assert not any(k in os.environ for k in ("LAKE_OVERRIDE_LEAN","LEAN_SYSROOT","LEAN"))\n'
                'Path("synthetic-verifier-reached").write_text("no native execution")\n')
            env = self.environment(temp, 'native')
            env.update(ELAN_TOOLCHAIN='leanprover/lean4:v4.19.0', LAKE_OVERRIDE_LEAN='/alternate',
                       LEAN_SYSROOT='/alternate', LEAN='/alternate')
            result = self.shell(self.step('native', 'canonical_gate'), temp, env)
            self.assertEqual(result.returncode, 0, result.stdout.decode())
            self.assertTrue((root / 'synthetic-verifier-reached').is_file())
            record = json.loads((root / 'evidence/compiler-selector-check.log').read_text())
            self.assertEqual(record['alternate_selectors_present'], [])
            self.assertEqual(record['elan_toolchain'], record['expected_toolchain'])

    def test_wrong_toolchain_is_rejected_before_synthetic_verifier(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'lean').mkdir()
            (root / 'tools').mkdir()
            (root / 'lean/lean-toolchain').write_text('leanprover/lean4:v4.19.0\n')
            (root / 'tools/verify.py').write_text('from pathlib import Path\nPath("unexpected-verifier").touch()\n')
            env = self.environment(temp, 'native')
            env['ELAN_TOOLCHAIN'] = 'leanprover/lean4:nightly'
            result = self.shell(self.step('native', 'canonical_gate'), temp, env)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse((root / 'unexpected-verifier').exists())
            record = json.loads((root / 'evidence/compiler-selector-check.json').read_text())
            self.assertEqual(record['status'], 'failed')


if __name__ == '__main__':
    unittest.main(verbosity=2)
