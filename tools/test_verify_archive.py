"""Archive preparation integrity tests; these do not compile or prove research."""
import copy
import contextlib
import io
import json
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipfile
import warnings

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_archive


class ArchivePreparationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        base = Path(self.temp.name)
        self.root = base / 'repository'
        self.work = base / 'stage'
        (self.root / 'lean/P196').mkdir(parents=True)
        (self.root / 'tools').mkdir()
        (self.root / 'lean/P196/Dependency.lean').write_text('theorem dependency : True := True.intro\n')
        (self.root / 'lean/registry.json').write_text(json.dumps({
            'schema': 1, 'toolchain': 'leanprover/lean4:v4.19.0',
            'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'], 'projects': {}}))
        for name in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain'):
            (self.root / 'lean' / name).write_text('fixture\n')
        (self.root / 'lean/lean-toolchain').write_text('leanprover/lean4:v4.19.0\n')
        (self.root / 'tools/verify.py').write_text(
            'from lean_source import CANARY\nfrom registry_fragments import REGISTRY_CANARY\n'
            'assert CANARY and REGISTRY_CANARY\n')
        (self.root / 'tools/lean_source.py').write_text('CANARY = True\n')
        (self.root / 'tools/registry_fragments.py').write_text('REGISTRY_CANARY = True\n')
        self.archive = self.root / 'fixture.zip'
        with zipfile.ZipFile(self.archive, 'w') as bundle:
            bundle.writestr('math_v7/lean/P196/BatchPrefix4/K7C001Final.lean',
                'import P196.Dependency\nnamespace Agent124.Batch.K7C001\n'
                'theorem final : True := True.intro\n#print axioms final\nend Agent124.Batch.K7C001\n')
        self.patcher = patch.object(verify_archive, 'ROOT', self.root)
        self.patcher.start()
        self.addCleanup(self.patcher.stop)

    def prepare(self):
        return verify_archive.prepare(self.archive, self.work)

    def test_exact_source_closure_and_endpoint_registry(self):
        archive_bytes = self.archive.read_bytes()
        manifest = self.prepare()
        self.assertEqual(manifest['archive_lean_members'], 1)
        self.assertEqual(manifest['active_dependency_modules'], 1)
        registry = json.loads((self.work / 'lean/registry.json').read_text())
        self.assertEqual(registry['projects']['ArchiveMathV7K7C001']['endpoints'], ['Agent124.Batch.K7C001.final'])
        self.assertEqual(verify_archive.validate_preparation(self.archive, self.work), manifest)
        self.assertEqual(self.archive.read_bytes(), archive_bytes)
        self.assertFalse((self.root / 'lean/P196/Certificate').exists())
        self.assertFalse((self.work / 'lean/.lake').exists())
        # A staged verifier really can import its copied runtime dependency.
        result = subprocess.run([sys.executable, '-B', str(self.work / 'tools/verify.py')], capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr.decode())

    def test_all_final_theorems_are_registered_not_only_historical_prints(self):
        with zipfile.ZipFile(self.archive, 'w') as bundle:
            bundle.writestr('math_v7/lean/P196/BatchPrefix4/K7C001Final.lean',
                'import P196.Dependency\nnamespace Agent124.Batch.K7C001\n'
                'theorem ancestry : True := True.intro\n'
                'theorem final : True := True.intro\n#print axioms final\nend Agent124.Batch.K7C001\n')
        manifest = self.prepare()
        project = json.loads((self.work / 'lean/registry.json').read_text())['projects']['ArchiveMathV7K7C001']
        self.assertEqual(manifest['archive_final_theorems'], 2)
        self.assertEqual(project['endpoints'], ['Agent124.Batch.K7C001.ancestry', 'Agent124.Batch.K7C001.final'])
        self.assertEqual(project['historical_print_axioms'], ['Agent124.Batch.K7C001.final'])
        self.assertEqual(set(project['endpoint_modules'].values()), {'P196.BatchPrefix4.K7C001Final'})

    def test_changed_staged_source_rejected(self):
        self.prepare()
        (self.work / 'lean/P196/Dependency.lean').write_text('theorem changed : True := True.intro\n')
        with self.assertRaisesRegex(ValueError, 'staged source changed'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_extra_staged_module_rejected(self):
        self.prepare()
        (self.work / 'lean/P196/Extra.lean').write_text('theorem extra : True := True.intro\n')
        with self.assertRaisesRegex(ValueError, 'module set changed'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_changed_registry_configuration_or_verifier_rejected(self):
        self.prepare()
        for name in ('lean/registry.json', 'lean/lakefile.toml', 'tools/verify.py'):
            with self.subTest(path=name):
                target = self.work / name
                original = target.read_bytes()
                target.write_bytes(original + b'changed\n')
                with self.assertRaisesRegex(ValueError, 'configuration or verifier changed'):
                    verify_archive.validate_preparation(self.archive, self.work)
                target.write_bytes(original)

    def test_changed_active_dependency_rejected(self):
        self.prepare()
        (self.root / 'lean/P196/Dependency.lean').write_text('changed\n')
        with self.assertRaisesRegex(ValueError, 'active dependency.*changed'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_changed_archive_rejected(self):
        self.prepare()
        self.archive.write_bytes(self.archive.read_bytes() + b'changed')
        with self.assertRaisesRegex(ValueError, 'archive changed'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_missing_configuration_fingerprints_rejected(self):
        manifest = self.prepare()
        del manifest['staged_configuration_sha256']
        (self.work / 'archive-preparation.json').write_text(json.dumps(manifest))
        with self.assertRaisesRegex(ValueError, 'lacks configuration fingerprints'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_changed_preparation_contract_or_current_policy_rejected(self):
        manifest = self.prepare()
        manifest['archive_runner_sha256'] = '0' * 64
        (self.work / 'archive-preparation.json').write_text(json.dumps(manifest))
        with self.assertRaisesRegex(ValueError, 'verification inputs changed'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_changed_current_verifier_is_rejected(self):
        self.prepare()
        (self.root / 'tools/verify.py').write_text('# changed verifier\n')
        with self.assertRaisesRegex(ValueError, 'verification inputs changed'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_unsafe_archive_member_rejected(self):
        with zipfile.ZipFile(self.archive, 'w') as bundle:
            bundle.writestr('math_v7/lean/../outside.lean', '')
        with self.assertRaisesRegex(ValueError, 'unsafe Lean archive member'):
            verify_archive.read_bundle(self.archive)

    def test_symlink_member_rejected(self):
        entry = zipfile.ZipInfo('math_v7/lean/P196/BatchPrefix4/K7C001Final.lean')
        entry.create_system = 3
        entry.external_attr = (stat.S_IFLNK | 0o777) << 16
        with zipfile.ZipFile(self.archive, 'w') as bundle:
            bundle.writestr(entry, '../../outside')
        with self.assertRaisesRegex(ValueError, 'regular file'):
            verify_archive.read_bundle(self.archive)

    def test_duplicate_member_rejected(self):
        with warnings.catch_warnings():
            warnings.simplefilter('ignore', UserWarning)
            with zipfile.ZipFile(self.archive, 'a') as bundle:
                bundle.writestr('math_v7/lean/P196/BatchPrefix4/K7C001Final.lean', '')
        with self.assertRaisesRegex(ValueError, 'duplicate module name'):
            verify_archive.read_bundle(self.archive)

    def test_missing_dependency_rejected_before_staging(self):
        (self.root / 'lean/P196/Dependency.lean').unlink()
        with self.assertRaisesRegex(ValueError, 'active dependency is missing'):
            self.prepare()
        self.assertFalse(self.work.exists())


    def add_package(self, package='K7C002'):
        with zipfile.ZipFile(self.archive, 'a') as bundle:
            bundle.writestr(f'math_v7/lean/P196/BatchPrefix4/{package}Final.lean',
                f'import P196.Dependency\nnamespace Agent124.Batch.{package}\n'
                'theorem final : True := True.intro\n#print axioms final\n'
                f'end Agent124.Batch.{package}\n')

    def good_report(self, spec):
        m = spec['manifest']; modules = sorted(spec['bundle'][0]); projects = spec['registry']['projects']
        count = sum(len(p['endpoints']) for p in projects.values())
        return {'status': 'passed', 'mode': 'full', 'errors': [],
            'source_modules_sha256': m['source_modules_sha256'], 'registry_sha256': m['registry_sha256'],
            'toolchain': m['toolchain'], 'compiler_version': 'Lean (version 4.19.0, fixture)',
            'allowed_axioms': sorted(verify_archive.ALLOWED_AXIOMS),
            'requested_build_modules': modules, 'requested_audit_projects': sorted(projects),
            'registered_projects': len(projects), 'registered_endpoint_entries': count,
            'verification_script_sha256': m['verification_tools_sha256']['verify.py'],
            'verification_support_sha256': {name: digest for name, digest in m['verification_tools_sha256'].items()
                                            if name != 'verify.py'},
            'phases': {'rules': {'status': 'passed', 'errors': []},
                       'build': {'status': 'passed', 'returncode': 0, 'selected_module_count': len(modules)},
                       'kernel_replay': {'status': 'passed', 'module_count': len(modules), 'incomplete_count': 0,
                            'accepted_unchanged_count': 0, 'requested_replay_count': len(modules),
                            'accepted_module_keys': {n: 'a' * 64 for n in modules}, 'errors': []},
                       'axioms': {'status': 'passed', 'endpoint_entries_checked': count, 'errors': []}},
            'endpoint_audits': {n: {'requested': p['endpoints'], 'observed_axioms': {e: [] for e in p['endpoints']}}
                               for n, p in projects.items() if p['endpoints']}}

    def write_receipt(self, package, directory=None, mutate_report=None, mutate_receipt=None):
        spec = verify_archive.specification(self.archive, [package])
        report = self.good_report(spec)
        if mutate_report: mutate_report(report)
        directory = directory or Path(self.temp.name) / 'receipts' / package
        directory.mkdir(parents=True, exist_ok=True)
        verify_archive.write_json(directory / 'verification.json', report)
        (directory / 'verification.log').write_text('ALL CHECKS PASSED\n')
        receipt = {'schema': 2, 'mode': 'archive-package-verification', 'status': 'passed',
            'selected_packages': [package], 'input_fingerprint': spec['manifest']['input_fingerprint'],
            'archive_sha256': spec['manifest']['archive_sha256'], 'return_code': 0, 'validation_errors': [],
            'verification_report_sha256': verify_archive.sha((directory / 'verification.json').read_bytes()),
            'verification_log_sha256': verify_archive.sha((directory / 'verification.log').read_bytes()),
            'completion_marker_found': True}
        if mutate_receipt: mutate_receipt(receipt)
        verify_archive.write_json(directory / 'receipt.json', receipt)
        return directory

    def aggregate_receipts(self):
        target = Path(self.temp.name) / 'aggregate.json'
        with contextlib.redirect_stdout(io.StringIO()):
            code = verify_archive.aggregate(self.archive, Path(self.temp.name) / 'receipts', target)
        return code, json.loads(target.read_text())

    def test_selection_keeps_every_owned_file_and_exact_dependencies(self):
        self.add_package()
        with zipfile.ZipFile(self.archive, 'a') as bundle:
            bundle.writestr('math_v7/lean/P196/BatchPrefix4/K7C001Detached.lean', 'theorem detached : True := True.intro\n')
        manifest = verify_archive.prepare(self.archive, self.work, ['K7C001'])
        self.assertEqual(manifest['archive_lean_members'], 2)
        self.assertEqual(manifest['archive_total_lean_members'], 3)
        self.assertEqual(manifest['active_dependency_modules'], 1)
        self.assertEqual(manifest['selected_packages'], ['K7C001'])
        self.assertTrue((self.work / 'lean/P196/BatchPrefix4/K7C001Detached.lean').exists())
        self.assertFalse((self.work / 'lean/P196/BatchPrefix4/K7C002Final.lean').exists())

    def test_unknown_package_rejected(self):
        with self.assertRaisesRegex(ValueError, 'unknown or empty'):
            verify_archive.specification(self.archive, ['K8C999'])

    def test_cross_package_import_rejected(self):
        self.add_package()
        with zipfile.ZipFile(self.archive, 'a') as bundle:
            bundle.writestr('math_v7/lean/P196/BatchPrefix4/K7C001Cross.lean',
                'import P196.BatchPrefix4.K7C002Final\n')
        with self.assertRaisesRegex(ValueError, 'cross-package import'):
            verify_archive.read_bundle(self.archive)

    def test_unknown_external_import_rejected(self):
        with zipfile.ZipFile(self.archive, 'a') as bundle:
            bundle.writestr('math_v7/lean/P196/BatchPrefix4/K7C001External.lean', 'import Other.Library\n')
        with self.assertRaisesRegex(ValueError, 'outside selected project or pinned toolchain'):
            verify_archive.read_bundle(self.archive)

    def test_endpoint_outside_package_namespace_rejected(self):
        with zipfile.ZipFile(self.archive, 'w') as bundle:
            bundle.writestr('math_v7/lean/P196/BatchPrefix4/K7C001Final.lean',
                'namespace Agent124.Batch.K7C001\n#print axioms Other.final\nend Agent124.Batch.K7C001\n')
        with self.assertRaisesRegex(ValueError, 'endpoint is missing'):
            verify_archive.specification(self.archive)

    def test_resume_rejects_tampered_registry_even_with_updated_local_hash(self):
        manifest = self.prepare()
        path = self.work / 'lean/registry.json'
        registry = json.loads(path.read_text()); registry['projects']['ArchiveMathV7K7C001']['endpoints'] = []
        verify_archive.write_json(path, registry)
        manifest['staged_configuration_sha256']['lean/registry.json'] = verify_archive.sha(path.read_bytes())
        verify_archive.write_json(self.work / 'archive-preparation.json', manifest)
        with self.assertRaisesRegex(ValueError, 'exact selected package contracts'):
            verify_archive.validate_preparation(self.archive, self.work)

    def test_report_requires_full_mode_and_every_gate(self):
        spec = verify_archive.specification(self.archive)
        self.assertEqual(verify_archive.validate_report(self.good_report(spec), spec), [])
        for mode in ('rules-only', 'changed'):
            report = self.good_report(spec); report['mode'] = mode
            self.assertTrue(verify_archive.validate_report(report, spec))

    def test_empty_endpoint_dependency_project_needs_no_print_audit(self):
        spec = verify_archive.specification(self.archive)
        report = self.good_report(spec)
        self.assertIn('ArchiveDependencies', report['requested_audit_projects'])
        self.assertNotIn('ArchiveDependencies', report['endpoint_audits'])
        self.assertEqual(verify_archive.validate_report(report, spec), [])
        for phase in ('rules', 'build', 'kernel_replay', 'axioms'):
            report = self.good_report(spec); report['phases'][phase]['status'] = 'not-run'
            self.assertTrue(verify_archive.validate_report(report, spec))

    def test_report_rejects_missing_source_build_or_replay_coverage(self):
        spec = verify_archive.specification(self.archive)
        mutations = [lambda r: r['source_modules_sha256'].pop('P196.Dependency'),
                     lambda r: r['requested_build_modules'].pop(),
                     lambda r: r['phases']['kernel_replay']['accepted_module_keys'].pop('P196.Dependency'),
                     lambda r: r['phases']['kernel_replay'].update(incomplete_count=1)]
        for mutate in mutations:
            report = copy.deepcopy(self.good_report(spec)); mutate(report)
            self.assertTrue(verify_archive.validate_report(report, spec))

    def test_report_rejects_wrong_endpoints_and_mixed_allowed_forbidden_axioms(self):
        spec = verify_archive.specification(self.archive)
        key = 'ArchiveMathV7K7C001'; endpoint = 'Agent124.Batch.K7C001.final'
        report = self.good_report(spec); report['endpoint_audits'][key]['observed_axioms'] = {}
        self.assertTrue(verify_archive.validate_report(report, spec))
        report = self.good_report(spec); report['endpoint_audits'][key]['observed_axioms'][endpoint] = ['propext', 'badAxiom']
        self.assertTrue(verify_archive.validate_report(report, spec))

    def test_report_rejects_changed_compiler_verifier_and_registry(self):
        spec = verify_archive.specification(self.archive)
        for key in ('compiler_version', 'verification_script_sha256', 'registry_sha256'):
            report = self.good_report(spec); report[key] = 'changed'
            self.assertTrue(verify_archive.validate_report(report, spec))

    def test_aggregate_requires_every_package_and_exact_source_union(self):
        self.add_package(); self.write_receipt('K7C001')
        code, report = self.aggregate_receipts(); self.assertEqual(code, 1)
        self.assertEqual(report['verified_archive_modules'], 1)
        self.write_receipt('K7C002')
        code, report = self.aggregate_receipts(); self.assertEqual(code, 0)
        self.assertEqual(report['verified_archive_modules'], 2)
        self.assertEqual(len(report['verified_source_modules_sha256']), 2)

    def test_aggregate_rejects_duplicate_package_receipts(self):
        self.write_receipt('K7C001')
        self.write_receipt('K7C001', Path(self.temp.name) / 'receipts' / 'duplicate')
        self.assertEqual(self.aggregate_receipts()[0], 1)

    def test_aggregate_rejects_failed_process_with_old_successful_report(self):
        self.write_receipt('K7C001', mutate_receipt=lambda r: r.update(return_code=1))
        self.assertEqual(self.aggregate_receipts()[0], 1)

    def test_aggregate_rejects_wrong_fingerprint_or_report_digest(self):
        for key in ('input_fingerprint', 'verification_report_sha256'):
            self.write_receipt('K7C001', mutate_receipt=lambda r: r.update({key: 'changed'}))
            self.assertEqual(self.aggregate_receipts()[0], 1)

    def test_aggregate_rechecks_report_even_with_matching_digest(self):
        self.write_receipt('K7C001', mutate_report=lambda r: r.update(mode='rules-only'))
        self.assertEqual(self.aggregate_receipts()[0], 1)

    def test_aggregate_rejects_missing_changed_or_inexact_completion_log(self):
        for content in (None, 'ALL CHECKS PASSED extra\n', 'ALL CHECKS PASSED\nchanged\n'):
            with self.subTest(content=content):
                directory = self.write_receipt('K7C001')
                if content is None:
                    (directory / 'verification.log').unlink()
                else:
                    (directory / 'verification.log').write_text(content)
                self.assertEqual(self.aggregate_receipts()[0], 1)

    def test_package_receipt_requires_exact_completion_marker(self):
        manifest = self.prepare()
        spec = verify_archive.specification(self.archive)
        verify_archive.write_json(self.work / 'fixture-report.json', self.good_report(spec))
        for marker in ('', 'ALL CHECKS PASSED extra', 'ALL CHECKS PASSED'):
            with self.subTest(marker=marker):
                (self.work / 'tools/verify.py').write_text(
                    'import pathlib, shutil, sys\n'
                    'shutil.copyfile("fixture-report.json", sys.argv[2])\n'
                    f'print({marker!r})\n')
                with contextlib.redirect_stdout(io.StringIO()):
                    code = verify_archive.run_verification(self.archive, verify_archive.read_bundle(self.archive),
                        self.work, manifest, self.work / 'verification.json', self.work / 'receipt.json', 1, 1, 5)
                self.assertEqual(code, 0 if marker == 'ALL CHECKS PASSED' else 1)
                receipt = json.loads((self.work / 'receipt.json').read_text())
                self.assertEqual(receipt['completion_marker_found'], marker == 'ALL CHECKS PASSED')

    def test_new_invocation_discards_stale_success(self):
        manifest = self.prepare(); report_path = self.work / 'verification.json'
        verify_archive.write_json(report_path, self.good_report(verify_archive.specification(self.archive)))
        with contextlib.redirect_stdout(io.StringIO()):
            code = verify_archive.run_verification(self.archive, verify_archive.read_bundle(self.archive), self.work,
                manifest, report_path, self.work / 'receipt.json', 1, 1, 5)
        self.assertEqual(code, 1)
        self.assertFalse(report_path.exists())
        self.assertEqual(json.loads((self.work / 'receipt.json').read_text())['status'], 'failed')

    def test_wall_time_budget_records_failure(self):
        manifest = self.prepare()
        (self.work / 'tools/verify.py').write_text('import time\ntime.sleep(30)\n')
        with contextlib.redirect_stdout(io.StringIO()):
            code = verify_archive.run_verification(self.archive, verify_archive.read_bundle(self.archive), self.work,
                manifest, self.work / 'verification.json', self.work / 'receipt.json', 1, 1, .05)
        self.assertEqual(code, 1)
        receipt = json.loads((self.work / 'receipt.json').read_text())
        self.assertEqual(receipt['return_code'], 124)
        self.assertLess(receipt['resources']['elapsed_seconds'], 10)



if __name__ == '__main__':
    unittest.main()
