#!/usr/bin/env python3
"""Exact original-byte fixtures, isolated from the live cache; no Lean."""
import contextlib, copy, hashlib, importlib.util, json, os, runpy, tempfile, time, types, unittest
from pathlib import Path

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def write(root, name, raw):
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)

class SixObjectIntake(unittest.TestCase):
    original_raw_archive_authenticated = False
    @classmethod
    def setUpClass(cls):
        cls.source = Path(os.environ.get('PARTIAL8_SOURCE_ROOT', '.')).resolve()
        cls.directory = Path(__file__).resolve().parent
        cls.cfg_raw = Path(os.environ.get('PARTIAL8_INPUTS', str(cls.directory.parent / 'INPUTS.json'))).read_bytes()
        cls.cfg = json.loads(cls.cfg_raw); cls.pins = cls.cfg['partial_retry']
        cls.safe = runpy.run_path(str(cls.directory / 'generic_cache.py'))
        cls.h = runpy.run_path(str(cls.directory / 'partial_retry.py'))
        spec = importlib.util.spec_from_file_location('fixture_foundation31', cls.directory / 'foundation31.py')
        cls.foundation = importlib.util.module_from_spec(spec); spec.loader.exec_module(cls.foundation)
        cls.repair_raw = (cls.source / cls.cfg['repair_map']['path']).read_bytes()
        cls.safe['check_pin'](cls.repair_raw, cls.cfg['repair_map'], 'actual root map')
        cls.revisions = {r['module']: r for r in json.loads(cls.repair_raw)['replacements']}
        cls.temporary = tempfile.TemporaryDirectory(prefix='w20-partial8-fixture-')
        cls.base = Path(cls.temporary.name)
        cls.repo, cls.temp = cls.base / 'checkout', cls.base / 'runner'
        cls.repo.mkdir(); cls.temp.mkdir()
        archive = Path(os.environ.get('PARTIAL8_ORIGINAL_ZIP', str(Path(os.environ['RUNNER_TEMP']) / 'w20-priority8-partial-original/partial.zip')))
        cls.zip_raw = archive.read_bytes()
        cls.bundle = cls.h['authenticate'](cls.zip_raw, cls.pins, cls.cfg, cls.revisions, cls.foundation, cls.safe, cls.temp)
        cls.original_raw_archive_authenticated = True
        for module in cls.bundle['closure']:
            name = 'lean/' + module.replace('.', '/') + '.lean'
            raw = (cls.source / name).read_bytes()
            if module in cls.revisions:
                cls.safe['check_pin'](raw, cls.revisions[module]['successor'], name)
            elif raw != cls.bundle['files']['sources/' + name]:
                raise AssertionError('Unchanged fixture source differs: ' + name)
            write(cls.repo, name, raw)
        for name in ('tools/verify.py', 'tools/lean_source.py', 'lean/lean-toolchain'):
            write(cls.repo, name, (cls.source / name).read_bytes())
        write(cls.repo, cls.cfg['repair_map']['path'], cls.repair_raw)
        for module in cls.cfg['expected_existing143_sha256']:
            for name in cls.h['outputs'](module): write(cls.repo / 'lean', name, cls.bundle['members'][name])
        write(cls.repo / 'lean', cls.h['LEDGER'], cls.bundle['ledger_raw'])
        cls.fake_head = 'f' * 40
        intake = dict(status='accepted31-and-authenticated-full143-restored', source_commit=cls.fake_head,
                      inputs_sha256=sha(cls.cfg_raw), ledger_after_closure_sha256=sha(cls.bundle['ledger_raw']),
                      objects=cls.bundle['bound']['authenticated_foundation_objects'],
                      prior_object_resources=cls.bundle['bound']['prior_object_resources'])
        write(cls.temp, 'w20-foundation31-intake.json', cls.safe['json_bytes'](intake))
        cls.gate = {'git_file': lambda commit, path: (cls.repo / path).read_bytes(),
                    'sha': lambda path: sha(Path(path).read_bytes())}

    @classmethod
    def tearDownClass(cls): cls.temporary.cleanup()

    def setUp(self):
        self.old_cwd = Path.cwd()
        self.old_environment = {k: os.environ.get(k) for k in ('GITHUB_SHA', 'INPUTS_SHA256')}
        os.chdir(self.repo)
        os.environ['GITHUB_SHA'] = self.fake_head
        os.environ['INPUTS_SHA256'] = sha(self.cfg_raw)

    def tearDown(self):
        os.chdir(self.old_cwd)
        for key, value in self.old_environment.items():
            if value is None: os.environ.pop(key, None)
            else: os.environ[key] = value

    @contextlib.contextmanager
    def changed(self, path, raw):
        before = path.read_bytes() if path.exists() else None
        path.parent.mkdir(parents=True, exist_ok=True); path.write_bytes(raw)
        try: yield
        finally:
            if before is None: path.unlink()
            else: path.write_bytes(before)

    def bind(self):
        return self.h['bind_current'](self.cfg, Path(self.cfg['gate_root']), self.gate,
                                      self.safe, self.temp, self.bundle, self.revisions)

    def negative_auth(self, pins):
        # Positive setup authenticated every original byte; reuse that checked scan.
        cached = types.SimpleNamespace(zip_members=self.foundation.zip_members,
                                        store_exact=self.foundation.store_exact,
                                        scan_archive=lambda *args: self.bundle['members'])
        return self.h['authenticate'](self.zip_raw, pins, self.cfg, self.revisions,
                                      cached, self.safe, self.temp)

    def test_actual_archive_objects_and_absent_keys(self):
        self.assertEqual(len(self.bundle['members']), 1045)
        self.assertEqual(len(self.bundle['objects']), 6)
        ledger = self.safe['ledger_data'](self.bundle['ledger_raw'])
        self.assertEqual(len(ledger), 6591)
        self.assertTrue(self.bundle['selected'].isdisjoint(ledger))
        self.assertTrue(set(self.bind()['reused_import_closure']).isdisjoint(self.revisions))
        self.assertEqual({x['source_commit'] for x in self.bundle['costs'].values()}, {self.h['EARLIEST_ORIGINAL'], self.h['PRIOR_ORIGINAL'], self.h['ORIGINAL']})
        self.assertEqual(len(self.bundle['failed_source_history']), 1)
        self.assertEqual(len(self.bundle['previous_failed_source_history']), 3)

    def test_corrupt_zip_rejected(self):
        with self.assertRaises(Exception):
            self.h['authenticate'](self.zip_raw[:-1] + b'X', self.pins, self.cfg,
                                   self.revisions, self.foundation, self.safe, self.temp)

    def test_wrong_original_identity_rejected(self):
        pins = copy.deepcopy(self.pins); pins['run_id'] += 1
        with self.assertRaises(RuntimeError): self.negative_auth(pins)
        actual = {name: self.bundle[name] for name in ('old', 'receipt', 'resource')}
        self.h['bind_original_command'](**actual)
        for name in actual:
            for index in range(6):
                changed = copy.deepcopy(actual)
                changed[name]['canonical_command'][index] += '-wrong'
                with self.subTest(record=name, argument=index):
                    with self.assertRaises(RuntimeError):
                        self.h['bind_original_command'](**changed)
        changed = copy.deepcopy(actual)
        for name in ('receipt', 'resource'):
            changed[name]['canonical_command'][-1] = str(self.temp / 'w20-downstream-verification.json')
        with self.assertRaises(RuntimeError):
            self.h['bind_original_command'](**changed)

    def test_wrong_actual_object_or_cost_rejected(self):
        pins = copy.deepcopy(self.pins)
        pins['objects'][sorted(self.h['REUSED'])[0]]['actual_object_key'] = '0' * 64
        with self.assertRaises(RuntimeError): self.negative_auth(pins)
        for module in self.h['REUSED']:
            pins = copy.deepcopy(self.pins)
            pins['prior_object_resources'][module]['compile_replay_seconds'] += 1
            with self.subTest(module=module):
                with self.assertRaises(RuntimeError): self.negative_auth(pins)

    def test_extra_output_scope_rejected(self):
        pins = copy.deepcopy(self.pins); pins['output_files'][self.h['LEDGER']] = pins['ledger']
        with self.assertRaises(RuntimeError): self.negative_auth(pins)

    def test_changed_reused_source_rejected(self):
        module = sorted(self.h['REUSED'])[0]
        path = self.repo / ('lean/' + module.replace('.', '/') + '.lean')
        with self.changed(path, path.read_bytes() + b'\n-- fixture change\n'):
            with self.assertRaises(RuntimeError): self.bind()

    def test_changed_ledger_rejected(self):
        path = self.repo / 'lean' / self.h['LEDGER']
        with self.changed(path, path.read_bytes() + b'\n'):
            with self.assertRaises(RuntimeError): self.bind()

    def test_changed_foundation_output_rejected(self):
        module = sorted(self.cfg['expected_existing143_sha256'])[0]
        path = self.repo / 'lean' / sorted(self.h['outputs'](module))[0]
        with self.changed(path, path.read_bytes() + b'X'):
            with self.assertRaises(RuntimeError): self.bind()

    def test_preexisting_unbound_target_rejected(self):
        name = sorted(self.pins['output_files'])[0]
        with self.changed(self.repo / 'lean' / name, b'unbound'):
            with self.assertRaises(RuntimeError): self.bind()

    def test_actual_interrupted_timeout_history(self):
        current = self.bundle['failed_source_history']
        value = self.bundle['previous_failed_source_history']
        self.assertEqual(set(current), self.h['FAILED'])
        self.assertEqual(set(value), self.h['MIDDLE_REUSED'] | self.h['NEW_REUSED'])
        self.assertEqual(value[self.h['TIMED_OUT']]['actual_attempt_seconds'], 1200.299836799)
        self.assertEqual(self.bundle['earliest_receipt']['active_target']['status'], 'running')
        self.assertFalse(self.bundle['earliest_receipt']['active_target']['capture']['full_capture'])
        self.assertEqual(self.bundle['earliest_receipt']['status'], 'DRIVER_FAILED')
        self.assertEqual(self.bundle['receipt']['status'], 'PREBUILD_FAILED_CANONICAL_NOT_RUN')
        self.assertIsNone(self.bundle['receipt']['active_target'])
        self.assertFalse(self.bundle['receipt']['canonical_started'])
        self.assertFalse(any(x['applied_to_successful_objects'] for x in [*current.values(), *value.values()]))

    def test_changed_failed_source_cost_rejected(self):
        for key in ('failed_source_cost_history', 'previous_failed_source_cost_history'):
            for module in self.pins[key]:
                pins = copy.deepcopy(self.pins)
                pins[key][module]['actual_attempt_seconds'] += 1
                with self.subTest(history=key, module=module):
                    with self.assertRaises(RuntimeError): self.negative_auth(pins)

    def test_exact_selective_install_preserves_foundations_and_ledger(self):
        plan = self.bind()
        try:
            actions = self.h['install_outputs'](self.repo, self.pins, self.bundle, plan, self.safe)
            self.assertEqual(len(actions), 42)
            self.assertEqual(set(actions.values()), {'created'})
            for name in self.pins['output_files']:
                self.assertEqual((self.repo / 'lean' / name).read_bytes(), self.bundle['members'][name])
            for module in self.cfg['expected_existing143_sha256']:
                for name in self.h['outputs'](module):
                    self.assertEqual((self.repo / 'lean' / name).read_bytes(), self.bundle['members'][name])
            self.assertEqual((self.repo / 'lean' / self.h['LEDGER']).read_bytes(), plan['ledger_raw'])
        finally:
            for name in self.pins['output_files']:
                path = self.repo / 'lean' / name
                if path.exists(): path.unlink()

    def test_symlink_restore_target_rejected(self):
        plan = self.bind(); name = sorted(self.pins['output_files'])[0]
        path = self.repo / 'lean' / name
        path.parent.mkdir(parents=True, exist_ok=True)
        outside = self.temp / 'outside-sentinel'; outside.write_bytes(b'unchanged')
        path.symlink_to(outside)
        try:
            with self.assertRaises(Exception):
                self.h['install_outputs'](self.repo, self.pins, self.bundle, plan, self.safe)
            self.assertEqual(outside.read_bytes(), b'unchanged')
        finally: path.unlink()

    def test_changed_ledger_after_planning_rejected(self):
        plan = self.bind(); path = self.repo / 'lean' / self.h['LEDGER']
        with self.changed(path, path.read_bytes() + b'\n'):
            with self.assertRaises(RuntimeError):
                self.h['install_outputs'](self.repo, self.pins, self.bundle, plan, self.safe)

    def test_invalid_resource_values_rejected(self):
        for value in (True, -1, 1201, float('nan'), float('inf'), '1'):
            with self.subTest(value=value):
                with self.assertRaises(RuntimeError): self.h['cost'](value)

    def test_unreviewed_repair_bytes_rejected(self):
        row = self.revisions[sorted(self.revisions)[0]]; path = self.repo / row['path']
        with self.changed(path, path.read_bytes() + b'\n-- unreviewed\n'):
            with self.assertRaises(Exception): self.bind()


if __name__ == '__main__':
    started = time.monotonic()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(SixObjectIntake)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    receipt = dict(schema='p196-priority8-selective6-fixtures-v1',
        status='passed' if result.wasSuccessful() else 'failed', tests_run=result.testsRun,
        failures=len(result.failures), errors=len(result.errors), skipped=len(result.skipped),
        elapsed_seconds=time.monotonic()-started, tests_sha256=sha(Path(__file__).read_bytes()),
        helper_sha256=sha((Path(__file__).parent / 'partial_retry.py').read_bytes()),
        inputs_sha256=sha(SixObjectIntake.cfg_raw), source_commit=os.environ.get('GITHUB_SHA'),
        original_zip_sha256=SixObjectIntake.pins['zip']['sha256'],
        original_raw_archive_authenticated=getattr(SixObjectIntake, 'original_raw_archive_authenticated', False),
        compiler_or_checker_executed=False,
        live_cache_or_ledger_modified=False, synthetic_git_boundary=True)
    path = Path(os.environ['RUNNER_TEMP']) / 'w20-partial-retry-fixtures.json'
    path.write_text(json.dumps(receipt, indent=2, sort_keys=True)+'\n')
    raise SystemExit(0 if result.wasSuccessful() and result.testsRun == 16 else 1)
