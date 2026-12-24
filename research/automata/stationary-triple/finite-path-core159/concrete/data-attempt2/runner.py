from pathlib import Path
import hashlib, importlib.util, json, os, re, shutil, sys, traceback
sys.dont_write_bytecode = True

BASE = Path('/workspace/scratch/76779bbf1a69/certificate')
OUT = BASE / 'data_gate_attempt2'
DEP = BASE / 'accepted_dependencies'
ORIGINAL = Path('/tmp/p196-r5-concrete/P196/UniformSixRelaxationProbe/StationaryTripleRankData.lean')
RUNTIME = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime')
UTILITY = Path('/workspace/scratch/e8e69f9d0f3e/recovery/native154_exact_intake_control/proof_basis/gate_utility.py')
MODULE = 'P196.UniformSixRelaxationProbe.StationaryTripleRankData'
ENDPOINTS = [
    'UniformSixRelaxationProbe.StationaryTripleRankData.coreId_lt',
    'UniformSixRelaxationProbe.StationaryTripleRankData.zero_cover',
]
SOURCE_BLOB = 'b337b2891276594dc343116fd51a7847010977f3'
SOURCE_SHA = 'f5b85c541b051e1a344f24e95d288d7edc76eba0507f53eba6905c0c5063c8da'
UTILITY_SHA = '3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\x00' + b).hexdigest()

assert not OUT.exists(), 'Preserve every earlier attempt'
OUT.mkdir(parents=True)
assert sha(UTILITY) == UTILITY_SHA
shutil.copyfile(UTILITY, OUT / 'gate_utility.py')
shutil.copyfile(__file__, OUT / 'runner.py')
spec = importlib.util.spec_from_file_location('accepted_proof_gate_utility', UTILITY)
util = importlib.util.module_from_spec(spec)
spec.loader.exec_module(util)
record = {
    'schema': 1, 'status': 'preflight', 'module': MODULE,
    'source_blob': SOURCE_BLOB, 'source_sha256': SOURCE_SHA,
    'accepted_dependencies_rebuilt': 0, 'accepted_dependencies_replayed': 0,
    'canonical_main_acceptance': False,
    'scope': 'Literal rank/core data plus core-ID bound and certified-rank zero coverage. No concrete edge certificate, global rank bound, Step coverage, cap witness, or P196 verdict.',
    'actions': [],
}
util.atomic(OUT / 'execution.json', record)
try:
    raw = ORIGINAL.read_bytes()
    assert raw.endswith(b'\n') and blob(raw[:-1]) == SOURCE_BLOB
    frozen = raw[:-1]
    assert hashlib.sha256(frozen).hexdigest() == SOURCE_SHA
    source_root, lib = OUT / 'sources', OUT / 'lib'
    source = source_root / 'P196/UniformSixRelaxationProbe/StationaryTripleRankData.lean'
    obj = lib / 'P196/UniformSixRelaxationProbe/StationaryTripleRankData.olean'
    source.parent.mkdir(parents=True)
    obj.parent.mkdir(parents=True)
    source.write_bytes(frozen)
    source.chmod(0o444)
    assert sha(source) == SOURCE_SHA
    receipt = json.loads((DEP / 'receipt.json').read_text())
    assert receipt['status'] == 'EXACT_FOUR_MODULE_ACCEPTED_CLOSURE_STAGED_NO_PROOF_EXECUTION'
    for module, binding in receipt['modules'].items():
        for kind, ending, dirname in [('source', '.lean', source_root), ('object', '.olean', lib)]:
            original = DEP / binding[kind]
            assert sha(original) == binding[kind + '_sha256']
            relative = Path(*module.split('.')).with_suffix(ending)
            destination = dirname / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.symlink_to(original)
            concrete = ORIGINAL.parents[2] / relative
            if concrete.exists() or concrete.is_symlink():
                assert concrete.resolve() == original.resolve()
            else:
                concrete.symlink_to(original)
    prior = {
        'status': 'FAILED_IMPORT_OWNER_REPORTED',
        'reported_by': '/root',
        'failure': 'First LEAN_PATH entry contained P196 and shadowed the second accepted-dependency P196 directory.',
        'prior_emitted_object_observed': False,
        'original_raw_log': 'Not supplied to this delegate; no raw log reconstructed.',
        'local_input_git_blob': blob(raw),
        'local_input_sha256': hashlib.sha256(raw).hexdigest(),
        'frozen_input_git_blob': SOURCE_BLOB,
        'frozen_input_sha256': SOURCE_SHA,
        'source_delta': 'The local file contained one extra final LF; the immutable assigned source is copied exactly, with no mathematical change.',
        'repair': 'Accepted source/object symlinks are in the first namespace root; source bodies and accepted objects are unchanged.',
    }
    util.atomic(OUT / 'prior_import_failure.json', prior)
    compiler = RUNTIME / 'toolchain/bin/lean'
    checker = RUNTIME / 'checker/.lake/build/bin/lean4checker'
    assert sha(compiler) == receipt['runtime']['compiler_sha256']
    assert sha(checker) == receipt['runtime']['checker_sha256']
    assert util.imports(frozen) == ['P196.PackedRankData', 'P196.CertifiedKeptRank']
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|run_cmd|run_elab|run_meta|addDecl)\b|#eval|debug\.', frozen.decode())
    env = dict(os.environ)
    for key in ['GH_TOKEN', 'GITHUB_TOKEN', 'ACTIONS_RUNTIME_TOKEN', 'ACTIONS_ID_TOKEN_REQUEST_TOKEN', 'PYTHONPATH', 'PYTHONHOME']:
        env.pop(key, None)
    env.update(LEAN_NUM_THREADS='1', LEAN_PATH=str(lib), LEAN_SYSROOT=str(RUNTIME / 'toolchain'),
               LD_LIBRARY_PATH=str(RUNTIME / 'toolchain/lib/lean') + ':' + str(RUNTIME / 'toolchain/lib'),
               PATH=str(RUNTIME / 'toolchain/bin') + ':' + env.get('PATH', ''))
    record.update(status='running', source=str(source), object=str(obj),
        dependencies_receipt_sha256=sha(DEP / 'receipt.json'), utility_sha256=UTILITY_SHA,
        compiler_sha256=sha(compiler), checker_sha256=sha(checker),
        limits=receipt['limits'], endpoints=ENDPOINTS, original_source_delta=prior['source_delta'])
    util.atomic(OUT / 'preflight.json', record)
    util.atomic(OUT / 'execution.json', record)

    def check_inputs():
        assert sha(source) == SOURCE_SHA
        assert sha(UTILITY) == UTILITY_SHA
        assert sha(compiler) == record['compiler_sha256'] and sha(checker) == record['checker_sha256']
        for binding in receipt['modules'].values():
            assert sha(DEP / binding['source']) == binding['source_sha256']
            assert sha(DEP / binding['object']) == binding['object_sha256']

    def run(name, args):
        check_inputs()
        action = util.run(name, args, OUT, env, source_root, wall=1210)
        record['actions'].append(action)
        util.atomic(OUT / 'execution.json', record)
        check_inputs()
        assert action['status'] == 'passed', (name, action['exit_code'])
        return action

    run('strict-build', [str(compiler), '-j1', '-DwarningAsError=true', '-o', str(obj), str(source)])
    assert obj.is_file() and obj.stat().st_size > 0
    object_sha = sha(obj)
    record['object_sha256'] = object_sha
    record['object_bytes'] = obj.stat().st_size
    record['build_axioms'] = util.audit_axioms((OUT / 'strict-build.log').read_text(), ENDPOINTS)
    util.atomic(OUT / 'execution.json', record)
    run('official-same-object-replay', [str(checker), MODULE])
    assert sha(obj) == object_sha
    audit = OUT / 'AuditTarget.lean'
    audit.write_text('import ' + MODULE + '\n' + '\n'.join('#print axioms ' + n for n in ENDPOINTS) + '\n')
    run('audit-imported-endpoints', [str(compiler), '-j1', '-DwarningAsError=true', str(audit)])
    record['axioms'] = util.audit_axioms((OUT / 'audit-imported-endpoints.log').read_text(), ENDPOINTS)
    assert sha(obj) == object_sha and sha(source) == SOURCE_SHA
    record.update(status='passed', strict_object_and_replayed_object_identical=True,
                  source_unchanged=True, object_unchanged=True, dependencies_unchanged=True)
    concrete_object = ORIGINAL.with_suffix('.olean')
    assert not concrete_object.exists() and not concrete_object.is_symlink()
    concrete_object.symlink_to(obj)
    record['concrete_reuse_object'] = str(concrete_object)
except BaseException as error:
    record.update(status='failed', error=repr(error), traceback=traceback.format_exc())
    util.atomic(OUT / 'execution.json', record)
    print(json.dumps({'status': 'failed', 'error': repr(error), 'receipt': str(OUT / 'execution.json')}), flush=True)
    raise
else:
    util.atomic(OUT / 'execution.json', record)
    print(json.dumps({'status': 'passed', 'module': MODULE, 'source_sha256': SOURCE_SHA,
                      'object_sha256': object_sha, 'object_bytes': record['object_bytes'],
                      'axioms': record['axioms'], 'receipt': str(OUT / 'execution.json')}), flush=True)
