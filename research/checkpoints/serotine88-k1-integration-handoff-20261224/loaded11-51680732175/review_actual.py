#!/usr/bin/env python3
"""Root88 review of original Loaded11 evidence; no native or network execution."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import zipfile

BASE = Path(__file__).resolve().parent
E = BASE / 'extracted'
TARGET = 'P196.K1WindowRetention.LoadedTables'
SOURCE = '39803ef46b40b1b6bc87d6b54be4017af669a444377dd8815303fcbe18daf84d'
OBJECT = '1e068726f8aaf3008fd52760ba5933c0e914a2109ccfb6683afad5fe3f99849c'
COMMIT = '487a661c3d2cf2c0848ed63fdf033e71049622f2'
ZIP_HASH = 'c478a0fe898a9820a013e33ab2d653db84be3c4cf846bb9e212b4ef578089924'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
checks = []
def sha(b): return hashlib.sha256(b).hexdigest()
def check(name, condition):
    checks.append({'check': name, 'passed': bool(condition)})
    if not condition: raise AssertionError(name)
def read(name): return json.loads((E / name).read_text())
def filehash(name): return sha((E / name).read_bytes())

archive = BASE / 'original_artifact.zip'
check('original ZIP identity', archive.stat().st_size == 17281644 and sha(archive.read_bytes()) == ZIP_HASH)
members = []
with zipfile.ZipFile(archive) as z:
    names = z.namelist()
    check('70 unique regular artifact members', len(names) == len(set(names)) == 70 and all(not n.endswith('/') for n in names))
    check('safe relative artifact names', all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in names))
    for n in names:
        data = z.read(n)
        check('original extracted bytes: ' + n, (E / n).read_bytes() == data)
        members.append({'path': n, 'bytes': len(data), 'sha256': sha(data)})

result = read('result.json')
before, after = read('before-bindings.json'), read('after-bindings.json')
accepted = read('loaded11-acceptance.json')
manifest = read('packet-source/manifest.json')
axioms = read('axiom-audit.json')
dependency = read('dependency-bindings.json')
endpoints = manifest['endpoints']
check('eleven fixed endpoint names', len(endpoints) == len(set(endpoints)) == 11 and endpoints == result['endpoints'] == accepted['endpoints'] == axioms['expected'])
check('actual accepted result and source commit', result['status'] == 'PASSED_LOADED11_COMPILE_REPLAY_FULL_TYPES_AND_AXIOMS' and result['carrier_commit'] == COMMIT and result['failure'] is None)
check('three actual processes only', result['stages'] == result['native_processes_started'] == 3 and result['dependency_compilations'] == result['dependency_replays'] == 0)
check('six original imports only', len(before['objects']) == len(accepted['dependency_object_hashes']) == 6 and dependency['objects'] == before['objects'] == accepted['dependency_object_hashes'])
check('all seven sources unchanged', before['sources'] == after['sources'] == result['source_hashes'] and len(before['sources']) == 7 and before['sources'][TARGET] == SOURCE)
check('old source identities remain accepted', {k:v for k,v in before['sources'].items() if k != TARGET} == accepted['dependency_source_hashes'] == dependency['sources'])
check('only one new object', after['objects'] == {**before['objects'], TARGET: OBJECT} == result['object_hashes'])
for module, expected in after['sources'].items():
    check('actual source bytes: ' + module, filehash('sources/' + module.replace('.', '/') + '.lean.txt') == expected)
for module, expected in after['objects'].items():
    check('actual object bytes: ' + module, filehash('objects/' + module.replace('.', '/') + '.olean') == expected)
check('new object size', (E / 'objects/P196/K1WindowRetention/LoadedTables.olean').stat().st_size == 488816)
check('all target bindings', accepted['source_sha256'] == SOURCE and accepted['object_sha256'] == result['target_object_sha256'] == OBJECT and manifest['target']['sha256'] == SOURCE)
check('source exact frozen repair', filehash('packet-source/LoadedTables.lean.txt') == SOURCE and (E / 'packet-source/LoadedTables.lean.txt').stat().st_size == 10528)
check('unchanged executed full audit', filehash('ImportedAudit.lean.txt') == filehash('packet-source/ImportedAudit.lean.txt') == before['audit_sha256'] == after['audit_sha256'] == accepted['executed_audit_sha256'] == '42a58e204bcb91c342baaf4e74a6408f6e495717499c3b4cb7e3f6332edd8cdf')
check('unchanged original full audit', filehash('packet-source/LoadedTablesImportedAudit.lean.txt') == 'de29f53902023f5e75657fcaf561d52233575be6147848f59ddc1078ceebf72b')
check('selected retry manifest', filehash('packet-source/manifest.json') == result['manifest_sha256'] == '341bbfa9b63c558010f5179897be44cf0abc983d8a9694fbe52a13be00f32a49')
check('selected retry controller', filehash('packet-source/gate.py') == '06a7d376d9e87e3ac9a73f6e9c408354567099a0cccb9df6277e14e16961056d')
check('selected retry workflow', filehash('workflow.yml.txt') == '51fbacd020e544d3964eadfe122277b466aeca2b5971fe195a503b346420ed16')
flags = ['-j1', '-s65536', '-DautoImplicit=false', '-DElab.async=false', '-DwarningAsError=true']
stages = []
for idx, stage in enumerate(['01-compile', '02-replay', '03-imported-audit']):
    receipt = read(stage + '.json')
    log = (E / ('logs/' + stage + '.log')).read_text()
    check(stage + ' accepted receipt identity', filehash(stage + '.json') == accepted['receipts'][stage])
    check(stage + ' actual zero exit', receipt['status'] == 'PASSED' and receipt['exit_code'] == 0 and not receipt['timed_out'] and receipt['error_class'] is None)
    check(stage + ' actual log identity', filehash('logs/' + stage + '.log') == receipt['log_sha256'])
    check(stage + ' resource policy', receipt['policy'] == manifest['policy'] and receipt['policy']['memory_bytes'] == 2147483648 and receipt['policy']['stage_wall_seconds'] == 30 and receipt['policy']['threads'] == 1 and receipt['cpu_affinity'] == [0] and 0 <= receipt['seconds'] < 30)
    check(stage + ' all source bindings', receipt['source_hashes'] == before['sources'])
    check(stage + ' correct prior objects', receipt['prior_objects'] == (before['objects'] if idx == 0 else after['objects']))
    check(stage + ' exact original result copy', receipt == result['stage_receipts'][idx])
    check(stage + ' no failed-elaboration diagnostics', not re.search(r'\bsorryAx\b|\berror:|\bwarning:', log))
    if idx == 0:
        check(stage + ' exact compile flags and output', receipt['command'][1:] == flags + ['-o', 'P196/K1WindowRetention/LoadedTables.olean', 'P196/K1WindowRetention/LoadedTables.lean'] and receipt['produced_object_sha256'] == OBJECT)
    elif idx == 1:
        check(stage + ' official selected-module replay', receipt['command'][0].endswith('/runtime/checker/.lake/build/bin/lean4checker') and receipt['command'][1:] == ['--verbose', TARGET] and TARGET in log)
    else:
        check(stage + ' exact strict imported audit command', receipt['command'][1:] == flags + ['ImportedAudit.lean'])
    stages.append({'name': stage, 'receipt_sha256': filehash(stage + '.json'), 'log_sha256': receipt['log_sha256'], 'exit_code': receipt['exit_code'], 'seconds': receipt['seconds'], 'command': receipt['command']})

audit = (E / 'ImportedAudit.lean.txt').read_text()
source = (E / 'packet-source/LoadedTables.lean.txt').read_text()
auditlog = (E / 'logs/03-imported-audit.log').read_text()
compilelog = (E / 'logs/01-compile.log').read_text()
check('eleven explicit full expected-type examples', len(re.findall(r'^example\b', audit, re.M)) == 11)
check('eleven full-type and axiom queries', len(re.findall(r'^#check\b', audit, re.M)) == len(re.findall(r'^#print axioms\b', audit, re.M)) == 11)
check('source and audit contain no proof escape', not re.search(r'\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|constant)\b', source + '\n' + audit, re.M))
def observed(text):
    return {name: re.findall(r'[\w.]+', group) for name, group in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)}
check('actual compiler and imported axiom sets agree', observed(compilelog) == observed(auditlog) == axioms['observed'] == accepted['observed_axioms'])
check('only standard axioms on all eleven endpoints', set(axioms['observed']) == set(endpoints) and all(set(a) <= ALLOWED for a in axioms['observed'].values()) and axioms['status'] == 'PASSED')
for name in endpoints:
    short = name.rsplit('.', 1)[1]
    check('actual printed full type: ' + short, bool(re.search(r'^@?' + re.escape(short) + r'\s*:', auditlog, re.M)))
check('audit retains concrete-continuation hypotheses', all(s in auditlog for s in ['1 ≤ H', 'PrefixFits', 'ConcreteStep', 'Represents', '∀ (k : Nat), k < H']))
runtime = read('runtime-bindings.json')
selected = {r['path']: r for r in runtime['selected']}
for name in ['lean', 'checker']:
    r = manifest['runtime']
    check('pinned runtime binary: ' + name, selected[r[name + '_path']]['sha256'] == r[name + '_sha256'])
check('exact original runtime manifest', filehash('runtime_manifest.json') == runtime['manifest_sha256'] == manifest['runtime']['manifest_sha256'] == '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9')
check('official checker commit', runtime['checker_commit'] == manifest['runtime']['checker_commit'] == 'e11f65c651edd58d68ba260015d2bfde5102cd7f')
check('historical Norm qualification retained', 'omitted warningAsError' in result['historical_qualification'])
check('no canonical or original196 resolution asserted', result['canonical_integration'] is False and result['original_decimal_196_status'] == 'UNDECIDED')
api = json.loads((BASE / 'github-artifacts.json').read_text())['artifacts'][0]
check('actual API artifact identity and source', api['id'] == 17806153052 and api['size_in_bytes'] == 17281644 and api['digest'] == 'sha256:' + ZIP_HASH and api['workflow_run']['id'] == 51680732175 and api['workflow_run']['head_sha'] == COMMIT)
jobs = json.loads((BASE / 'github-jobs.json').read_text())['jobs']
check('actual successful job and all steps', len(jobs) == 1 and jobs[0]['id'] == 159755254187 and jobs[0]['conclusion'] == 'success' and all(s['conclusion'] == 'success' for s in jobs[0]['steps']))
independent = BASE / 'INDEPENDENT_ACTUAL_REVIEW.json'
check('independent original-artifact review identity', sha(independent.read_bytes()) == '6c52225b6bff383b6c850c0782ddda9ef4149f7cc67aae5302654b7804623e8a')
out = {'status': 'PASS_ROOT_ACTUAL_ARTIFACT_REVIEW', 'reviewer': 'manager88', 'source_commit': COMMIT, 'run_id': 51680732175, 'job_id': 159755254187, 'artifact_id': 17806153052, 'archive_bytes': 17281644, 'archive_sha256': ZIP_HASH, 'module': TARGET, 'source_sha256': SOURCE, 'object_sha256': OBJECT, 'object_bytes': 488816, 'endpoints': endpoints, 'stages': stages, 'check_count': len(checks), 'checks': checks, 'original_members': members, 'reviewer_native_processes': 0, 'reviewer_network_operations': 0, 'dependency_compilations': 0, 'dependency_replays': 0, 'independent_review_sha256': sha(independent.read_bytes()), 'canonical_integration': False, 'original_decimal_196_status': 'UNDECIDED', 'scope': 'Eleven LoadedTables constructor/index/geometry/conditional-concrete-continuation contracts only. No physical actual196 table instantiation, all-time coverage, no-wrap proof, or C++ execution identity is asserted.'}
(BASE / 'PARENT_REVIEW.json').write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps({'status': out['status'], 'checks': len(checks), 'review_bytes': (BASE / 'PARENT_REVIEW.json').stat().st_size, 'review_sha256': sha((BASE / 'PARENT_REVIEW.json').read_bytes()), 'native_processes': 0}))
