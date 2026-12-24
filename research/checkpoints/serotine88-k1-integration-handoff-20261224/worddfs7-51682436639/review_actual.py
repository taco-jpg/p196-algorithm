#!/usr/bin/env python3
"""Root review of original WordDFS7 evidence; no native or network calls."""
from pathlib import Path, PurePosixPath
import hashlib, json, re, zipfile

B = Path(__file__).resolve().parent
E = B / 'extracted'
MODULE = 'P196.K1WindowRetention.WordDFS'
SOURCE = '4b97b119374ede53748eb05b99678f60236ac9ac52b45d06da61f59f2541edc3'
OBJECT = '3d9ce0328c043c3687875a843eba912edb9fbe48e9edf52efc4d36daa157c95e'
AUDIT = '948faca6564b9dd5da3f8420c8b3e3f715fba28249cf1603ee1af11fdd758c3c'
COMMIT = '2b54db56f541c5512bc3742e16e9b875fc734567'
ARCHIVE = 'f27efc0ac97d29739d0f7fa1cf959eb414f56a297161d1be74cf7a9ae358b044'
checks = []
def sha(b): return hashlib.sha256(b).hexdigest()
def h(name): return sha((E / name).read_bytes())
def j(name): return json.loads((E / name).read_text())
def check(name, ok):
    checks.append({'check': name, 'passed': bool(ok)})
    if not ok: raise AssertionError(name)

check('original archive identity', (B / 'original_artifact.zip').stat().st_size == 25913116 and sha((B / 'original_artifact.zip').read_bytes()) == ARCHIVE)
inventory = []
with zipfile.ZipFile(B / 'original_artifact.zip') as z:
    names = z.namelist()
    check('106 unique safe members', len(names) == len(set(names)) == 106 and all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts and not n.endswith('/') for n in names))
    for name in names:
        data = z.read(name)
        check('exact extracted original: ' + name, (E / name).read_bytes() == data)
        inventory.append({'path': name, 'bytes': len(data), 'sha256': sha(data)})
m, r, a = j('manifest.json'), j('result.json'), j('module-acceptance.json')
before, after = j('before-bindings.json'), j('after-bindings.json')
check('actual candidate and result', r['carrier_commit'] == COMMIT and r['status'] == 'PASSED_WORDDFS7_THREE_STAGES_AND_SEVEN_FULL_CONTRACTS' and r['failure'] is None)
check('accepted one module', a['module'] == MODULE and a['status'] == 'FULLY_ACCEPTED_MODULE' and r['target_scope'] == [MODULE])
check('seven original endpoint identities', len(m['endpoints']) == len(set(m['endpoints'])) == 7 and m['endpoints'] == a['endpoints'] == m['targets'][0]['endpoints'])
check('three native processes with no old rerun', len(r['stages']) == r['native_processes_started'] == 3 and r['dependency_compilations'] == r['dependency_replays'] == 0 and before['native_processes_started'] == 0 and after['native_processes_started'] == 3)
check('original released manifest', h('manifest.json') == r['manifest_sha256'] == 'e9f8dde5cab9e40e7d969485e07298dad09282421c4e832a3d641e5a2e0e146d')
check('original released workflow', h('workflow.yml.txt') == '3ac751b976ffbd6ab127751c69a27d72487fcff1248889770b2b43f18a17d057')
check('original controller', h('gate.py') == 'd052f8cdb430f54cb24507a5356d672e17be568020afdfce5d5f76af0255632c')
check('published accepted evidence parent', m['parent_commit'] == '7041f9abdebdf9dcd8f3e99e25dce579867be8e8')
sources = {v['module']: v['source_sha256'] for v in m['accepted_word40_pairs']}
objects = {v['module']: v['object_sha256'] for v in m['accepted_word40_pairs']}
sources['P196.K1WindowRetention.DFS'] = m['dfs16']['source_sha256']
objects['P196.K1WindowRetention.DFS'] = m['dfs16']['object_sha256']
check('fourteen original pairs exactly selected', len(sources) == len(objects) == 14 and set(sources) == set(m['project_dependencies']) and before['objects'] == objects)
check('original repaired DFS selected', sources['P196.K1WindowRetention.DFS'] == '257dc991750bd04db067085e4c3039b94b02c8a8a3339d34e2255a884f1b9b21' and objects['P196.K1WindowRetention.DFS'] == '14d9d0e4257f7aefe02de79bc4324ef0da7b5fc879f4eb9b845d163a6f45915d')
check('all fifteen source bindings unchanged', before['sources'] == after['sources'] == r['sources'] == {**sources, MODULE: SOURCE})
check('only one new object', after['objects'] == r['objects'] == a['dependency_object_bindings'] == {**objects, MODULE: OBJECT})
for module, expected in after['sources'].items():
    check('original source bytes: ' + module, h('sources/' + module.replace('.', '/') + '.lean.txt') == expected)
for module, expected in after['objects'].items():
    check('original object bytes: ' + module, h('objects/' + module.replace('.', '/') + '.olean') == expected)
check('new object exact size', (E / 'objects/P196/K1WindowRetention/WordDFS.olean').stat().st_size == 227296)
check('unchanged target source', h('WordDFS.lean.txt') == a['source_sha256'] == m['targets'][0]['sha256'] == SOURCE and (E / 'WordDFS.lean.txt').stat().st_size == 6998)
check('unchanged complete audit', h('ImportedAudit.lean.txt') == before['audit_sha256'] == after['audit_sha256'] == a['audit_source_sha256'] == m['imported_audit']['sha256'] == AUDIT)
for name, expected in m['controls'].items():
    check('original control: ' + name, h(name) == expected)
flags = ['-j1', '-s65536', '-DautoImplicit=false', '-DElab.async=false', '-DwarningAsError=true']
stage_records = []
for idx, (name, key) in enumerate([('01-compile', 'compile'), ('02-replay', 'replay'), ('03-imported-audit', 'imported-audit')]):
    s = j(name + '.json')
    log = (E / ('logs/' + name + '.log')).read_text()
    check(name + ' exact receipt', h(name + '.json') == a['receipts'][key]['sha256'] and s == r['stages'][idx])
    check(name + ' actual zero exit', s['status'] == 'PASSED' and s['exit_code'] == 0 and not s['timed_out'] and s['error_class'] is None)
    check(name + ' original log', h('logs/' + name + '.log') == s['log_sha256'])
    check(name + ' unchanged input sources', s['source_hashes'] == before['sources'])
    check(name + ' same object boundary', s['prior_objects'] == (before['objects'] if idx == 0 else after['objects']))
    check(name + ' strict resource receipt', s['policy'] == m['policy'] and s['policy']['threads'] == 1 and s['policy']['memory_bytes'] == 2147483648 and s['policy']['stage_wall_seconds'] == 30 and s['cpu_affinity'] == [0] and 0 <= s['seconds'] < 30)
    check(name + ' no failed diagnostics', not re.search(r'\bsorryAx\b|\berror:|\bwarning:', log))
    if idx == 0:
        check(name + ' strict compile and exact output', s['command'][1:] == flags + ['-o', 'P196/K1WindowRetention/WordDFS.olean', 'P196/K1WindowRetention/WordDFS.lean'] and s['produced_object_sha256'] == OBJECT)
    elif idx == 1:
        check(name + ' official same-object replay', s['command'][0].endswith('/runtime/checker/.lake/build/bin/lean4checker') and s['command'][1:] == ['--verbose', MODULE] and MODULE in log)
    else:
        check(name + ' full strict imported audit', s['command'][1:] == flags + ['ImportedAudit.lean'])
    stage_records.append({'stage': name, 'command': s['command'], 'receipt_sha256': h(name + '.json'), 'log_sha256': s['log_sha256'], 'exit_code': s['exit_code'], 'seconds': s['seconds']})
audit = (E / 'ImportedAudit.lean.txt').read_text()
source = (E / 'WordDFS.lean.txt').read_text()
log = (E / 'logs/03-imported-audit.log').read_text()
check('seven complete expected examples and queries', len(re.findall(r'^example\b', audit, re.M)) == len(re.findall(r'^#print axioms\b', audit, re.M)) == len(re.findall(r'^#check\b', audit, re.M)) == 7)
check('source and audit have no proof escapes', not re.search(r'\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|constant)\b', source + '\n' + audit, re.M))
def parse_axioms(t): return {n: re.findall(r'[\w.]+', group) for n, group in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", t)}
observed = parse_axioms(log)
check('compiler and imported axiom reports agree', observed == parse_axioms((E / 'logs/01-compile.log').read_text()) == r['imported_axioms'] == a['observed_axioms'])
check('only standard axioms on seven endpoints', set(observed) == set(a['endpoints']) and all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'} for v in observed.values()))
for name in a['endpoints']:
    check('actual complete printed type: ' + name, bool(re.search(r'^@?' + re.escape(name.rsplit('.', 1)[1]) + r'\s*:', log, re.M)))
check('literal feasible64 guard retained', 'feasible64' in source)
check('modular counting and no-wrap hypothesis explicit', '% UInt64.size' in log and 'searchLeaves E H assigned digits < UInt64.size' in log)
check('final exclusion retains finite concrete continuation assumptions', all(v in log for v in ['1 ≤ H', 'FrameLegal (frame E 0)', 'PrefixFits E assigned digits (X 0)', 'ConcreteStep (frame E k) (X k) (X (k + 1))', '¬∃ X']))
runtime = j('runtime-bindings.json')
selected = {v['path']:v for v in runtime['selected']}
check('pinned compiler original binary', selected['runtime/toolchain/bin/lean']['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
check('pinned official checker original binary', selected['runtime/checker/.lake/build/bin/lean4checker']['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
check('original runtime manifest identity', h('runtime_manifest.json') == runtime['manifest_sha256'] == '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9')
check('official checker commit', runtime['checker_commit'] == 'e11f65c651edd58d68ba260015d2bfde5102cd7f')
check('historical Norm qualification retained', 'warningAsError' in str(m['historical_qualification']))
api = json.loads((B / 'github-artifacts.json').read_text())['artifacts'][0]
check('actual API original artifact and source', api['id'] == 17807542812 and api['size_in_bytes'] == 25913116 and api['digest'] == 'sha256:' + ARCHIVE and api['workflow_run']['head_sha'] == COMMIT and api['workflow_run']['id'] == 51682436639)
jobs = json.loads((B / 'github-jobs.json').read_text())['jobs']
check('actual successful job and all steps', len(jobs) == 1 and jobs[0]['id'] == 159760913650 and jobs[0]['conclusion'] == 'success' and all(s['conclusion'] == 'success' for s in jobs[0]['steps']))
check('scope boundaries remain explicit', r['canonical_integration'] is False and r['original_decimal196_status'] == 'UNDECIDED')
out = {'status':'PASS_ROOT_ACTUAL_WORDDFS7_REVIEW', 'reviewer':88, 'source_commit':COMMIT, 'run_id':51682436639, 'job_id':159760913650, 'artifact_id':17807542812, 'archive_bytes':25913116, 'archive_sha256':ARCHIVE, 'module':MODULE, 'source_sha256':SOURCE, 'object_sha256':OBJECT, 'object_bytes':227296, 'audit_sha256':AUDIT, 'endpoints':a['endpoints'], 'stages':stage_records, 'check_count':len(checks), 'checks':checks, 'original_members':inventory, 'reviewer_native_processes':0, 'reviewer_network_operations':0, 'old_dependency_compilations':0, 'old_dependency_replays':0, 'scope':'Functional UInt64 DFS using literal feasible64 guards equals the earlier Nat-guard DFS; count is natural count modulo UInt64.size. Zero-report exclusion still requires finite legal-frame/concrete-history/prefix hypotheses and an explicit no-wrap bound. No actual196, C++ execution identity, full coverage, or canonical integration is asserted.', 'original_decimal196_status':'UNDECIDED', 'canonical_integration':False}
p=B/'PARENT_REVIEW.json';p.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'checks':len(checks),'bytes':p.stat().st_size,'sha256':sha(p.read_bytes()),'native':0}))
