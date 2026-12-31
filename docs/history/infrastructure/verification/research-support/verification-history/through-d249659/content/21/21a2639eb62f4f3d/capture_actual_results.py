#!/usr/bin/env python3
"""Capture original session18673 outcomes and raw objects without executing proofs."""
from pathlib import Path
import base64
import difflib
import hashlib
import json
import zlib

W = Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root125-next687-remaining-three-native-v3')
X = Path('/workspace/library-files/p196-root126-next687-remaining-three-evidence-5c8c105226cc')
D = Path('/workspace/library-files/p196-root126-exact-context-recovery-5c8c105226cc')

def pin(value):
    b = value.read_bytes() if isinstance(value, Path) else value
    return dict(bytes=len(b), sha256=hashlib.sha256(b).hexdigest(),
                git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())

def norm(p):
    return {k: p[k] for k in ('bytes', 'sha256', 'git_blob')}

def save(p, b):
    p.parent.mkdir(parents=True, exist_ok=True)
    assert not p.is_symlink()
    if p.exists():
        assert p.read_bytes() == b, str(p)
    else:
        p.write_bytes(b)
    return pin(b)

def jb(value):
    return (json.dumps(value, indent=2)+'\n').encode()

def copy_file(src, dst):
    assert src.is_file() and not src.is_symlink(), str(src)
    b = src.read_bytes()
    save(dst, b)
    assert src.read_bytes() == b
    return pin(b)

C = json.loads((W/'controls/config.json').read_bytes())
R = Path(C['ram_stage'])
E = W/'stage'
manifest = pin(W/'controls/manifest.json')
assert manifest['git_blob'] == '391ca76c96bc087e24ea4255797714056156f903'
assert manifest['sha256'] == '01da3b1b83fbf250cac2affc9b62b337a840469a46cf7d1b46bc028f76ddd07c'
assert len(C['targets']) == 3 and C['fixed_order'] == [t['module'] for t in C['targets']]
terminal = json.loads((D/'native_terminal.json').read_bytes())
dispatch = json.loads((D/'native_dispatch.json').read_bytes())
assert terminal['original_session'] == dispatch['actual_tool_result']['session_id'] == 18673
assert terminal['exit_code'] == 1 and terminal['reinvoked'] is False
assert dispatch['second_invocation'] is False
for name in ('native_invocation_intent.json', 'native_dispatch.json', 'native_terminal.json'):
    copy_file(D/name, X/'invocation'/name)
for name in ('config.json', 'manifest.json'):
    copy_file(W/'controls'/name, X/'controls'/name)
for name in ('capture_actual_results.py', 'index_actual_results.py'):
    copy_file(W/'input/accepted_generic/capture_tools'/name, X/'reference/original_capture_tools'/name)

original_capture = (X/'reference/original_capture_tools/capture_actual_results.py').read_text()
current_capture = Path(__file__).read_text()
save(X/'capture_tools/adaptation.diff', ''.join(difflib.unified_diff(
    original_capture.splitlines(keepends=True), current_capture.splitlines(keepends=True),
    fromfile='literal_original51536_capture.py', tofile='session18673_capture_and_index.py')).encode())

rows = []
accepted = []
action_names = ['strict-build', 'official-same-object-replay', 'imported-axiom-audit', 'full-type-audit']
for t in C['targets']:
    module = t['module']
    A = E/'attempts'/module.rsplit('.', 1)[1]/'attempt01'
    O = A/'outcome.json'
    T = X/t['short']
    assert O.is_file() and not O.is_symlink()
    original = O.read_bytes()
    out = json.loads(original)
    assert out['status'] in ('SCOPED_RESEARCH_ACCEPTANCE', 'FAILED_PRESERVED')
    assert out['module'] == module
    assert norm(out['source']) == t['source'] == pin(W/t['source_path'])
    assert norm(out['audit']) == t['audit'] == pin(W/t['audit_path'])
    assert norm(out['control_manifest']) == manifest
    assert set(out['endpoints']) == set(t['endpoints'])
    names = [a['name'] for a in out['actions']]
    assert names == action_names[:len(names)]
    for action in out['actions']:
        lp = Path(action['log'])
        assert lp.parent == A and not lp.is_symlink()
        assert pin(lp)['sha256'] == action['log_sha256']
        assert json.loads((A/(action['name']+'.json')).read_bytes()) == action
        assert action['cpu_affinity'] == [7]
        assert action['wall_limit_seconds'] == action['cpu_limit_seconds'] == 1200
        assert action['address_space_limit_bytes'] == 8589934592
        assert action['LEAN_NUM_THREADS'] == '1'
    is_accepted = out['status'] == 'SCOPED_RESEARCH_ACCEPTANCE'
    if is_accepted:
        assert out['all_actions'] == len(out['actions']) == 4
        assert all(a['status'] == 'passed' and a['exit_code'] == 0 and not a['wall_timeout'] for a in out['actions'])
        assert set(out['axioms']) == set(t['endpoints'])
        assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in out['axioms'].values())
        assert all(out['axioms'][ep] == [] for ep in t['definition_endpoints'])
        accepted.append(module)
    else:
        assert t['short'] == 'saturated' and len(out['actions']) == 1
        assert out['actions'][0]['status'] == 'failed' and out['actions'][0]['exit_code'] == 1
        assert not out['actions'][0]['wall_timeout']
    files = []
    for p in sorted(A.iterdir()):
        assert p.is_file() and not p.is_symlink(), str(p)
        rel = 'attempt/'+p.name+('.txt' if p.suffix == '.lean' else '')
        files.append(dict(relative_path=rel, original_path=str(p), **copy_file(p, T/rel)))
    for src, rel in ((W/t['source_path'], 'source/'+module.rsplit('.', 1)[1]+'.lean.txt'),
                     (W/t['audit_path'], 'audit/full1_pred1.audit.lean.txt')):
        files.append(dict(relative_path=rel, original_path=str(src), **copy_file(src, T/rel)))
    op = None
    descriptor = None
    obj = R/'lib'/(module.replace('.', '/')+'.olean')
    if is_accepted:
        raw = obj.read_bytes()
        op = pin(raw)
        assert op == norm(out['object'])
        save(T/'raw'/obj.name, raw)
        packed = base64.b64encode(zlib.compress(raw, 9))
        parts = []
        for i, off in enumerate(range(0, len(packed), 160000)):
            rel = f'object_parts/{i:03d}.b64.txt'
            part = packed[off:off+160000]+b'\n'
            parts.append(dict(relative_path=rel, **save(T/rel, part)))
        assert zlib.decompress(base64.b64decode(b''.join((T/p['relative_path']).read_bytes().strip() for p in parts))) == raw
        desc = dict(schema='p196.original-object-carrier.v1', module=module, status=out['status'], raw=op,
                    codec='concatenate-base64-text-parts_then_base64-decode_then_zlib-decompress', parts=parts,
                    raw_logical_git_not_claimed_physical=True, original_session=18673)
        descriptor = save(T/'object_descriptor.json', jb(desc))
        files += [dict(relative_path='object_descriptor.json', **descriptor)] + parts
    else:
        assert not obj.exists() and out.get('object') is None
    assert O.read_bytes() == original
    capture = dict(schema='p196.root126.terminal-capture.v1', module=module, status=out['status'],
                   original_session=18673, outcome=pin(original), object=op, files=files,
                   full_theorem_assertions=t['full_theorem_assertions'], definition_signatures=t['definition_signatures'],
                   definition_body_assertions=t['definition_body_assertions'], required_actions=4,
                   successful_actions=sum(a['status'] == 'passed' for a in out['actions']),
                   capture_native_actions=0, original8810='HOST_LOSS_UNKNOWN_UNCHANGED')
    cp = save(T/'capture.json', jb(capture))
    row = dict(module=module, short=t['short'], status=out['status'], source=t['source'], audit=t['audit'],
               outcome=pin(original), object=op, object_descriptor=descriptor, capture=cp, accepted=is_accepted,
               full_theorem_assertions=t['full_theorem_assertions'], definition_signatures=t['definition_signatures'],
               definition_body_assertions=t['definition_body_assertions'], seconds=[a['seconds'] for a in out['actions']],
               action_count=len(out['actions']), successful_actions=sum(a['status'] == 'passed' for a in out['actions']))
    if is_accepted:
        row['axioms'] = out['axioms']
    rows.append(row)

assert accepted == C['fixed_order'][:2]
registry_bytes = (E/'accepted.json').read_bytes()
registry = json.loads(registry_bytes)
assert set(registry) == set(accepted)
for row in rows[:2]:
    r = registry[row['module']]
    assert norm(r['source']) == row['source'] and norm(r['audit']) == row['audit'] and norm(r['object']) == row['object']
    assert r['outcome'] == str(E/'attempts'/row['module'].rsplit('.', 1)[1]/'attempt01/outcome.json')
save(X/'batch/accepted.json', registry_bytes)
assert not (E/'completion.json').exists()
refs = dict(controls_map='a38acdf589fadb8772144479f55b7878f2992fcf',
            frozen_manifest=manifest,
            independent_controller_peer='2931b159f47f3083d033da0314bd588ffde96d03',
            runtime_provider_recovery_map='f68ef00a5577d59787d13e76957cbe80d24bef6c',
            fresh_readiness_map='4bbe5a99a06dbef2dc89b61d39d7e585630fd78f',
            fresh_readiness_report='eb68c8d0b030fd3dd653cd041239d0338d6cd14d',
            fresh_readiness_checks_passed=11949,
            previous_generic_partial_result_map='e89452d5556a4c6a46ec3d1fc2a2358cf03a7310',
            alpha_repair_record='b291b24417a09c397a57387ff6d60c391ff5bfcc',
            alpha_repair_peer='de27213810023a7f88bc6be35af17ddf04c5e8ee')
save(X/'context_references.json', jb(refs))
index = dict(schema='p196.next687.original-native-result-index.v2', status='PARTIAL_NATIVE_RESULT_PRESERVED',
             original_session=18673, original_collected_exit_code=1, invocations=1, owner='/root/lean_environment',
             targets=rows, accepted_targets=accepted, full_theorem_assertions=2, definition_signatures=2,
             definition_body_assertions=2, successful_required_actions=8, executed_actions=9,
             accepted_registry=pin(registry_bytes), completion=None, config=pin(W/'controls/config.json'),
             manifest=manifest, controls_map=refs['controls_map'], restoration_and_readiness=refs,
             accepted_provider_compilations=0, accepted_provider_replays=0, capture_native_actions=0,
             terminal_exclusion_claimed=False, original8810='HOST_LOSS_UNKNOWN_UNCHANGED',
             failure=dict(module=C['fixed_order'][2], action='strict-build', original_log=pin(E/'attempts/BSixEightSevenFifteenHistory/attempt01/strict-build.log'),
                          later_three_actions='NOT_RUN', accepted_object=None),
             original_batch_status='EXIT1_PARTIAL_TWO_ACCEPTED_NO_COMPLETION')
ip = save(X/'acceptance_index.json', jb(index))
readme = '''# Original remaining-three v3 result\n\nOriginal session18673 exited1 after two targets passed all four unchanged gates. Selected and High are scoped research acceptances, full1 plus one predicate body each. Saturated failed its first strict-build action with four local-alias rewrite errors. Its remaining three actions were not run. No batch completion exists.\n\nThe two original raw objects are included in raw/ directories and have exact compact carriers. Every source, audit, action receipt, log, outcome, registry and terminal-dispatch record is preserved. Existing provider objects and runtime binaries are referenced by the already published recovery packet; none was rebuilt or replayed. Capture executes no Lean command. The original8810 host-loss state remains unchanged.\n\nAll original qualifications remain in the literal outcome and controls. The actual fresh replacement-host readiness is separately referenced; the original frozen historical readiness is not relabeled as a new run. The original v3 controller and sources are immutable. Any failed-source repair requires a distinct successor and the two successful targets must not be replayed.\n'''
save(X/'README.md', readme.encode())
files = []
excluded = {'publication_queue.json', 'remote_map.json', 'publication_receipt.json'}
for p in sorted(X.rglob('*')):
    if p.is_file() and 'raw' not in p.relative_to(X).parts and p.name not in excluded:
        b = p.read_bytes()
        b.decode('utf-8')
        files.append(dict(relative_path=str(p.relative_to(X)), source_path=str(p), **pin(b)))
save(X/'publication_queue.json', jb(dict(schema='p196.actual-evidence-publication-queue.v1', files=files,
     original_session=18673, collected_exit_code=1, capture_native_actions=0)))
print(json.dumps(dict(index=ip, accepted=2, successful_required_actions=8, failed_actions=1,
                      completion=None, paths=len(files), unique=len({p['git_blob'] for p in files}))))
