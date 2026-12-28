from pathlib import Path
from decimal import Decimal
import ast
import hashlib
import json
import os
import shutil

root = Path('/workspace/scratch/root468-cap-ancestor-transition-native160')
cap = Path('/workspace/scratch/cap-normal-sixteen-sixrows-ancestor-transition-first-native-0001')
source_packet = Path('/workspace/scratch/cap-normal-sixteen-sixrows-ancestor-transition-0001/packet')
baseline_dir = Path('/workspace/scratch/audit-return40-six-port-first-native-0001')
runtime = Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
module = 'NormalSixteenSixRowsAncestorTransition'

def pin(path):
    path = Path(path)
    size = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            sha.update(block)
            git.update(block)
    return dict(bytes=size, sha256=sha.hexdigest(), git_blob_sha1=git.hexdigest(), mode='100644')

def save(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')

assert not root.exists(), 'Separate native preparation already exists; inspect instead of overwriting'
overlay = json.loads((cap / 'PLANNED_OBJECT_OVERLAY.json').read_text())
physical = json.loads((cap / 'PHYSICAL_OVERLAY_READBACK.json').read_text())
assert physical['status'] == 'PASS_STREAMED_EXACT65_OVERLAY_NO_NATIVE'
assert pin(cap / 'PHYSICAL_OVERLAY_READBACK.json')['sha256'] == '1324fb539fec78248bf11395edea565ba9b6a06986d9c894385ff5e354deec84'
root.mkdir()
(root / 'objects').mkdir()
(root / 'source').mkdir()
(root / 'reference').mkdir()
records = []
for item in overlay['module_path_and_whole_byte_bindings']:
    old = Path(item['overlay_path'])
    target = root / 'objects' / item['relative_path']
    target.parent.mkdir(parents=True, exist_ok=True)
    assert pin(old) == item['expected_binding']
    os.link(old, target)
    records.append(dict(module=item['module'], path=str(target), binding=item['expected_binding'],
                        permissions=target.stat().st_mode & 0o777, provenance=item['provenance']))
assert len(records) == 65
sources = {}
for key, name in [('source', module + '.lean'), ('audit', module + 'Audit.lean')]:
    source = source_packet / name
    target = root / 'source' / name
    shutil.copyfile(source, target)
    target.chmod(0o444)
    sources[key] = dict(path=str(target), relative_path=name, binding=pin(target), permissions=0o444)
assert sources['source']['binding']['sha256'] == '1a17f37894bf566721d3f91f121ea9095abdb27ec178fd526f9e3409c568a518'
assert sources['audit']['binding']['sha256'] == '880ee853dcc430dfb90b8df295a3695bbba36ea7eae1309b347b663df2abd367'
standard = json.loads((baseline_dir / 'INPUT_BINDINGS.json').read_text())['runtime_and_standard']
assert len(standard) == 1476 and sum(x['kind'] == 'standard' for x in standard) == 1471
imports = ['NormalSixteenSixRowsLowCarryPersistence', 'ActualAncestorPhaseClosure']
assert [line[7:].strip() for line in (root / 'source' / (module + '.lean')).read_text().splitlines() if line.startswith('import ')] == imports
inputs = dict(schema=1, module=module, source_commit='b93f2d7225631ca0563f8681a513237b06a039b0',
              source_readback='b51b0f81fb7f6ea1f3692ddcccc88acaa049d0de', objects=records,
              runtime_and_standard=standard, sources=sources, explicit_imports=imports,
              explicit_project_imports=imports, search_path=dict(
                  LEAN_PATH=str(root / 'objects') + ':' + str(runtime / 'lean4/lib/lean'),
                  LD_LIBRARY_PATH=str(runtime / 'lean4/lib/lean'),
                  PATH=str(runtime / 'lean4/bin') + ':/usr/bin:/bin'))
save(root / 'INPUT_BINDINGS.json', inputs)
history = dict(schema=1, scope='First native attempt of the distinct six-row ancestor-transition theorem',
               prior_consumed_seconds='0', cost_reset=False, prior_current_candidate_attempts=0,
               parent_checked='6775877d2c70000c26c54a8700f5c21341a09e74',
               parent_charge_seconds_separate='16.321123633',
               phase_checked='3050836f8f7bfec237a2327badfe0d069a08c2d4',
               phase_charge_seconds_separate=overlay.get('checked_phase_seconds_separate'),
               original153_spent_seconds_separate='792.242640543997596',
               original153_remaining_seconds_separate='407.757359456002404',
               column50_spent_seconds_separate='558.6059059059926',
               accepted_parent_stages_rerun=0,
               original_child_control_draft_preserved=True,
               old_failures_and_checked_components_retained=True)
save(root / 'PRIOR_ATTEMPT_HISTORY.json', history)

baseline = (baseline_dir / 'verify_three_stages_fence2.py').read_text()
assert hashlib.sha256(baseline.encode()).hexdigest() == '2c0da778dc33bce49428c8cf9835325b7eca343e55529816ffb9762b35390a1c'
current = baseline
changes = []
def replace(label, before, after, count=1):
    global current
    assert current.count(before) == count, (label, current.count(before))
    current = current.replace(before, after)
    changes.append(dict(label=label, before=before, after=after, count=count))

replace('exact65 inputs', "assert len(inputs['objects'])==0", "assert len(inputs['objects'])==65")
replace('exact65 postcheck', "'input_objects':0", "'input_objects':65")
replace('native scope', 'p196-f86-u26-one-sevenrows49-column50-continuation', 'p196-f86-normal-sixteen-sixrows-ancestor-transition-native-first')
replace('authority fence', "authority['fence']==2", "authority['fence']==1")
replace('task fence', "authority['task']['fence']==2", "authority['task']['fence']==1")
replace('source commit', '7709ce9af159009b52ab7f67f0d35e13f492ced0', 'b93f2d7225631ca0563f8681a513237b06a039b0')
replace('self binding', "('runner','verify_three_stages_fence2.py')", "('runner','verify_three_stages.py')")
replace('resource cpu', "'cpus':1,'cpu':3", "'cpus':1,'cpu':2")
replace('available cpu', 'assert 3 in os.sched_getaffinity(0)', 'assert 2 in os.sched_getaffinity(0)')
replace('child affinity', 'os.sched_setaffinity(0,{3})', 'os.sched_setaffinity(0,{2})')
replace('measured affinity', "'affinity':[3]", "'affinity':[2]")
replace('module name', 'Return40SixPortScalars', module, 3)
replace('explicit project imports', "assert inputs['explicit_imports']==['Lean.Elab.Tactic.Omega'] and inputs['explicit_project_imports']==[]",
        "assert inputs['explicit_imports']==['NormalSixteenSixRowsLowCarryPersistence','ActualAncestorPhaseClosure']\nassert inputs['explicit_project_imports']==inputs['explicit_imports']")
replace('report project imports', "'explicit_project_imports':[]", "'explicit_project_imports':inputs['explicit_project_imports']")
replace('distinct first-attempt ledger', "assert prior==Decimal('522.2489548869926')", "assert prior==Decimal('0')")
replace('two exact theorem queries', "names=['incoming_two_eleven','triple_000_small','low_ut_future_support_bound','tail_eight_seventeen_eighteen_lower','eighteen_tail_eight']",
        "names=['same_six_rows_exclude_next_lower','same_u26_nine_one_nine_six_rows_ancestor_transition']")
replace('component-local ledger label', 'all_column50_seconds', 'all_component_seconds', current.count('all_column50_seconds'))
replace('require reviewed authority', "assert authority['new_processes_allowed']==3 and authority['limits']==limits",
        "assert authority['new_processes_allowed']==3 and authority['limits']==limits\nassert authority['root_review_complete'] is True")
inverse = current
for change in reversed(changes):
    assert inverse.count(change['after']) == change['count'], change['label']
    inverse = inverse.replace(change['after'], change['before'])
assert inverse == baseline
ast.parse(current)
(root / 'verify_three_stages.py').write_text(current)
(root / 'reference/CHECKED_BASELINE_RUNNER.py.txt').write_text(baseline)
shutil.copyfile(cap / 'attempt_01/verify_three_stages.py', root / 'reference/UNEXECUTED_CHILD_RUNNER.py.txt')
shutil.copyfile(cap / 'attempt_01/NATIVE_SLOT_AUTHORITY.json', root / 'reference/UNEXECUTED_CHILD_AUTHORITY.json')
shutil.copyfile(cap / 'PLANNED_OBJECT_OVERLAY.json', root / 'reference/PLANNED_OBJECT_OVERLAY.json')
shutil.copyfile(cap / 'PHYSICAL_OVERLAY_READBACK.json', root / 'reference/PHYSICAL_OVERLAY_READBACK.json')
shutil.copyfile('/workspace/scratch/root468-cap-transition-source-review159.json', root / 'ROOT_SOURCE_REVIEW.json')
shutil.copyfile('/workspace/scratch/root468-cap-transition-source-readback159.json', root / 'ROOT_SOURCE_READBACK.json')
shutil.copyfile('/workspace/scratch/root468-cap-transition-source-review159-first-parser-failure.json', root / 'ROOT_REVIEW_PARSER_HISTORY.json')
save(root / 'RUNNER_ADAPTATION.json', dict(schema=1, baseline=pin(root / 'reference/CHECKED_BASELINE_RUNNER.py.txt'),
     current=pin(root / 'verify_three_stages.py'), operations=changes, exact_forward_and_reverse=True,
     native_executions=0, candidate_source_changes=0))
save(root / 'PREPARATION.json', dict(schema=1, status='PASS_PREPARED_EXACT65_CURRENT_RUNTIME_NO_NATIVE',
     inputs=pin(root / 'INPUT_BINDINGS.json'), runner=pin(root / 'verify_three_stages.py'),
     source=sources['source']['binding'], audit=sources['audit']['binding'],
     project_and_foundation_objects=65, standard_objects=1471, runtime_components=5,
     current_runtime_map_exact_checked_SixPort=True, source_audit_unchanged=True,
     native_executions=0, old_child_control_unchanged=True, exact_inverse_groups=len(changes),
     authority_present=False))
print(json.dumps(dict(status='PREPARED_NO_NATIVE', root=str(root), inputs=pin(root / 'INPUT_BINDINGS.json'),
                      runner=pin(root / 'verify_three_stages.py'), exact_inverse_groups=len(changes))))
