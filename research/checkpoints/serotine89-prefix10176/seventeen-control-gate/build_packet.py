#!/usr/bin/env python3
"""Build the held two-endpoint Foundation-only gate from exact frozen inputs."""
from pathlib import Path
import ast, copy, difflib, hashlib, json

P = Path(__file__).resolve().parent
B, R = P.parent, P.parents[3]
OLD = B / 'fourth-sixteen-control-gate'
TARGET = 'P196.Prefix10176.SeventeenBranchControl'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
ENDPOINTS = [TARGET + '.' + n for n in ('complete_seventeen_branch_control', 'complete_two_ancestor_seventeen_control')]
def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(p): return json.loads(p.read_text())
def write(name, obj): (P / name).write_text(json.dumps(obj, indent=2) + '\n')
def change(text, before, after, count=1):
    assert text.count(before) == count, (before, text.count(before), count)
    return text.replace(before, after)
def spec(p):
    raw = p.read_bytes()
    return {'path': str(p.relative_to(R)), 'bytes': len(raw), 'sha256': sha(raw),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}
def functions(text):
    return {n.name: '\n'.join(text.splitlines()[n.lineno-1:n.end_lineno])
            for n in ast.parse(text).body if isinstance(n, ast.FunctionDef)}

baseline_pins = {'preflight_inputs.py':'a4aa4b87b901b30ef65df2973b9c5f49c7ec895421dbbc3f8cb1cbb40a707a48',
    'verify_fourthsixteen_control.py':'b0f45b8bfd8f7690562ff946d5fc463459835b6d82b86e2de6c340d5891102c1',
    'dependency-intake.json':'109177d6b99bf505de9cb88fce5bf8dedf4f50766000149a8ed3f76a2f41f9ca',
    'plan.json':'b6fef52b7a2573215d75afd4727cc8177d7b65ceabc4fa01c2b184e715d6f13e',
    'workflow.yml.txt':'233f26c62dbfb6be5e56773b9590cbfdd0619c271ac170f72a6966b1cdafabcd'}
assert all(sha((OLD / n).read_bytes()) == h for n, h in baseline_pins.items())
source = B / '7114-seventeen-control/SeventeenBranchControl.lean.txt'
audit = B / '7114-seventeen-control/SeventeenBranchControl.expected-audit.lean.txt'
source_spec, audit_spec = spec(source), spec(audit)
assert source_spec['bytes'] == 27567 and source_spec['sha256'] == 'c0b45dee402f574ecb7f6c62d2dd3a8ce1305a92a15773a4a8feddd3f4add90a'
assert audit_spec['bytes'] == 11501 and audit_spec['sha256'] == 'd49d8e8ee65384df81a344e1d21ba0d93362aff41e617cbae185edad50dd982b'
author_path = source.parent / 'source-binding.json'
author = read(author_path)
assert author['module'] == TARGET and author['endpoints'] == ENDPOINTS
assert author['files'][source.name] == {k: source_spec[k] for k in ('bytes','sha256')}
assert author['files'][audit.name] == {k: audit_spec[k] for k in ('bytes','sha256')}

original_intake = read(OLD / 'dependency-intake.json')
intake = copy.deepcopy(original_intake)
intake['new_target_module'] = TARGET
intake['new_target_endpoint_count'] = 2
intake['new_gate_contract']['explicit_expected_types'] = 2
write('dependency-intake.json', intake)
plan = read(OLD / 'plan.json')
plan.update(schema='p196-one-module-two-endpoint-controls-v1', target=TARGET, endpoints=ENDPOINTS,
    source=source_spec, audit=audit_spec, expected_example_count=2,
    scope='One new Foundation-only literal/canonical control module, two complete imported expected-type examples for first8 and first10; native acceptance pending.')
plan['dependency_intake']['sha256'] = sha((P / 'dependency-intake.json').read_bytes())
write('plan.json', plan)

old_preflight = (OLD / 'preflight_inputs.py').read_text()
preflight = change(old_preflight, "TARGET = 'P196.Prefix10176.FourthSixteenControl'", "TARGET = '" + TARGET + "'")
preflight = change(preflight, ' == 3', ' == 2', 6)
preflight = change(preflight, 'final three-endpoint source/audit freeze pending', 'final two-endpoint source/audit freeze pending')
preflight = change(preflight, "'endpoint_count': 3", "'endpoint_count': 2")
(P / 'preflight_inputs.py').write_text(preflight)
old_controller = (OLD / 'verify_fourthsixteen_control.py').read_text()
controller = change(old_controller, "'new_endpoint_count':3", "'new_endpoint_count':2")
controller = change(controller, 'ONE_MODULE_THREE_ENDPOINTS_STRICT_PASS', 'ONE_MODULE_TWO_ENDPOINTS_STRICT_PASS')
controller = change(controller, 'r89-fourthsixteen-control-evidence', 'r89-seventeen-control-evidence')
(P / 'verify_seventeen_control.py').write_text(controller)
old_workflow = (OLD / 'workflow.yml.txt').read_text()
workflow = old_workflow
workflow_changes = []
for before, after in (
    ('Strict Serotine89 fourth-sixteen controls','Strict Serotine89 seventeen branch controls'),
    ('/fourth-sixteen-control/','/7114-seventeen-control/'),
    ('fourth-sixteen-control-gate','seventeen-control-gate'),
    ('fourthsixteen-control','seventeen-control'),
    ('verify_fourthsixteen_control.py','verify_seventeen_control.py')):
    count = workflow.count(before); assert count > 0
    workflow_changes.append({'before': before, 'after': after, 'occurrences': count})
    workflow = workflow.replace(before, after)
(P / 'workflow.yml.txt').write_text(workflow)

old_functions, new_functions = functions(old_preflight), functions(preflight)
unchanged_preflight = [name for name in old_functions if name != 'preflight']
assert all(old_functions[n] == new_functions[n] for n in unchanged_preflight)
receipt_start, receipt_end = '    blobs = load_selected(intake, archive_path)', '    packet_bindings = {}'
assert old_preflight[old_preflight.index(receipt_start):old_preflight.index(receipt_end)] == preflight[preflight.index(receipt_start):preflight.index(receipt_end)]
old_functions, new_functions = functions(old_controller), functions(controller)
unchanged_controller = [name for name in old_functions if name not in ('run','main')]
assert all(old_functions[n] == new_functions[n] for n in unchanged_controller)
assert intake['archives'] == original_intake['archives'] and intake['modules'] == original_intake['modules']
write('transport-delta.json', {'status':'HELD_EXACT_FOUNDATION_TWO_ENDPOINT_SPECIALIZATION',
    'baseline_path':str(OLD.relative_to(R)), 'baseline_sha256':baseline_pins,
    'preflight_sha256':sha(preflight.encode()), 'controller_sha256':sha(controller.encode()),
    'workflow_sha256':sha(workflow.encode()), 'workflow_substitutions':workflow_changes,
    'preflight_changes':['Target namespace','Six endpoint/example assertions3 to2','Returned endpoint count3 to2','Freeze message label'],
    'controller_changes':['New endpoint count3 to2','Success status label','Evidence directory'],
    'intake_metadata_changes':['new_target_module','new_target_endpoint_count','new_gate_contract.explicit_expected_types'],
    'unchanged_preflight_functions':unchanged_preflight,'unchanged_controller_functions':unchanged_controller,
    'original_foundation_four_members_unchanged':True,'original_foundation_receipt_dependency_block_verbatim':True,
    'archive_reads':0,'old_loader_calls':0,'native_invocations':0,'materializations':0,'source_edits':0,
    'live_workflow_changes':0,'ref_mutations':0,'external_writes':0})
patch = ''
for old_name,new_name,old_text,new_text in (
    ('preflight_inputs.py','preflight_inputs.py',old_preflight,preflight),
    ('verify_fourthsixteen_control.py','verify_seventeen_control.py',old_controller,controller),
    ('dependency-intake.json','dependency-intake.json',(OLD/'dependency-intake.json').read_text(),(P/'dependency-intake.json').read_text()),
    ('plan.json','plan.json',(OLD/'plan.json').read_text(),(P/'plan.json').read_text()),
    ('workflow.yml.txt','workflow.yml.txt',old_workflow,workflow)):
    patch += ''.join(difflib.unified_diff(old_text.splitlines(True),new_text.splitlines(True),
        fromfile='../fourth-sixteen-control-gate/'+old_name,tofile=new_name))
(P / 'transport-delta.patch').write_text(patch)
foundation, = intake['modules']
entries = [foundation[k] for k in ('source','object','trace')] + [foundation['acceptance']['receipt']]
write('selected-inputs.json', {'status':'HELD_ORIGINAL_FOUNDATION_DESCRIPTOR_SELECTION',
    'accepted_project_imports':[FOUNDATION], 'selected_member_count':4, 'archives':intake['archives'],
    'members':entries, 'archive_reads':0,'old_loader_calls':0,'native_invocations':0})
write('source-freeze.json', {'status':'AUTHOR_FROZEN_SOURCE_ONLY', 'module':TARGET,'endpoints':ENDPOINTS,
    'source':source_spec,'audit':audit_spec,'author_binding':spec(author_path),
    'public_endpoint_count':2,'full_expected_type_examples':2,'first_hit_times':[8,10],
    'source_native_acceptance':False,'immutable_blob_publication':'Root-owned; blob identifiers are computed file identities.',
    'later_first11_first12_probes_included':False})
write('HELD.json', {'status':'HELD','reason':'Root owns independent review and activation after current Q8 and PreA gates.',
    'target_module':TARGET,'new_module_count':1,'endpoint_count':2,'accepted_import_count':1,
    'original_selected_members':4,'workflow_archive':'workflow.yml.txt',
    'prospective_live_workflow':'.github/workflows/research-r89-seventeen-control-strict.yml',
    'live_workflow_installed':False,'native_invocations':0,'old_loader_calls':0,'archive_reads':0,
    'materializations':0,'external_writes':0,'source_edits':0,'registry_changes':0})
print(json.dumps({'status':'HELD_TWO_ENDPOINT_PACKET_PREPARED','plan_sha256':sha((P/'plan.json').read_bytes()),
    'source_sha256':source_spec['sha256'],'audit_sha256':audit_spec['sha256'],'native_invocations':0}))
