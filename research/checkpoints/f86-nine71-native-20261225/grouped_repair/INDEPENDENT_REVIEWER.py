#!/usr/bin/env python3
"""Independent static byte/type/delta review. Does not execute project code."""
from pathlib import Path
import hashlib
import json
import re
import stat
import sys

P = Path(sys.argv[1]) if len(sys.argv) > 1 else Path('/home/agent/cap_nine76_grouped_source_0001')
O = Path(sys.argv[2]) if len(sys.argv) > 2 else Path('/home/agent/uniform_nine76_source_review_0001')
A = json.loads((O / 'ACTUAL_AUTHORITY.json').read_text())
checks = []

def identity(b):
    if isinstance(b, str):
        b = b.encode('utf-8')
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def ck(name, ok, detail=None):
    row = {'check': name, 'passed': bool(ok)}
    if detail is not None:
        row['detail'] = detail
    checks.append(row)
    if not ok:
        raise AssertionError(json.dumps(row, ensure_ascii=False))

def read(path):
    return (P / path).read_text(encoding='utf-8')

def js(path):
    return json.loads(read(path))

def write(path, value):
    body = json.dumps(value, ensure_ascii=False, indent=2) + '\n'
    (O / path).write_bytes(body.encode('utf-8'))
    return identity(body)

remote = {r['path']: r for r in A['files']}
actual_paths = sorted(str(f.relative_to(P)) for f in P.rglob('*') if f.is_file())
ck('complete_candidate_inventory', actual_paths == sorted(remote) and len(remote) == 23)
for path, r in sorted(remote.items()):
    f = P / path
    b = f.read_bytes()
    i = identity(b)
    ck('regular_file:' + path, stat.S_ISREG(f.lstat().st_mode) and not f.is_symlink())
    ck('local_mode:' + path, stat.S_IMODE(f.lstat().st_mode) == 0o644 and r['mode'] == '100644')
    for key in ('bytes', 'sha256', 'git_blob_sha1'):
        ck('remote_complete_' + key + ':' + path, i[key] == r[key])
    ck('fresh_complete_remote_read:' + path, r['full_readback'] is True)
    if path.endswith('.json'):
        ck('json:' + path, isinstance(json.loads(b), dict))
ck('total_candidate_bytes', sum(r['bytes'] for r in remote.values()) == 832881)
ck('candidate_identity', A['candidate'] == {
    'commit':'99c9a4063787e61a086e1bfdec65e816de479996',
    'tree':'6782f6790c8b61f47ce791521883f2825b9b3a4a',
    'sole_parent':'7fbbe6b72a7a28607a022684bf44dd9d14855575',
    'root':'research/checkpoints/f86-nine76-grouped-decidability-repair-20261225',
    'packet_tree':'1e33ed7aadbfaae1d1090d69b82c3ec20acb1508'})
prefix = A['candidate']['root'] + '/'
ck('actual_compare_exact_23_additions', len(A['complete_actual_diff']) == 23 and
   sorted(r['path'] for r in A['complete_actual_diff']) == [prefix + p for p in sorted(remote)] and
   all(r['status'] == 'added' and r['sha'] == remote[r['path'][len(prefix):]]['git_blob_sha1'] for r in A['complete_actual_diff']))

# Reproduce the packet Merkle tree from the complete independently read blobs.
def tree_sha(rows):
    entries = {}
    for path, mode, sha in rows:
        first, sep, rest = path.partition('/')
        if sep:
            entries.setdefault(first, []).append((rest, mode, sha))
        else:
            entries[first] = (mode, sha)
    encoded = []
    for name, value in entries.items():
        if isinstance(value, list):
            mode, sha, sortkey = '40000', tree_sha(value), name + '/'
        else:
            mode, sha = value
            sortkey = name
        encoded.append((sortkey.encode(), mode.encode() + b' ' + name.encode() + b'\0' + bytes.fromhex(sha)))
    b = b''.join(v for _, v in sorted(encoded))
    return hashlib.sha1(b'tree ' + str(len(b)).encode() + b'\0' + b).hexdigest()

ck('packet_tree_reproduced', tree_sha([(p, r['mode'], r['git_blob_sha1']) for p,r in remote.items()]) == A['candidate']['packet_tree'])
manifest = js('SOURCE_MANIFEST.json')
ck('manifest_exact22', len(manifest['files']) == 22 and {r['path'] for r in manifest['files']} == set(remote) - {'SOURCE_MANIFEST.json'})
ck('manifest_cycle_exclusion', manifest['cycle_exclusion'] == ['SOURCE_MANIFEST.json'])
for row in manifest['files']:
    ck('manifest_row:' + row['path'], all(row[k] == remote[row['path']][k] for k in ['bytes','sha256','git_blob_sha1','mode']))

source_path = 'draft/OuterElevenTenNinthNinthThirdGrowthSupport.lean.txt'
old_path = 'original/OuterElevenTenNinthNinthThirdGrowthSupport.lean.txt'
audit_path = 'draft/ActualFullTypeAudit.lean.txt'
source, old, audit = read(source_path), read(old_path), read(audit_path)
delta = js('EXACT_SOURCE_DELTA.json')
insert, anchor = delta['body'], delta['marker']
ck('one_unique_anchor', old.count(anchor) == source.count(anchor) == 1)
ck('single_1903_byte_insertion', identity(insert)['bytes'] == 1903 and len(source.encode()) - len(old.encode()) == 1903)
ck('forward_exact', old.replace(anchor, insert + anchor, 1) == source)
ck('inverse_exact', source.replace(insert, '', 1) == old and source.count(insert) == 1)
ck('delta_original_identity', identity(old) == delta['original'])
ck('delta_current_identity', identity(source) == delta['current'])
ck('only_before_old_grouped_proof', source[:source.index(insert)] == old[:old.index(anchor)] and source[source.index(anchor):] == old[old.index(anchor):])

def headers(text):
    out = []
    for m in re.finditer(r'(?m)^(?:private )?theorem\s+([A-Za-z_0-9]+)\b', text):
        end = text.index(':= by', m.start())
        out.append({'name': m.group(1), 'text': text[m.start():end].rstrip()})
    return out

old_headers, new_headers = headers(old), headers(source)
ck('all_30_original_theorem_headers', len(old_headers) == len(new_headers) == 30)
for i, (a, b) in enumerate(zip(old_headers, new_headers)):
    ck('literal_header:' + a['name'], a == b)
endpoint_name = 'actual196_0001000_ten_ninth_ninth_third_growth_support'
endpoint = 'P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNinthThirdGrowthSupport.' + endpoint_name
marker = 'theorem ' + endpoint_name + '\n'
public_suffix = source[source.index(marker):]
ck('complete_public_suffix_unchanged', public_suffix == old[old.index(marker):])
full_type = public_suffix[:public_suffix.index(':= by')].rstrip()
literal = full_type[len(marker):]
audit_literal = audit.split('example\n',1)[1].split(' :=\n',1)[0]
ck('literal_source_audit_full_type', literal == audit_literal)
public = js('PUBLIC_TYPES.json')['actual']
ck('metadata_full_literal_type', public['full_type'] == full_type)
ck('metadata_endpoint', public['endpoint'] == endpoint)
binders = re.findall(r'^\s*\((\w+)\s*:', literal, re.M)
# The first line has four binders; use the entire initial telescope, not line starts.
telescope = literal[:literal.index(' :\n')]
binders = re.findall(r'\((\w+)\s*:', telescope)
expected_binders = ['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']
ck('exact_17_binders', binders == expected_binders == public['original_binders'])
ck('exact_14_original_premises', len([b for b in binders if b not in ['t','d','L']]) == 14 == public['original_premise_count'])
ck('same_existing_two_arrow_conditions', public['additional_antecedents'] == ['columnSum d L 4 = 9','columnSum d L 5 = 9'] and '\n    columnSum d L 4 = 9 → columnSum d L 5 = 9 →\n' in full_type)
ck('single_public_endpoint', len(re.findall(r'(?m)^theorem ', source)) == 1)
ck('single_full_audit_example', len(re.findall(r'(?m)^example', audit)) == 1)
ck('single_exact_axiom_query', re.findall(r'(?m)^#print axioms (.*)$', audit) == [endpoint])
ck('audit_exact_original_pin', identity(audit)['sha256'] == 'b84f1d5b653c7ae860b83190775b20a0f6c4407f5285c86f944a9ed685cfc75f' and len(audit.encode()) == 4117)
for label, pattern in [
    ('imports',r'(?m)^import .*'), ('options',r'(?m)^set_option .*'),
    ('markers',r'dbg_trace [^\n]*'), ('namespaces',r'(?m)^(?:namespace|end)(?: .*)?$')]:
    ck(label + '_unchanged', re.findall(pattern, source) == re.findall(pattern, old))
ck('one_new_private_instance', re.findall(r'(?m)^private instance (\w+)', insert) == ['grouped_decidable'])
ck('no_new_import_options_public_declarations', re.search(r'(?m)^(import|set_option|theorem|def|abbrev|axiom|namespace|open)\b', insert) is None)
ck('no_new_admission_classical_native_execution', re.search(r'\b(sorry|admit|axiom|native_decide|noncomputable|Classical|run_cmd|run_tac)\b|#eval', insert) is None)

def grouped(text):
    return text.split('private abbrev Grouped (x y z : Nat) : Prop :=\n',1)[1].split('\n\n',1)[0]

grouped_text = grouped(source)
ck('grouped_proposition_unchanged', grouped_text == grouped(old))
rows = [line.strip().removesuffix(' ∨') for line in grouped_text.splitlines()]
instances = re.findall(r'^  letI : Decidable (.*) := inferInstance$', insert, re.M)
ck('exact_sixteen_row_instances', len(rows) == len(instances) == 16)
counts=[]
for i, (row, inst) in enumerate(zip(rows, instances)):
    ck('exact_row_decision:' + str(i), row == inst)
    c = {'row':i, 'nat_equalities':len(re.findall(r'\b[xyz] = [0-9]+\b', row)), 'and_nodes':row.count('∧'), 'or_nodes':row.count('∨')}
    counts.append(c)
    ck('row_structural_counts:' + str(i), c == delta['row_instance_counts'][i])
    ck('bounded_row_syntax:' + str(i), sum(c[k] for k in ['nat_equalities','and_nodes','or_nodes']) <= 19)
ck('no_table_case_enumeration_in_repair', sum(c['nat_equalities'] for c in counts) == 108 and sum(c['and_nodes'] for c in counts) == 32 and sum(c['or_nodes'] for c in counts) == 60)
ck('outer_or_composition', delta['outer_or_nodes'] == len(rows)-1 == 15 and insert.endswith('  unfold Grouped\n  infer_instance\n\n'))
ck('all_row_instances_in_scope_before_outer', insert.count('letI : Decidable') == 16 and insert.rfind('letI : Decidable') < insert.index('  unfold Grouped'))
ck('original_decide_consumer_unchanged', 'fun p => decide (Grouped p.1 p.2.1 p.2.2)' in source and 'of_decide_eq_true ((List.all_eq_true.mp checked) (x,y,z) h)' in source)

prelude, synth = read('reference/Lean419_Prelude.lean.txt'), read('reference/Lean419_SynthInstance.lean.txt')
for pm in A['primary_matches']:
    ck('primary_full_match:' + pm['path'], pm['full_body_equal'] and all(identity(read(pm['path']))[k] == pm[k] for k in ['bytes','sha256','git_blob_sha1']))
ck('Lean419_constructive_Nat_decision', 'instance : DecidableEq Nat := Nat.decEq' in prelude and 'protected def Nat.decEq' in prelude)
ck('Lean419_constructive_And_decision', 'Decidable (And p q)' in prelude and '[dp : Decidable p] [dq : Decidable q]' in prelude)
ck('Lean419_constructive_Or_decision', 'Decidable (Or p q)' in prelude)
ck('primary_source_synth_size_option', 'synthInstance.maxSize' in synth and 'defValue := 128' in synth)
ck('no_unsupported_measured_cause_claim', delta['monolithic_default_size_exhaustion_not_instrumented'] is True)

history = js('historical/INDEPENDENT_SOURCE_REVIEW.json')
ck('genuine_prior_independent_status', history['status'] == 'PASS_UNCOMPILED' and history['reviewer'] == 'audit_existing')
for key, path in [('source',old_path),('audit',audit_path),('finite_source','reference/ThirdGrowthNinthSupport.lean.txt'),('finite_audit','reference/FiniteFullTypeAudit.lean.txt')]:
    ck('prior_review_exact_' + key, all(history[key][k] == identity(read(path))[k] for k in ['bytes','sha256','git_blob_sha1']))
boot = A['original_bootstrap']
ck('original_bootstrap_exact', boot['commit'] == A['candidate']['sole_parent'])
source_map = {r['path']:r for r in boot['source_tree']['tree']}
audit_map = {r['path']:r for r in boot['audit_tree']['tree']}
for name, path, m in [
    ('OuterElevenTenNinthNinthThirdGrowthSupport.lean.txt',old_path,source_map),
    ('ThirdGrowthNinthSupport.lean.txt','reference/ThirdGrowthNinthSupport.lean.txt',source_map),
    ('OuterElevenTenNinthNinthThirdGrowthSupport.lean.txt',audit_path,audit_map),
    ('ThirdGrowthNinthSupport.lean.txt','reference/FiniteFullTypeAudit.lean.txt',audit_map)]:
    i=identity(read(path));r=m[name]
    ck('original_live_tree:' + path, r['sha'] == i['git_blob_sha1'] and r['size'] == i['bytes'] and r['mode'] == '100644')

run=js('original/run.json'); log=read('original/ACTUAL_COMPILE.log')
ck('original_overall_failure', run['status'] == 'failed' and run['source_commit'] == boot['commit'])
ck('original_four_processes_only', run['native_processes_started'] == 4 and len(run['stages']) == 4)
ck('only_observed_finite_target', len(run['targets']) == 1 and run['targets'][0]['module'] == 'ThirdGrowthNinthSupport')
stage_logs=['original/ThirdGrowthNinthSupport.compile.log','original/ThirdGrowthNinthSupport.official_replay.log','original/ThirdGrowthNinthSupport.imported_audit.log','original/ACTUAL_COMPILE.log']
for i,(stage,path) in enumerate(zip(run['stages'],stage_logs)):
    ck('stage_log_identity:' + str(i), identity(read(path))['sha256'] == stage['log_sha256'])
    ck('original_stage_result:' + str(i), stage['returncode'] == (0 if i<3 else 1) and stage['status'] == ('passed' if i<3 else 'failed'))
    ck('original_stage_postcheck_observation:' + str(i), stage['postcheck']['status'] == 'passed' and stage['postcheck']['runtime']['status'] == 'passed')
ck('exact_missing_decision_error_count', log.count(': error: failed to synthesize') == 2)
ck('original_error_sites', ':557:16:' in log and ':559:8:' in log and 'Grouped p.fst p.snd.fst p.snd.snd' in log and 'Grouped x y z' in log)
ck('original_error_recovery_rejected', 'sorryAx' in log and run['stages'][-1]['status'] == 'failed')
ck('no_actual_replay_or_audit_observed', [(s['module'],s['stage']) for s in run['stages'] if s['module'] != 'ThirdGrowthNinthSupport'] == [(endpoint.rsplit('.',1)[0],'compile')])
finite_target=run['targets'][0]
ck('observed_finite_null_fields', finite_target['trace_sha256'] is None and finite_target['canonical_replay_key'] is None)
ck('observed_finite_object_pin', finite_target['object_sha256'] == 'c67462ed8a90fa8d65169e39705fc2dc15f2be167728183c00ca77994b366194')
ck('no_old_native_actions_original_receipt', run['old_source_compilations'] == 0 and run['old_replays'] == 0 and run['canonical_key_updates'] == 0)

input_boundary=js('INPUT_BOUNDARY.json'); old_inputs=js('historical/INPUT_SPEC58.json')
ck('historical58_intact', len(old_inputs['inputs']) == 58 and input_boundary['historical_accepted_inputs'] == 58)
ck('prospective59_honest', input_boundary['required_inputs_for_future_actual_retry'] == 59 and input_boundary['status'] == 'SOURCE_ONLY_PROSPECTIVE59_NO_CURRENT_ACTIVATION')
component=input_boundary['additional_original_finite_module']
ck('formal_finite_admission_not_inferred', component['formal_admission_record'] is None and component['computed_git_blob_identity_is_not_a_publication_claim'])
ck('observed_target_exact', component['observed_original_target_record'] == finite_target)
ck('finite_object_identity_boundary', component['original_object']['bytes'] == 1091728 and component['original_object']['sha256'] == finite_target['object_sha256'] and component['original_object']['git_blob_sha1'] == '3e72a2b92cc0e9585d79fede99ac337b6abded46')
for k in ['finite_module_compile_processes_allowed','finite_module_replays_allowed','finite_module_imported_audit_processes_allowed','old_proof_native_processes_allowed']:
    ck('future_zero_repeated_work:' + k, input_boundary[k] == 0)
ck('future_only_actual_three_stages', input_boundary['future_native_stages'] == ['actual.compile','actual.official_replay','actual.imported_audit'] and input_boundary['future_selected_new_endpoints'] == 1)

bindings={
    'schema':1, 'status':'PASS_INDEPENDENT_STATIC_BINDINGS', 'reviewer':'uniform_gluing',
    'candidate':A['candidate'], 'scope':'One inserted private decidability instance; unchanged actual public theorem and unchanged finite component bytes.',
    'counts':{'checks':len(checks),'files':len(remote),'complete_remote_bytes':sum(r['bytes'] for r in remote.values()),'old_theorem_headers':len(old_headers),'original_binders':17,'original_premises':14,'new_private_instances':1,'row_decisions':16},
    'complete_remote_file_bindings':A['files'], 'complete_actual_diff':A['complete_actual_diff'],
    'primary_full_body_matches':A['primary_matches'],
    'source':dict(file=source_path,**identity(source)), 'audit':dict(file=audit_path,**identity(audit)),
    'original_source':dict(file=old_path,**identity(old)),
    'complete_current_source':source, 'complete_original_source':old, 'complete_literal_audit':audit,
    'exact_insert':insert,'insert_identity':identity(insert), 'anchor':anchor,
    'literal_public_type':literal, 'full_public_type':full_type,'public_suffix_identity':identity(public_suffix),
    'original_headers':old_headers,'grouped_proposition':grouped_text,'row_decisions':instances,
    'structural_counts':{'rows':counts,'outer_or_nodes':15,'qualifier':'Syntactic counts only; not runtime measurements or a repeated finite-model computation.'},
    'original_bootstrap':{'commit':boot['commit'],'root':boot['root'],'pins_sha256':boot['pins_sha256'],'source_tree':boot['source_tree'],'audit_tree':boot['audit_tree']},
    'prior_independent_review':{'commit':'9f8aef28ad91548f2b9e8ad7c7f06dcec526f2cd','file':'research/checkpoints/f86-ten-nine-third-growth-ninth-support-source-20261225/INDEPENDENT_SOURCE_REVIEW.json',**identity(read('historical/INDEPENDENT_SOURCE_REVIEW.json')),'reviewer':'audit_existing','reused_scope':'Unchanged prior whole-source and finite-data review; computations not repeated here.'},
    'original_failure':{'run':51861439237,'job':160337119949,'attempt':1,'run_receipt':identity(read('original/run.json')),'complete_actual_compile_log':log,'actual_compile_log_identity':identity(log),'actual_module_status':'FAILED_UNACCEPTED','stages':[{'module':s['module'],'stage':s['stage'],'returncode':s['returncode'],'seconds':s['seconds'],'log_sha256':s['log_sha256']} for s in run['stages']]},
    'observed_finite_component':{'target':finite_target,'raw_object':component['original_object'],'formal_custody_admission_checked_in_this_review':False,'separate_admission_pending_in_candidate':True},
    'prospective_boundary':input_boundary,
    'execution':{'project_source_executions':0,'Lean_processes':0,'controller_or_helper_executions':0,'finite_model_recomputations':0,'artifact_provider_acquisitions':0,'ref_mutations':0,'reviewer_static_checker_executed':True},
    'checks':checks}
binding_id=write('INDEPENDENT_BINDINGS.json',bindings)
summary={'checks':len(checks),'failed_checks':sum(not x['passed'] for x in checks),'source':identity(source),'audit':identity(audit),'public_suffix':identity(public_suffix),'literal_type':identity(literal),'insert':identity(insert),'bindings':binding_id}
write('COMPUTED_SUMMARY.json',summary)
print(json.dumps(summary,ensure_ascii=False,indent=2))
