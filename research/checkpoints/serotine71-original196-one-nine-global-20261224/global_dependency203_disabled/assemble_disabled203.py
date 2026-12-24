"""Disabled Global3/9 data assembly. No network, restoration, or native execution."""
from pathlib import Path
import copy, hashlib, importlib.util, json, zipfile
root=Path('/tmp/p196-global71');out=root/'global_hosted'
sha=lambda b:hashlib.sha256(b).hexdigest()
def read(path): return json.loads(Path(path).read_bytes())
def ident(path):
 p=Path(path);raw=p.read_bytes();return {'path':str(p),'bytes':len(raw),'sha256':sha(raw)}
basepath=out/'accepted_imports.191.disabled.json'
jointpath=root/'joint_input/JOINT19_PROVIDER_FRAGMENT.disabled.json'
base=read(basepath);joint=read(jointpath)
assert sha(basepath.read_bytes())=='95e73ca40045ce84e2af0a1d852cb2d1e5ab9337b0680754e873c917dbec44a3'
assert sha(jointpath.read_bytes())=='8fd6095d8024128925ac800c90a76c1e5a28150e915d8e73fe97dc79fd0f7c7c'
assert base['enabled'] is False and len(base['context_conflicts'])==2
result=copy.deepcopy(base);old={r['module']:r for r in base['imports']};rows=copy.deepcopy(old)
for key,value in joint['providers'].items():
 assert key not in result['providers']
 result['providers'][key]=copy.deepcopy(value)
added=[];overlap=[]
for row in joint['imports']:
 name=row['module']
 if name in rows:
  for role in ['source','object']:
   for field in ['sha256','bytes']:assert row[role][field]==rows[name][role][field],(name,role,field)
  assert row['imports']==rows[name]['imports'];overlap.append(name)
 else:rows[name]=copy.deepcopy(row);added.append(name)
assert len(rows)==203 and len(added)==12 and len(overlap)==7
assert all(rows[n]==v for n,v in old.items())
result['imports']=list(rows.values())
result['original_joint_receipts']=copy.deepcopy(joint['original_receipts'])
result['original_joint_packet_metadata']=copy.deepcopy(joint['original_packet_metadata'])
result['expected_import_count']=203
result['status']='OLD203_BOUND_JOINT_FOUR_AND_CONTEXT_COMPATIBILITY_PENDING'
result['assembly_provenance']['joint19_fragment']=ident(jointpath)
result['assembly_provenance']['joint19_independent_review']=ident(root/'joint_input/JOINT19_FRAGMENT_INDEPENDENT_REVIEW.json')
result['assembly_provenance']['new_joint_old_dependency_names']=added
result['assembly_provenance']['prepared_future_import_count_after_four_genuine_acceptances']=207
targets=copy.deepcopy(joint['pending_source_only_targets'])
assert len(targets)==4 and all(t['object'] is None for t in targets)
assert not {t['module'] for t in targets}&set(rows)
pending={'schema':'p196-r71-pending-joint-four-v1','enabled':False,
'status':'SOURCE_ONLY_NO_ACCEPTED_OBJECTS','targets':targets,'accepted_objects':[],
'original_fragment':ident(jointpath),'acceptance_receipt':None,'acceptance_review':None}
prefix='research/checkpoints/serotine71-original196-one-nine-global-20261224'
reviews={
'StrongEntry185':('782aa31091a24da04250e3629cd0cfa24dd87a42',
prefix+'/dependency_review/StrongEntry_intake_review.json',
Path('/tmp/p196-strong-entry-intake71/ACCEPTANCE_INTAKE_REVIEW.json')),
'original17Head3':('782aa31091a24da04250e3629cd0cfa24dd87a42',
prefix+'/dependency_review/Head3_acceptance_intake.json',
Path('/tmp/p196-head3-intake71/HEAD3_ACCEPTANCE_INTAKE.json')),
'original10Prior2_9':('9ca1d48945d93569452388f682f5a9774e630e5b',
prefix+'/compatibility_review/PRIOR9_ACCEPTANCE_INTAKE.json',
Path('/tmp/p196-prior9-intake71/PRIOR9_ACCEPTANCE_INTAKE.json'))}
review_specs={}
for group,(commit,path,local) in reviews.items():
 raw=local.read_bytes()
 review_specs[group]={'kind':'repository_file','commit':commit,'path':path,'bytes':len(raw),'sha256':sha(raw)}
def member(archive,name,raw):
 return {'kind':'archive_member','archive':archive,'member':name,'bytes':len(raw),'sha256':sha(raw)}
with zipfile.ZipFile('/tmp/p196-strong-entry-intake71/original-ci-artifact.zip') as archive:
 name='hosted-result.json';raw=archive.read(name)
 assert json.loads(raw)['status']=='PASSED_FIVE_TARGETS_AND_EXACT_IMPORTED_AUDIT'
 strong_receipt=member('strongentry003',name,raw)
joint_archive=Path(joint['original_artifact']['path'])
with zipfile.ZipFile(joint_archive) as archive:
 name='home/runner/work/_temp/r74-joint16-evidence/result.json';raw=archive.read(name)
 failure=json.loads(raw);assert failure['status']=='FAILED' and failure['native_processes_started']==0
 joint_receipt=member('joint19_original_inputs',name,raw)
 name='home/runner/work/_temp/r74-joint16-packet/joint16-applied-audit-contract-review.json'
 raw=archive.read(name)
 assert json.loads(raw)['status']=='SOURCE_ONLY_EXACT_CONTRACT_REVIEW_PASSED_COMPILATION_PENDING'
 joint_review=member('joint19_original_inputs',name,raw)
head_receipt=copy.deepcopy(base['original_head_receipts']['original_head_report'])
prior_receipt=copy.deepcopy(base['original_prior_receipts']['official-report.json'])
result['group_binding_evidence']={
'StrongEntry185':{'original_receipt':strong_receipt,'independent_review':review_specs['StrongEntry185']},
'original17Head3':{'original_receipt':head_receipt,'independent_review':review_specs['original17Head3']},
'original10Prior2_9':{'original_receipt':prior_receipt,'independent_review':review_specs['original10Prior2_9']},
'original74Joint16':{'original_receipt':joint_receipt,'independent_review':joint_review}}
def binding(spec):
 return {'file':'original-receipts/'+spec['sha256']+'.bin','sha256':spec['sha256'],'bytes':spec['bytes']}
groups={}
for name,evidence in result['group_binding_evidence'].items():
 groups[name]={'status':'pending' if name=='original74Joint16' else 'accepted','scope':'original_acceptance',
 'original_receipt':binding(evidence['original_receipt']),'independent_review':binding(evidence['independent_review'])}
strongbase=read(out/'accepted_imports.disabled.json')
groups['StrongEntry185']['modules']=[r['module'] for r in strongbase['imports']]
groups['original17Head3']['modules']=['P196.Actual196NongrowthAdjacency.OneNineGrowthHead']
groups['original10Prior2_9']['modules']=['P196.Actual196NongrowthAdjacency.PriorClockTen',
'P196.Actual196NongrowthAdjacency.PriorClockTenNoEight']
groups['original74Joint16'].update(modules=[t['module'] for t in targets],
original_receipt_evidence_role='ORIGINAL_FAILED_ATTEMPT_NOT_ACCEPTANCE',
independent_review_evidence_role='ORIGINAL_SOURCE_CONTRACT_REVIEW_COMPILATION_PENDING',
acceptance_receipt=None,acceptance_review=None,replacement_required_before_acceptance=True)
normal=read(root/'compatibility/compatibility_inputs.json')
selected=[{'module':r['module'],'imports':r['imports'],'source_sha256':r['source']['sha256'],
'object_sha256':r['object']['sha256']} for r in normal['imports']]
for s in selected:
 assert rows[s['module']]['source']['sha256']==s['source_sha256']
 assert rows[s['module']]['object']['sha256']==s['object_sha256']
 assert rows[s['module']]['imports']==s['imports']
bindings={'schema':'p196-r71-global-dependency-bindings-v1','enabled':False,
'status':'pending_original_acceptances_and_context_compatibility',
'evidence_root_semantics':'Relative to restorer evidence_root; all listed bytes are retained by explicit manifest providers.',
'groups':groups,
'context_compatibility':{'status':'UNVERIFIED','unresolved_conflicts':copy.deepcopy(result['context_conflicts']),
'records':[],'acceptance_receipt':None,'independent_review':None,
'expected_selected_modules':selected,'expected_selected_count':7,
'expected_replayed_modules':copy.deepcopy(normal['affected_reused_consumers']),
'expected_final_accepted_import_count':207,
'expected_receipt_schema':'p196-r71-two-consumer-context-receipt-v1',
'expected_receipt_status':'passed','expected_native_processes':2,'expected_old_source_compilations':0,
'original_keys_must_remain_unchanged':True,
'must_compare_receipt_source_and_object_sets_to_restored_imports_before_native':True},
'accepted_import_count_now':203,'pending_target_modules':[t['module'] for t in targets],
'future_accepted_import_count_only_after_four_actual_acceptances':207,
'proposed_controller_group_literal_change':{'old':'StrongEntry184','new':'StrongEntry185',
'applied':False,'requires_paired_controller_and_pins_review':True},
'native_commands_run':0}
requirements={
'schema':'p196-r71-compatibility-binding-requirements-v1','enabled':False,
'status':'REQUIRED_GUARDS_DEFINED_NO_ACCEPTANCE_CLAIM',
'controller_location':'bind_imports after exact source/object restoration and before install_links or any native stage',
'actual_receipt_schema':'p196-r71-two-consumer-context-receipt-v1',
'expected_selected_modules':selected,'expected_selected_count':7,'required_future_closure_count':207,
'required_checks':[
'Hash-check the actual original receipt and independent acceptance review via restorer evidence paths.',
'Require original receipt status passed, schema exact, and context_compatibility.status accepted_same_object_context.',
'Require exactly the seven source-hash module names and seven object-hash relative paths; reject additions, omissions, or duplicates.',
'For each selected module require receipt selected_source_hashes, selected_object_hashes, context_compatibility.selected_objects, and restored intake source/object hashes to agree with the frozen expected_selected_modules.',
'Require receipt source_graph on the seven names to match actual restored source imports.',
'Require exactly two successful stages for IncomingNineEighteen then OneNineGrowthHead, each original object unchanged before and after, exit zero, no timeout or launch error.',
'Require two native_launch_attempts and native_processes_started, zero old_source_compilations, new_theorem_credit, and canonical_key_updates, original_keys_relabelled false.',
'Require before_native, both stage postchecks, latest_postcheck, and final_postcheck passed, each runtime passed and restored_objects count seven.',
'Require each actual stage command names the pinned official checker and exact module; bind checker binary/source and runtime identities to accepted runtime inventory.',
'Require full accepted imported closure count207, all four Joint targets genuinely accepted, empty unresolved context conflicts, and all group receipts/reviews bound before native.'],
'pending_receipt':None,'pending_independent_acceptance_review':None,'new_proof_credit':0}
helperpath=root/'gate_draft/restore_imports.py'
sp=importlib.util.spec_from_file_location('r71_global_data',helperpath);helper=importlib.util.module_from_spec(sp);sp.loader.exec_module(helper)
assert len(helper.validate_graph(result))==203
actual_specs={spec['sha256']:spec for _,spec in helper.walk_providers(result)}
for group in groups.values():
 for key in ['original_receipt','independent_review']:
  assert group[key]['sha256'] in actual_specs
  assert group[key]['file']=='original-receipts/'+group[key]['sha256']+'.bin'
assert result['context_conflicts']==base['context_conflicts']
assert result['enabled'] is False and result['pending_roots']==base['pending_roots']
filemap={}
for name,obj in [('accepted_imports.203.disabled.json',result),('pending_joint_targets.disabled.json',pending),
('dependency_bindings.disabled.json',bindings),('COMPATIBILITY_BINDING_REQUIREMENTS.disabled.json',requirements)]:
 p=out/name;raw=(json.dumps(obj,indent=2)+'\n').encode();p.write_bytes(raw);filemap[name]=ident(p)
review={'schema':'p196-r71-disabled203-binding-assembly-review-v1','status':'PREPARED_DISABLED_WITH_EXPLICIT_PENDING_EVIDENCE',
'files':filemap,'old_import_count':203,'unchanged191_rows':True,'joint_old_overlap_count':7,'joint_old_added_count':12,
'joint_target_placeholders':4,'joint_target_objects_in_imports':0,'context_conflicts':2,
'actual_joint_failure_receipt_not_acceptance':True,
'joint_source_only_contract_review_not_acceptance':True,
'all_group_receipt_and_review_paths_bound_to_explicit_providers':True,
'future_compatibility_selected_seven_match_actual203_now':True,
'future_required_accepted_count':207,
'controller_and_pins_mutated':False,'source_audit_mutations':0,'native_commands':0,'http_requests':0,
'baseline191':ident(basepath),'joint19':ident(jointpath)}
p=out/'DISABLED203_BINDING_ASSEMBLY_REVIEW.json';p.write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'files':filemap,'review':ident(p)}))

