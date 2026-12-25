#!/usr/bin/env python3
"""Inactive metadata assembly only. Does not invoke preparation, Lean, or a checker."""
from pathlib import Path
import ast,copy,difflib,hashlib,importlib.util,json,re,sys,textwrap,yaml
sys.dont_write_bytecode=True
root=Path('/workspace/scratch/30fd3ccf47f1/p196-research8')
cp=root/'research/checkpoints/serotine8-nongrowth-20261224'
base=cp/'standalone_oddblock_staging'
stage=cp/'standalone_twoincoming_staging'
packet=stage/'packet'
def ident(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(p,b):
    assert not p.exists(),str(p)
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes(b)
def dump(p,v):
    put(p,(json.dumps(v,sort_keys=True,indent=2)+'\n').encode())
def rewrite(s,changes):
    for before,after in changes:
        assert before in s,before
        s=s.replace(before,after)
    return s
def common(s):
    return s.replace('oddblock','twoincoming').replace('Direct196OddBlock','Direct196TwoIncoming')
f=json.loads((stage/'freeze_inputs.json').read_bytes())
assert f['root_release_approved'] is False and f['preparation_invocations']==f['native_processes']==0
assert len(f['sources'])==2 and sum(len(x['endpoints']) for x in f['sources'])==3
assert f['required_source_ancestor']=='1e7d5d88150ab8eee329a63bce51746cda20b823'
assert not packet.exists()
original=json.loads((base/'packet/control.json').read_bytes())
assert original['original_module_count']==86 and original['new_module_count']==3 and original['new_endpoint_count']==4
assert ident((base/'packet/dependency_manifest.json').read_bytes())['sha256']==f['dependency_manifest_sha256']
assert ident((base/'original_archives.json').read_bytes())['sha256']=='d0ee59784a5a99bca4d32c6ad48cd8a8a77f98edf35285df08240dcbdade3e66'
baseline_pins={}
for p in ['packet/gate.py','packet/publish_receipt.py','packet/control.json','workflow.yml','original_archives.json']:
    baseline_pins[p]=ident((base/p).read_bytes())
dependency_files=[p for p in original['packet_files'] if p.startswith(('bundles/','helpers/','manifests/')) or p=='dependency_manifest.json']
assert len(dependency_files)==17
dependency_rows=[]
for p in dependency_files:
    raw=(base/'packet'/p).read_bytes()
    assert ident(raw)==original['packet_files'][p]
    put(packet/p,raw)
    dependency_rows.append({'path':p,**ident(raw)})
put(stage/'original_archives.json',(base/'original_archives.json').read_bytes())
gate=common((base/'packet/gate.py').read_text())
gate=rewrite(gate,[
    ('Frozen3/4 standalone gate','Frozen2/3 standalone gate'),
    ('c["new_module_count"]==len(c["targets"])==3 and c["new_endpoint_count"]==4,"Scope3/4"',
     'c["new_module_count"]==len(c["targets"])==2 and c["new_endpoint_count"]==3,"Scope2/3"'),
    ('len(all_endpoints)==len(set(all_endpoints))==4,"Exactly four distinct endpoints"',
     'len(all_endpoints)==len(set(all_endpoints))==3,"Exactly three distinct endpoints"'),
    ('==4,"Four expanded intended-type applications"','==3,"Three expanded intended-type applications"'),
    ('"new_module_count":3,"new_endpoint_count":4','"new_module_count":2,"new_endpoint_count":3'),
    ('h.NATIVE_PROCESSES==7,"Exactly three compile, three replay, one expanded audit processes"',
     'h.NATIVE_PROCESSES==5,"Exactly two compile, two replay, one expanded audit processes"'),
    ('THREE_SOURCE_FOUR_ENDPOINT_STRICT_STANDALONE_PASS','TWO_SOURCE_THREE_ENDPOINT_STRICT_STANDALONE_PASS'),
    ('"modules":3,"endpoints":4','"modules":2,"endpoints":3')
])
publisher=common((base/'packet/publish_receipt.py').read_text())
publisher=rewrite(publisher,[
    ('frozen3/4 gate','frozen2/3 gate'),
    ('THREE_SOURCE_FOUR_ENDPOINT_STRICT_STANDALONE_PASS','TWO_SOURCE_THREE_ENDPOINT_STRICT_STANDALONE_PASS'),
    ('result["new_module_count"]==3 and result["new_endpoint_count"]==4 and result["native_processes"]==7',
     'result["new_module_count"]==2 and result["new_endpoint_count"]==3 and result["native_processes"]==5'),
    ('["compile","replay"]*3+["audit"]','["compile","replay"]*2+["audit"]'),
    ('len(result["axioms"])==4,"Four endpoints"','len(result["axioms"])==3,"Three endpoints"'),
    ('len(result["targets"])==3,"Three target results"','len(result["targets"])==2,"Two target results"'),
    ('three-module-four-endpoint','two-module-three-endpoint'),
    ('"module_count":3,"audited_endpoint_count":4','"module_count":2,"audited_endpoint_count":3'),
    ('"native_processes":7','"native_processes":5'),
    ('Three standalone Lean4.19.0 strict compiles','Two standalone Lean4.19.0 strict compiles')
])
ast.parse(gate);ast.parse(publisher)
put(packet/'gate.py',gate.encode());put(packet/'publish_receipt.py',publisher.encode())
controller_diff=''
for name in ['gate.py','publish_receipt.py']:
    controller_diff+=''.join(difflib.unified_diff((base/'packet'/name).read_text().splitlines(True),(packet/name).read_text().splitlines(True),fromfile='original_3_4/packet/'+name,tofile='inactive_2_3/packet/'+name))
put(stage/'controller_scope_diff.patch',controller_diff.encode())
dm=json.loads((packet/'dependency_manifest.json').read_bytes())
available={x['module'] for x in dm['module_bindings']}
assert len(available)==86 and dm['old_compilations_allowed'] is False and dm['old_replays_allowed'] is False
spec=importlib.util.spec_from_file_location('inactive_twoincoming_parser',packet/'helpers/lean_source.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
targets=[];audits=[];bodies=[];endpoints=[]
for row in f['sources']:
    name=row['name'];raw=(cp/'draft'/(name+'.lean.txt')).read_bytes()
    assert ident(raw)['sha256']==row['source_sha256'] and len(raw)==row['source_bytes']
    module='P196.Direct196Nongrowth.'+name
    imports=parser.imports(raw.decode())
    assert all(x in available or x in ('Std','Init') for x in imports)
    clean=parser.strip(raw.decode())
    assert ['Direct196Nongrowth.'+x for x in re.findall(r'(?m)^theorem\s+([A-Za-z0-9_]+)',clean)]==row['endpoints']
    source_path='sources/'+module.replace('.','/')+'.lean'
    put(packet/source_path,raw)
    targets.append({'module':module,'source_path':source_path,**ident(raw),'imports':imports,'endpoints':row['endpoints'],'verification_status':'UNVERIFIED_NEW_SOURCE_NO_NATIVE_EXECUTION'})
    available.add(module);endpoints.extend(row['endpoints'])
    ap=cp/'draft'/(name+'.audit.lean.txt');ab=ap.read_bytes()
    assert ident(ab)['sha256']==row['audit_sha256'] and len(ab)==row['audit_bytes']
    assert parser.imports(ab.decode())==[module]
    body=''.join(line for line in ab.decode().splitlines(True) if not line.startswith('import '))
    bodies.append(body)
    audits.append({'path':ap.relative_to(root).as_posix(),**ident(ab),'body_sha256':hashlib.sha256(body.encode()).hexdigest(),'import_lines_removed':1,'nonimport_body_bytes_retained':len(body.encode())})
audit=(''.join('import '+t['module']+'\n' for t in targets)+''.join(bodies)).encode()
assert parser.imports(audit.decode())==[t['module'] for t in targets]
assert re.findall(r'(?m)^#print axioms (\S+)\s*$',parser.strip(audit.decode()))==endpoints
assert len(re.findall(r'(?m)^example\b',parser.strip(audit.decode())))==3
put(packet/'ImportedExpandedAudit.lean',audit)
dump(stage/'audit_assembly.json',{'schema':'p196-inactive-twoincoming-three-expanded-audit-v1','status':'SOURCE_ONLY_NOT_COMPILED','input_audits':audits,'combined_audit':ident(audit),'full_typed_examples':3,'qualified_axiom_prints':endpoints,'nonimport_bodies_retained_verbatim':True,'native_processes':0})
c=copy.deepcopy(original)
c.update({
    'schema':'p196-twoincoming-frozen-standalone-gate-v1',
    'status':'INACTIVE_TWO_SOURCE_THREE_ENDPOINT_SOURCE_ONLY',
    'required_source_ancestor':f['required_source_ancestor'],
    'root_review':{'approved':False,'status':'Inactive assembly only. Independent controller review, parent sequencing, root approval remain pending. Preparation/native invocations0.'},
    'new_module_count':2,'new_endpoint_count':3,'planned_native_processes':5,
    'targets':targets,
    'original_archives':json.loads((stage/'original_archives.json').read_bytes()),
    'audit':{'path':'ImportedExpandedAudit.lean',**ident(audit),'endpoints':endpoints,'statement_review':'Three complete intended types: same-original two-edge fifth-coefficient bound, full actual one-edge canonical/modular/clock/first-hit witness excluding every-width two-edge ancestry, same actual196 canonical-row fifth-coefficient bound without extra time/growth/grammar assumptions.'}
})
c['packet_files']={p.relative_to(packet).as_posix():ident(p.read_bytes()) for p in sorted(packet.rglob('*')) if p.is_file()}
assert len(c['packet_files'])==22
dump(packet/'control.json',c)
control_pin=ident((packet/'control.json').read_bytes())
workflow=common((base/'workflow.yml').read_text())
workflow=rewrite(workflow,[
    (baseline_pins['packet/control.json']['sha256'],control_pin['sha256']),
    (original['required_source_ancestor'],f['required_source_ancestor']),
    ('c["new_module_count"]==3 and c["new_endpoint_count"]==4','c["new_module_count"]==2 and c["new_endpoint_count"]==3'),
    ('Three strict builds and same-object replays with four expanded endpoint audits','Two strict builds and same-object replays with three expanded endpoint audits'),
    ('three-source four-endpoint standalone proof receipt','two-source three-endpoint standalone proof receipt')
])
yaml.safe_load(workflow)
for code in re.findall(r"python3 - <<'PY'\n(.*?)\n          PY",workflow,re.S):
    ast.parse(textwrap.dedent(code))
assert control_pin['sha256'] in workflow and f['required_source_ancestor'] in workflow
put(stage/'workflow.yml',workflow.encode())
put(stage/'pre_release/control.json',(packet/'control.json').read_bytes())
put(stage/'pre_release/workflow.yml',workflow.encode())
full_diff=controller_diff+''.join(difflib.unified_diff((base/'workflow.yml').read_text().splitlines(True),workflow.splitlines(True),fromfile='original_3_4/workflow.yml',tofile='inactive_2_3/workflow.yml'))
put(stage/'controller_full_scope_diff.patch',full_diff.encode())
protected=['toolchain','checker_commit','runtime','runtime_hydration','limits','old_compilations_allowed','old_replays_allowed','publish_to_main','canonical_verifier_or_policy_changes','original_module_count','prior_accepted_receipt_commit','prior_accepted_source_commit','original_archives']
assert all(c[k]==original[k] for k in protected)
for p in dependency_files:
    assert c['packet_files'][p]==original['packet_files'][p]
    assert (packet/p).read_bytes()==(base/'packet'/p).read_bytes()
for p,pin in baseline_pins.items():
    assert ident((base/p).read_bytes())==pin
for row in f['sources']:
    assert ident((cp/'draft'/(row['name']+'.lean.txt')).read_bytes())['sha256']==row['source_sha256']
assert all(x not in available for x in f['explicitly_excluded'])
archive_member_counts=[len(json.loads((packet/a['manifest_path']).read_bytes())['archive_members']) for a in c['original_archives']]
assert archive_member_counts==[596,40,9,32,32]
assert len([x for x in dm['module_bindings'] if x.get('trace_path')])==75
# Exact inherited snapshot path construction; no archives are extracted.
snapshot_paths={'packet/control.json'}
snapshot_paths.update('packet/'+p for p in c['packet_files'])
for a in c['original_archives']:
    snapshot_paths.add('external/original32.tar.gz' if a['kind']=='accepted32' else 'packet/'+a['archive_path'])
    manifest=json.loads((packet/a['manifest_path']).read_bytes())
    snapshot_paths.update('output/'+a['destination']+'/'+m['path'] for m in manifest['archive_members'])
for row in dm['module_bindings']:
    for kind in ['source','object']:
        snapshot_paths.add('output/'+row[kind+'_path'])
    snapshot_paths.add('output/work/new_lib/'+row['module'].replace('.','/')+'.olean')
for t in targets:
    snapshot_paths.add('output/work/new_sources/'+t['module'].replace('.','/')+'.lean')
snapshot_paths.update('output/'+p for p in ['ImportedExpandedAudit.lean','evidence/dependency-reuse.json','evidence/control.json','evidence/dependency_manifest.json'])
assert len(snapshot_paths)==825
forecast={'schema':'p196-twoincoming-inactive-snapshot-forecast-v1','status':'METADATA_PATH_FORECAST_ONLY_NO_PREPARATION','original_module_count':86,'original_source_object_entries':172,'archive_input_count':5,'archive_member_counts':archive_member_counts,'genuine_trace_count':75,'accurately_absent_trace_count':11,'expected_packet_file_count':23,'expected_preparation_snapshot_count':825,'actual_preparation_receipt':None,'prepare_only_invocations':0,'native_processes':0,'qualification':'Inherited snapshot path construction only. No archive extraction, runtime hydration, preparation invocation, compiler, checker, or inverse evaluation.'}
dump(stage/'snapshot_forecast.json',forecast)
dump(stage/'dependency_clone.json',{'schema':'p196-inactive-twoincoming-dependency-clone-v1','status':'EXACT_ORIGINAL86_METADATA_COPY_NO_PREPARATION','source_pool':'standalone_oddblock_staging/packet','original_modules':86,'original_source_object_entries':172,'real_traces':75,'absent_traces':11,'cloned_dependency_files':dependency_rows,'root_release_approved':False,'native_processes':0,'preparation_invocations':0,'remote_mutations':0,'active_prior_files_changed':False})
delta={k:{'baseline':original.get(k),'candidate':c.get(k)} for k in sorted(set(original)|set(c)) if original.get(k)!=c.get(k)}
dump(stage/'control_delta.json',{'schema':'p196-twoincoming-control-delta-v1','baseline':baseline_pins['packet/control.json'],'candidate':control_pin,'changes':delta,'protected_fields_unchanged':protected})
inventory={'schema':'p196-inactive-twoincoming-packet-inventory-v1','status':'INACTIVE_SOURCE_ONLY_NO_PREPARATION_OR_NATIVE','root_release_approved':False,'new_modules':2,'new_endpoints':3,'planned_native_processes':5,'original_modules':86,'original_source_object_entries':172,'expected_preparation_snapshots':825,'actual_preparation_receipt':None,'source_ancestor':c['required_source_ancestor'],'packet_files':[{'path':p.relative_to(root).as_posix(),'mode':'100644','type':'blob',**ident(p.read_bytes())} for p in sorted(packet.rglob('*')) if p.is_file()],'workflow':{'path':(stage/'workflow.yml').relative_to(root).as_posix(),**ident(workflow.encode()),'activated':False},'targets':targets,'audit':c['audit'],'explicitly_excluded':f['explicitly_excluded'],'native_processes_executed':0,'preparation_invocations':0,'remote_mutations':0}
dump(stage/'packet_inventory.json',inventory)
review={'schema':'p196-inactive-twoincoming-assembly-review-v1','status':'SOURCE_ASSEMBLY_ONLY_ROOT_APPROVAL_FALSE','baseline_controller_pins':baseline_pins,'gate':ident((packet/'gate.py').read_bytes()),'publisher':ident((packet/'publish_receipt.py').read_bytes()),'control':control_pin,'workflow':ident(workflow.encode()),'source_ancestor':c['required_source_ancestor'],'scope':{'modules':2,'endpoints':3,'planned_native_processes':5,'original_modules':86,'original_source_object_entries':172,'expected_preparation_snapshots':825},'targets':targets,'audit':c['audit'],'native_processes':0,'preparation_invocations':0,'pre_release_preserved':True,'protected_fields_unchanged':protected,'exact_old_dependency_files_unchanged':17,'root_release_approved':False,'workflow_activated':False,'active_prior_files_changed':False,'actual_preparation_receipt':None,'independent_controller_review_pending':True,'existing_reviews':{'source':f['mathematical_review'],'consumer':f['independent_consumer_review']},'outstanding_parent_controls':['Current selective-run outcome and sequencing remain with root.','Independent controller review and root release remain pending.','No preparation/native invocation is authorized by this assembly.']}
dump(stage/'assembly_review.json',review)
dump(stage/'readiness.json',{'schema':'p196-twoincoming-inactive-readiness-v1','status':'READY_FOR_INDEPENDENT_CONTROLLER_REVIEW_ONLY','source_ancestor':c['required_source_ancestor'],'control':control_pin,'workflow':ident(workflow.encode()),'packet_inventory':ident((stage/'packet_inventory.json').read_bytes()),'assembly_review':ident((stage/'assembly_review.json').read_bytes()),'controller_scope_diff':ident((stage/'controller_scope_diff.patch').read_bytes()),'controller_full_scope_diff':ident((stage/'controller_full_scope_diff.patch').read_bytes()),'control_delta':ident((stage/'control_delta.json').read_bytes()),'audit_assembly':ident((stage/'audit_assembly.json').read_bytes()),'source_hashes':[t['sha256'] for t in targets],'audit':ident(audit),'root_release_approved':False,'workflow_activated':False,'preparation_invocations':0,'actual_preparation_receipt':None,'native_processes':0,'remote_mutations':0,'snapshot_count_is_forecast_only':True,'prior_active_packets_changed':False})
print(json.dumps({'control':control_pin,'gate':review['gate'],'publisher':review['publisher'],'workflow':review['workflow'],'packet_files':len(inventory['packet_files']),'audit':ident(audit),'forecast_snapshots':825,'native_processes':0,'preparation_invocations':0}))
