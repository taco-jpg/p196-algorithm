#!/usr/bin/env python3
"""Inactive data assembly only; no gate or proof invocation."""
from pathlib import Path
import ast,copy,difflib,hashlib,importlib.util,json,re,sys,textwrap,yaml
sys.dont_write_bytecode=True
root=Path('/workspace/scratch/30fd3ccf47f1/p196-research8')
cp=root/'research/checkpoints/serotine8-nongrowth-20261224'
base=cp/'standalone_oddblock_staging';stage=cp/'standalone_oddcount_staging';packet=stage/'packet'
def ident(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(p,b):
 assert not p.exists(),str(p)
 p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def dump(p,v):put(p,(json.dumps(v,sort_keys=True,indent=2)+'\n').encode())
f=json.loads((stage/'freeze_inputs.json').read_bytes())
assert f['root_release_approved'] is False and f['preparation_invocations']==0
assert len(f['sources'])==3 and sum(len(x['endpoints']) for x in f['sources'])==4
assert ident((packet/'dependency_manifest.json').read_bytes())['sha256']=='7ec48dcbd213170aaec3ab51a45b753d6109c02b07065911e10929a739e1204d'
assert ident((stage/'original_archives.json').read_bytes())['sha256']=='d0ee59784a5a99bca4d32c6ad48cd8a8a77f98edf35285df08240dcbdade3e66'
dm=json.loads((packet/'dependency_manifest.json').read_bytes())
available={x['module'] for x in dm['module_bindings']};assert len(available)==86
spec=importlib.util.spec_from_file_location('inactive_oddcount_parser',packet/'helpers/lean_source.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
targets=[];audits=[];bodies=[];endpoints=[]
for row in f['sources']:
 name=row['name'];raw=(cp/'draft'/(name+'.lean.txt')).read_bytes()
 assert ident(raw)['sha256']==row['source_sha256'] and len(raw)==row['source_bytes']
 module='P196.Direct196Nongrowth.'+name;imports=parser.imports(raw.decode())
 assert all(x in available or x in ('Std','Init') for x in imports)
 source_path='sources/'+module.replace('.','/')+'.lean';put(packet/source_path,raw)
 targets.append({'module':module,'source_path':source_path,**ident(raw),'imports':imports,'endpoints':row['endpoints'],'verification_status':'UNVERIFIED_NEW_SOURCE_NO_NATIVE_EXECUTION'})
 available.add(module);endpoints.extend(row['endpoints'])
 audit_path=cp/'draft'/(name+'.audit.lean.txt');ab=audit_path.read_bytes()
 assert ident(ab)['sha256']==row['audit_sha256'] and len(ab)==row['audit_bytes']
 assert parser.imports(ab.decode())==[module]
 body=''.join(line for line in ab.decode().splitlines(True) if not line.startswith('import '))
 bodies.append(body);audits.append({'path':audit_path.relative_to(root).as_posix(),**ident(ab),'body_sha256':hashlib.sha256(body.encode()).hexdigest(),'import_lines_removed':1,'nonimport_body_bytes_retained':len(body.encode())})
audit=(''.join('import '+t['module']+'\n' for t in targets)+''.join(bodies)).encode()
assert parser.imports(audit.decode())==[t['module'] for t in targets]
assert re.findall(r'(?m)^#print axioms (\S+)\s*$',parser.strip(audit.decode()))==endpoints
assert len(re.findall(r'(?m)^example\b',parser.strip(audit.decode())))==4
put(packet/'ImportedExpandedAudit.lean',audit)
dump(stage/'audit_assembly.json',{'schema':'p196-inactive-oddcount-four-expanded-audit-v1','status':'SOURCE_ONLY_NOT_COMPILED','input_audits':audits,'combined_audit':ident(audit),'full_typed_examples':4,'qualified_axiom_prints':endpoints,'nonimport_bodies_retained_verbatim':True,'native_processes':0})
original=json.loads((base/'packet/control.json').read_bytes());c=copy.deepcopy(original)
c.update({'schema':'p196-oddcount-frozen-standalone-gate-v1','status':'INACTIVE_THREE_SOURCE_FOUR_ENDPOINT_SOURCE_ONLY',
'required_source_ancestor':f['required_source_ancestor'],
'root_review':{'approved':False,'status':'Inactive source/controller assembly only. No new preparation or native execution. Prior-cohort outcome, independent controller review and parent release are separate.'},
'targets':targets,'original_archives':json.loads((stage/'original_archives.json').read_bytes()),
'audit':{'path':'ImportedExpandedAudit.lean',**ident(audit),'endpoints':endpoints,'statement_review':'Four complete types: physical odd-prefix cut parity, even-width nongrowth half-count parity, same-clock actual196 original1110 consumer, and full width26 noncontiguous canonical/modular/clock/trace/first-hit/nonimage witness.'}})
c['packet_files']={p.relative_to(packet).as_posix():ident(p.read_bytes()) for p in sorted(packet.rglob('*')) if p.is_file()}
assert len(c['packet_files'])==23
dump(packet/'control.json',c);control_pin=ident((packet/'control.json').read_bytes())
workflow=(base/'workflow.yml').read_text().replace('oddblock','oddcount').replace('Direct196OddBlock','Direct196OddCount')
workflow=workflow.replace(ident((base/'packet/control.json').read_bytes())['sha256'],control_pin['sha256'])
workflow=workflow.replace(original['required_source_ancestor'],f['required_source_ancestor'])
assert control_pin['sha256'] in workflow and f['required_source_ancestor'] in workflow
yaml.safe_load(workflow)
for code in re.findall(r"python3 - <<'PY'\n(.*?)\n          PY",workflow,re.S):ast.parse(textwrap.dedent(code))
for n in ['gate.py','publish_receipt.py']:ast.parse((packet/n).read_text())
put(stage/'workflow.yml',workflow.encode())
put(stage/'pre_release/control.json',(packet/'control.json').read_bytes())
put(stage/'pre_release/workflow.yml',workflow.encode())
diff=''
for n in ['packet/gate.py','packet/publish_receipt.py','workflow.yml']:
 diff+=''.join(difflib.unified_diff((base/n).read_text().splitlines(True),(stage/n).read_text().splitlines(True),fromfile='frozen_oddblock/'+n,tofile='inactive_oddcount/'+n))
put(stage/'controller_full_scope_diff.patch',diff.encode())
protected=['toolchain','checker_commit','runtime','runtime_hydration','limits','old_compilations_allowed','old_replays_allowed','publish_to_main','canonical_verifier_or_policy_changes','original_module_count','new_module_count','new_endpoint_count','planned_native_processes','prior_accepted_receipt_commit','prior_accepted_source_commit','original_archives']
assert all(c[k]==original[k] for k in protected)
dependency_files=[p for p in c['packet_files'] if p.startswith(('bundles/','helpers/','manifests/')) or p=='dependency_manifest.json']
assert len(dependency_files)==17
for p in dependency_files:assert c['packet_files'][p]==original['packet_files'][p]
assert (packet/'gate.py').read_text()==(base/'packet/gate.py').read_text().replace('oddblock','oddcount')
assert (packet/'publish_receipt.py').read_text()==(base/'packet/publish_receipt.py').read_text().replace('oddblock','oddcount').replace('Direct196OddBlock','Direct196OddCount')
forecast=json.loads((stage/'snapshot_forecast.json').read_bytes())
assert forecast['expected_preparation_snapshot_count']==827 and forecast['actual_preparation_receipt'] is None
inventory={'schema':'p196-inactive-oddcount-packet-inventory-v1','status':'INACTIVE_SOURCE_ONLY_NO_PREPARATION_OR_NATIVE','root_release_approved':False,'new_modules':3,'new_endpoints':4,'planned_native_processes':7,'original_modules':86,'original_source_object_entries':172,'expected_preparation_snapshots':827,'actual_preparation_receipt':None,'source_ancestor':c['required_source_ancestor'],'packet_files':[{'path':p.relative_to(root).as_posix(),'mode':'100644','type':'blob',**ident(p.read_bytes())} for p in sorted(packet.rglob('*')) if p.is_file()],'workflow':{'path':(stage/'workflow.yml').relative_to(root).as_posix(),**ident(workflow.encode()),'activated':False},'targets':targets,'audit':c['audit'],'excluded_prior_pending_modules':['NongrowthOddBlockModFour','Original1110ImageOddBlock','Original1110OddBlockWitness'],'native_processes_executed':0,'preparation_invocations':0,'remote_mutations':0}
dump(stage/'packet_inventory.json',inventory)
review={'schema':'p196-inactive-oddcount-assembly-review-v1','status':'SOURCE_ASSEMBLY_ONLY_ROOT_APPROVAL_FALSE','gate':ident((packet/'gate.py').read_bytes()),'publisher':ident((packet/'publish_receipt.py').read_bytes()),'control':control_pin,'workflow':ident(workflow.encode()),'source_ancestor':c['required_source_ancestor'],'scope':{'modules':3,'endpoints':4,'planned_native_processes':7,'original_modules':86,'original_source_object_entries':172,'expected_preparation_snapshots':827},'targets':targets,'audit':c['audit'],'native_processes':0,'preparation_invocations':0,'pre_release_preserved':True,'protected_fields_unchanged':protected,'exact_old_dependency_files_unchanged':17,'root_release_approved':False,'workflow_activated':False,'active_prior_files_changed':False,'actual_preparation_receipt':None,'outstanding_parent_controls':['Prior-cohort terminal outcome must be handled before any new route.','Independent controller review and parent release remain pending.','No new preparation or native invocation has been authorized or performed.']}
dump(stage/'assembly_review.json',review)
print(json.dumps({'control':control_pin,'gate':review['gate'],'publisher':review['publisher'],'workflow':review['workflow'],'packet_files':len(inventory['packet_files']),'audit':ident(audit),'native_processes':0,'preparation_invocations':0}))

