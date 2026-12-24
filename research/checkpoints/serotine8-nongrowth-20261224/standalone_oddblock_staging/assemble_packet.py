from pathlib import Path
import ast,copy,difflib,hashlib,importlib.util,json,re,sys,textwrap,yaml
sys.dont_write_bytecode=True
root=Path('/workspace/scratch/30fd3ccf47f1/p196-research8')
cp=root/'research/checkpoints/serotine8-nongrowth-20261224'
base=cp/'standalone_original1110_staging';stage=cp/'standalone_oddblock_staging';packet=stage/'packet'
def ident(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(p,b):
 assert not p.exists(),str(p)
 p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def dump(p,v):put(p,(json.dumps(v,sort_keys=True,indent=2)+'\n').encode())
assert ident((packet/'dependency_manifest.json').read_bytes())['sha256']=='7ec48dcbd213170aaec3ab51a45b753d6109c02b07065911e10929a739e1204d'
dm=json.loads((packet/'dependency_manifest.json').read_bytes());available={x['module'] for x in dm['module_bindings']};assert len(available)==86
spec=importlib.util.spec_from_file_location('oddblock_parser',packet/'helpers/lean_source.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
names=['NongrowthOddBlockModFour','Original1110ImageOddBlock','Original1110OddBlockWitness']
hashes=['e194a3d84eae6216cf4fe33ce306c1a45c868d516167d00f9f2cd958f19cb841','75e5ccc02995b1af5db2fd5846a1b204dbcc7ccde91516695bee0165e12ecbbc','4e88bd98e0efa50c4716ced074d350633aef2d27106f30f172f4f82661d34fcf']
eps=[['Direct196Nongrowth.first_odd_nongrowth_ports','Direct196Nongrowth.nongrowth_central_odd_block_mod_four'],['Direct196Nongrowth.actual196_original1110_central_odd_block_mod_four'],['Direct196Nongrowth.original1110_central22_nonimage_witness']]
targets=[]
for name,sha,ends in zip(names,hashes,eps):
 raw=(cp/'draft'/(name+'.lean.txt')).read_bytes();assert ident(raw)['sha256']==sha
 module='P196.Direct196Nongrowth.'+name;imports=parser.imports(raw.decode());assert all(x in available or x in ('Std','Init') for x in imports)
 path='sources/'+module.replace('.','/')+'.lean';put(packet/path,raw)
 targets.append({'module':module,'source_path':path,**ident(raw),'imports':imports,'endpoints':ends,'verification_status':'UNVERIFIED_NEW_SOURCE_PENDING_NATIVE_GATE'});available.add(module)
audit=(cp/'draft/OddBlockExpanded.audit.lean.txt').read_bytes();assert ident(audit)['sha256']=='c6734f1d81ffa2802995f86e499be862b54f1396f0b64cc9e1ba21d29e904eba'
all_eps=sum(eps,[])
assert parser.imports(audit.decode())==[t['module'] for t in targets]
assert re.findall(r'(?m)^#print axioms (\S+)$',audit.decode())==all_eps
assert len(re.findall(r'(?m)^example\b',audit.decode()))==4
put(packet/'ImportedExpandedAudit.lean',audit)
original=json.loads((base/'packet/control.json').read_bytes());c=copy.deepcopy(original)
c.update({'schema':'p196-oddblock-frozen-standalone-gate-v1','status':'FROZEN_THREE_SOURCE_FOUR_ENDPOINT_NATIVE_PENDING',
'new_module_count':3,'new_endpoint_count':4,'planned_native_processes':7,'original_module_count':86,
'required_source_ancestor':'6d7a34dc97ec7081c01abb2371893c2331b66d21',
'prior_accepted_receipt_commit':'8dd9619bff4f26bb273cb1f21f0467f6acc1c51a','prior_accepted_source_commit':'8f5f0c315dba1027c583ba2cec0045900be6955a',
'root_review':{'approved':False,'status':'Three source proofs and four full intended types assembled; exact controller, original86 preparation and independent release review remain required. Native acceptance pending.'},
'targets':targets,'original_archives':json.loads((stage/'original_archives.json').read_bytes()),
'audit':{'path':'ImportedExpandedAudit.lean',**ident(audit),'endpoints':all_eps,'statement_review':'Complete first-odd port tuple, central odd/non9 mod-four obstruction, exact arbitrary-clock actual196 consumer, and literal canonical/modular/first-hit/nonimage witness.'}})
c['packet_files']={p.relative_to(packet).as_posix():ident(p.read_bytes()) for p in sorted(packet.rglob('*')) if p.is_file()}
assert len(c['packet_files'])==23
dump(packet/'control.json',c);control_pin=ident((packet/'control.json').read_bytes())
workflow=(base/'workflow.yml').read_text()
changes=[
('research-serotine8-original1110','research-serotine8-oddblock'),
('standalone_original1110_staging','standalone_oddblock_staging'),('Direct196Original1110','Direct196OddBlock'),
('4b24d52daeb849b13b9f59b2b01487db27add128ee627d0eb6b38d683a98034f',control_pin['sha256']),
('f317a3b923687cdd387ce9b8178ea5de933eaf86','6d7a34dc97ec7081c01abb2371893c2331b66d21'),
('c["new_module_count"]==4 and c["new_endpoint_count"]==6 and c["original_module_count"]==82','c["new_module_count"]==3 and c["new_endpoint_count"]==4 and c["original_module_count"]==86'),
('r8-original1110-','r8-oddblock-'),
('Four strict builds and same-object replays with six expanded endpoint audits','Three strict builds and same-object replays with four expanded endpoint audits'),
('Preserve original1110 four-source six-endpoint standalone proof receipt','Preserve oddblock three-source four-endpoint standalone proof receipt'),
('serotine8-original1110-','serotine8-oddblock-')]
for a,b in changes:
 assert a in workflow,a
 workflow=workflow.replace(a,b)
yaml.safe_load(workflow)
for code in re.findall(r"python3 - <<'PY'\n(.*?)\n          PY",workflow,re.S):ast.parse(textwrap.dedent(code))
for n in ['gate.py','publish_receipt.py']:ast.parse((packet/n).read_text())
put(stage/'workflow.yml',workflow.encode())
put(stage/'pre_release/control.json',(packet/'control.json').read_bytes());put(stage/'pre_release/workflow.yml',workflow.encode())
diff=''
for n in ['packet/gate.py','packet/publish_receipt.py','workflow.yml']:
 diff+=''.join(difflib.unified_diff((base/n).read_text().splitlines(True),(stage/n).read_text().splitlines(True),fromfile='accepted_original1110/'+n,tofile='prepared_oddblock/'+n))
(stage/'controller_scope_diff.patch').write_text(diff)
protected=['toolchain','checker_commit','runtime','runtime_hydration','limits','old_compilations_allowed','old_replays_allowed','publish_to_main','canonical_verifier_or_policy_changes']
assert all(c[k]==original[k] for k in protected)
inventory={'schema':'p196-oddblock-preapproval-packet-inventory-v1','status':'SOURCE_PACKET_ASSEMBLED_NATIVE_PENDING','root_release_approved':False,
'new_modules':3,'new_endpoints':4,'planned_native_processes':7,'original_modules':86,'source_ancestor':c['required_source_ancestor'],
'packet_files':[{'path':p.relative_to(root).as_posix(),'mode':'100644','type':'blob',**ident(p.read_bytes())} for p in sorted(packet.rglob('*')) if p.is_file()],
'workflow':{'path':(stage/'workflow.yml').relative_to(root).as_posix(),**ident(workflow.encode())},'targets':targets,'audit':c['audit'],
'excluded_unverified_modules':['Incoming1110HighOddComponentControl','InternalEighteenNineControl'],
'runtime_helpers_limits_axioms_original':True,'original86_pool_unchanged':True,'native_processes_executed':0,'remote_mutations':0}
dump(stage/'packet_inventory.json',inventory)
review={'status':'ASSEMBLED_SOURCE_ONLY_ROOT_APPROVAL_FALSE','gate':ident((packet/'gate.py').read_bytes()),'publisher':ident((packet/'publish_receipt.py').read_bytes()),
'control':control_pin,'workflow':ident(workflow.encode()),'source_ancestor':c['required_source_ancestor'],
'scope':{'modules':3,'endpoints':4,'planned_native_processes':7,'original_modules':86,'original_source_object_entries':172},
'targets':targets,'audit':c['audit'],'native_processes':0,'pre_release_preserved':True,'protected_fields_unchanged':protected}
dump(stage/'assembly_review.json',review)
print(json.dumps({'control':control_pin,'gate':review['gate'],'publisher':review['publisher'],'workflow':review['workflow'],'packet_files':len(inventory['packet_files']),'audit':ident(audit),'native_processes':0}))
