from pathlib import Path
import hashlib,json,re
D=Path('/tmp/p196_r77_length4/gate_held');B=Path('/tmp/p196_r77_dfs16/gate_v2')
TARGET='P196.K1WindowRetention.LengthTransport';LOADED='P196.K1WindowRetention.LoadedTables'
CHECKPOINT='ddc6c77fcec175b8dc3ca8c49c32a204e5c61c8c';PREFIX='research/checkpoints/serotine88-k1-source/length-transport/'
def meta(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(n,v):(D/n).write_text(json.dumps(v,indent=2)+'\n')
def norm(s):return re.sub(r'\s+','',s)
def imports(p):return re.findall(r'^import (\S+)\s*$',p.read_text(),re.M)
binding=json.loads((D/'source/SOURCE_BINDING.json').read_text())
src=(D/'source/LengthTransport.lean.txt').read_text();aud=(D/'source/LengthTransportImportedAudit.lean.txt').read_text()
examples=re.split(r'^example\b',aud,flags=re.M)[1:];selected=binding['selected_endpoints'];assert len(examples)==len(selected)==4
entries=[]
for expected,example in zip(selected,examples):
 endpoint=expected['name'];short=endpoint.rsplit('.',1)[1]
 match=re.search(r'^theorem '+re.escape(short)+r'\b',src,re.M);assert match
 producer=src[match.end():].split(':=',1)[0].strip();audit_type,body=example.split(':=',1)
 assert norm(producer)==norm(audit_type)==norm(expected['complete_type'])
 body=body.split('#print axioms',1)[0];assert endpoint in body
 names=[];groups=[];remaining=producer.lstrip()
 while remaining and remaining[0] in '({[':
  opener=remaining[0];closer={'(':')','{':'}','[':']'}[opener];stack=[];end=None
  for i,ch in enumerate(remaining):
   if ch in '({[':stack.append(ch)
   elif ch in ')}]':
    assert stack and {'(':')','{':'}','[':']'}[stack.pop()]==ch
    if not stack:end=i+1;break
  assert end is not None
  group=remaining[:end];group_names=group[1:-1].split(':',1)[0].split()
  names.extend(group_names);groups.append({'syntax':group,'names':group_names,'implicit':opener!='('});remaining=remaining[end:].lstrip()
 assert remaining.startswith(':')
 named=re.findall(r'\((\w+)\s*:=\s*(\w+)\)',body)
 assert named==[(n,n) for n in names]
 assert re.findall(r'P196\.K1WindowRetention\.LengthTransport\.\w+',body)==[endpoint]
 entries.append({'endpoint':endpoint,'complete_type':expected['complete_type'],'producer_contract':producer,'audit_contract':audit_type.strip(),
  'full_contract_whitespace_sha256':hashlib.sha256(norm(producer).encode()).hexdigest(),'binder_groups':groups,
  'parameter_order':names,'actual_named_arguments':[list(x) for x in named],
  'producer_audit_binding_equal_modulo_whitespace':True,'all_outer_parameters_explicitly_applied':True})
endpoints=[v['endpoint'] for v in entries]
assert re.findall(r'^#print axioms (\S+)\s*$',aud,re.M)==endpoints
ledger={'schema':'p196.lengthtransport4.exact-contract-ledger.v1','status':'SOURCE_ONLY_DERIVED_CONTRACTS_NO_NATIVE',
 'module':TARGET,'producer':meta(D/'source/LengthTransport.lean.txt'),'audit':meta(D/'source/LengthTransportImportedAudit.lean.txt'),
 'historical_source_binding':meta(D/'source/SOURCE_BINDING.json'),'reused_independent_review':meta(D/'provenance/INDEPENDENT_REVIEW.md'),
 'source_checkpoint':CHECKPOINT,'endpoint_count':4,'entries':entries,'native_invocations':0,
 'scope':'Text extraction and exact whitespace comparison only; the existing independent source review is reused without redoing its mathematical analysis.'}
write('source/contracts.json',ledger)
old=json.loads((B/'input_plan.json').read_text());source=meta(D/'source/LengthTransport.lean.txt');audit=meta(D/'source/LengthTransportImportedAudit.lean.txt')
loaded=meta(D/'pending/LoadedTables.lean.txt');loaded_audit=meta(D/'pending/LoadedTablesImportedAudit.lean.txt')
loaded_endpoints=re.findall(r'^#print axioms (\S+)\s*$',(D/'pending/LoadedTablesImportedAudit.lean.txt').read_text(),re.M);assert len(loaded_endpoints)==11
pending={'module':LOADED,'status':'UNACCEPTED_PENDING_ORIGINAL_LOADEDTABLES11_INTAKE',
 'source':'sources/'+LOADED.replace('.','/')+'.lean','object':'lib/'+LOADED.replace('.','/')+'.olean',
 'source_file':'pending/LoadedTables.lean.txt','source_sha256':loaded['sha256'],'source_bytes':loaded['bytes'],'source_git_blob':loaded['git_blob'],
 'imports':imports(D/'pending/LoadedTables.lean.txt'),'historical_source_only_audit_file':'pending/LoadedTablesImportedAudit.lean.txt',
 'historical_source_only_audit':loaded_audit,'required_full_audit_endpoints':loaded_endpoints,
 'accepted':False,'object_sha256':None,'object_bytes':None,'object_transport_binding':None,'source_transport_binding':None,
 'acceptance_intake_file':None,'acceptance_intake_sha256':None,'acceptance_checkpoint':None,
 'strict_compile_receipt':None,'same_object_replay_receipt':None,'full11_type_axiom_audit_receipt':None,
 'raw_receipt_log_transports':None,'independent_acceptance_intake_review':None}
target={'module':TARGET,'source':'sources/'+TARGET.replace('.','/')+'.lean','object':'lib/'+TARGET.replace('.','/')+'.olean',
 'source_file':'source/LengthTransport.lean.txt','source_sha256':source['sha256'],'source_bytes':source['bytes'],'source_git_blob':source['git_blob'],
 'audit_file':'source/LengthTransportImportedAudit.lean.txt','audit_sha256':audit['sha256'],'audit_bytes':audit['bytes'],'audit_git_blob':audit['git_blob'],
 'contracts_file':'source/contracts.json','contracts_sha256':meta(D/'source/contracts.json')['sha256'],'imports':imports(D/'source/LengthTransport.lean.txt'),
 'endpoints':endpoints,'endpoint_count':4,'source_checkpoint':CHECKPOINT,'source_checkpoint_path':PREFIX+'LengthTransport.lean.txt',
 'audit_checkpoint_path':PREFIX+'LengthTransportImportedAudit.lean.txt','status':'UNCOMPILED',
 'object_sha256':None,'object_bytes':None,'acceptance_receipt':None}
files={str(f.relative_to(D)):meta(f) for folder in ['source','provenance','pending'] for f in sorted((D/folder).iterdir()) if f.is_file()}
allrec=old['accepted_modules']|{LOADED:pending,TARGET:target};seen=set();active=set()
def visit(name):
 if not name.startswith('P196.') or name in seen:return
 assert name in allrec and name not in active,name
 active.add(name)
 for dep in allrec[name]['imports']:visit(dep)
 active.remove(name);seen.add(name)
visit(TARGET);assert len(seen)==8 and seen==set(allrec)
plan={'schema':'p196.lengthtransport4.held-source-plan.v1','repository':'taco-jpg/p196-algorithm',
 'status':'HELD_AWAITING_GENUINE_LOADEDTABLES11_ACCEPTANCE','target_order':[TARGET],'targets':{TARGET:target},
 'accepted_modules':old['accepted_modules'],'accepted_module_count':6,'required_accepted_module_count':7,
 'pending_dependencies':[LOADED],'pending_modules':{LOADED:pending},'loaded_acceptance_intake':None,'loaded_transport':None,
 'input_bindings_complete':False,'closure_node_count':8,'project_closure':sorted(seen),'new_endpoint_count':4,
 'source_audit_metadata_files':files,'transport':old['transport'],'norm_qualification':old['norm_qualification'],
 'reused_independent_source_review':{'file':'provenance/INDEPENDENT_REVIEW.md',**meta(D/'provenance/INDEPENDENT_REVIEW.md'),'checkpoint':CHECKPOINT,
 'repository_path':PREFIX+'INDEPENDENT_REVIEW.md','status':'PASS_SOURCE_ONLY_NOT_KERNEL_ACCEPTANCE','new_mathematical_review_performed':False},
 'historical_binding_qualification':'Original SOURCE_BINDING.json is byte-preserved. Its old queued-review status is superseded only by the separately pinned existing independent review; LoadedTables remains unaccepted.',
 'accepted_dependency_compilations':0,'accepted_dependency_replays':0,'new_target_native_stages':3,
 'native_invocations':0,'workflow_activation':False,'p196_resolution_claim':False}
write('input_plan.json',plan)
print(json.dumps({'plan':meta(D/'input_plan.json'),'contracts':meta(D/'source/contracts.json'),'source':source,'audit':audit,'accepted':6,'pending':1,'closure':8,'named_arguments':sum(len(e['parameter_order']) for e in entries)},indent=2))
