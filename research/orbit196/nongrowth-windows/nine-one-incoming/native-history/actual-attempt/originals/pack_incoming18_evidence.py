from pathlib import Path
import base64,hashlib,json
B=Path('/workspace/scratch/p196-manager365-native-recovery')
roots=['incoming18-native','incoming18-recording-repair-native']
def ident(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
files=[];bodies={};excluded=[]
for name in roots:
 for p in sorted((B/name).rglob('*')):
  if not p.is_file():continue
  rel=str(p.relative_to(B));b=p.read_bytes();d=ident(b)
  if '/objects/P196/Foundations/' in rel:
   excluded.append(dict(path=rel,**d,reason='Accepted existing Foundation object, exact copy-only context held in original plan; not recompiled or replayed.'));continue
  enc='base64' if p.suffix in ['.olean','.ilean'] else 'utf-8'
  key=d['git_blob'];entry=dict(path=rel,**d,encoding=enc)
  files.append(entry)
  val=base64.b64encode(b).decode() if enc=='base64' else b.decode()
  if key in bodies:assert bodies[key]['encoding']==enc and bodies[key]['content']==val
  else:bodies[key]=dict(**d,encoding=enc,content=val)
p=Path(__file__);b=p.read_bytes();d=ident(b);files.append(dict(path=p.name,**d,encoding='utf-8'));bodies[d['git_blob']]=dict(**d,encoding='utf-8',content=b.decode())
result=json.loads((B/roots[1]/'NATIVE_RESULT.json').read_text());assert result['status']=='PASS' and result['native_calls']==3 and all(r['observed_axioms']==[] for r in result['results'])
first=B/roots[0]/'objects/P196/Direct196Nongrowth/RelaxedNinePrefixOneIncomingWitness.olean'
second=B/roots[1]/'objects/P196/Direct196Nongrowth/RelaxedNinePrefixOneIncomingWitness.olean'
packet=dict(schema='p196-manager365-incoming18-complete-native-custody-v1',P196='UNDECIDED',root_owner=365,source_author=179,status='REPAIRED_RECORDER_NATIVE_THREE_PASS_PENDING_INDEPENDENT_CUSTODY_REVIEW',source='0432472794dde11f3fff61182f8777806be25481',full_audit='b261ffe4998bdbfae2a70c7d2e07e88b58334e5e',original_recording_failure='7a2fe5e08e330ce99220dc11bd4bdfd9f9107304',original_compiler_exit_and_elapsed_unrecorded=True,prior_conservative_active_charge_seconds=180,prior_conservative_cleanup_charge_seconds=5,repaired_active_seconds=result['active_seconds'],repaired_cleanup_seconds=result['cleanup_seconds'],actual_native_calls=4,original_native_calls=1,repaired_native_calls=3,selected_source_edits=0,selected_audit_edits=0,full_public_endpoints=2,primary_arities=[0,0],observed_axioms=[],accepted_support_builds=0,accepted_support_replays=0,old_witness_reproofs=0,whole_branch_closures=0,original_and_repaired_module_olean_equal=first.read_bytes()==second.read_bytes(),files=files,bodies=bodies,excluded_accepted_binary_copies=excluded,result=ident((B/roots[1]/'NATIVE_RESULT.json').read_bytes()),full_types_and_actual_logs_retained=True,member_count=len(files),unique_body_count=len(bodies))
out=B/'INCOMING18_NATIVE_EVIDENCE.json';assert not out.exists();out.write_text(json.dumps(packet,indent=2)+'\n')
print(json.dumps(dict(packet=dict(path=str(out),**ident(out.read_bytes())),members=len(files),unique_bodies=len(bodies),repaired_result=packet['result'],module_olean_equal=packet['original_and_repaired_module_olean_equal'],status=result['status'],native_calls=4,repaired_active_seconds=result['active_seconds'],repaired_cleanup_seconds=result['cleanup_seconds'],retained_products=result['retained_products'])),flush=True)
