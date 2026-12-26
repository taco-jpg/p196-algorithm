from pathlib import Path
import json,hashlib,re,shutil
R=Path('/home/agent/root_eight18_proof_repair1_source');O=R/'packet';B=Path('/home/agent/uniform_eight18_gate_0001/packet');F=Path('/home/agent/uniform_eight18_failure_custody_0001/packet');C=[]
def ck(n,v):
 C.append({'name':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
def sp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(n,v):
 p=O/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
def cp(src,n):
 p=O/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(src.read_bytes())
def j(p):return json.loads(p.read_text())
O.mkdir(exist_ok=True)
src=(R/'OuterElevenTenEightFourNineEighteen.lean.txt').read_bytes();old=(R/'ORIGINAL_SOURCE.lean.txt').read_bytes();audit=(R/'ImportedAudit.lean.txt').read_bytes();d=j(R/'PROOF_DELTA.json');pins=j(B/'gate_pins.json');t=pins['targets'][0]
ck('frozen exact repair source',sp(src)==d['source'] and len(src)==29824 and sp(src)['sha256']=='7a96feb3ea46ea6ef4126844148af058d49dfbb087b16f26dc44a1a0594e6191')
ck('original compiled source and audit exact',old==(B/t['source_file']).read_bytes() and audit==(B/t['audit_file']).read_bytes() and sp(old)==d['original'] and sp(audit)==d['audit'])
x=old.decode()
for g in d['exact_groups']:
 ck('exact unique repair span '+g['name'],x.count(g['before'])==1);x=x.replace(g['before'],g['after'],1)
ck('complete repair forward',x.encode()==src)
for g in reversed(d['exact_groups']):
 ck('exact unique inverse '+g['name'],x.count(g['after'])==1);x=x.replace(g['after'],g['before'],1)
ck('complete inverse',x.encode()==old)
decl=lambda s:re.findall(r'(?ms)^(?:private )?(?:theorem|def|structure)\s+\w+.*?(?= :=| where)',s)
ck('all declaration headers identical',decl(src.decode())==decl(old.decode()))
name=t['endpoints'][0].rsplit('.',1)[1];suffix=lambda s:s.split('theorem '+name,1)[1]
ck('complete public suffix unchanged',suffix(src.decode())==suffix(old.decode()))
literal=suffix(src.decode()).split(' := by',1)[0];al=audit.decode().split('\nexample',1)[1].split(' :=',1)[0]
ck('exact full original17/14 literal type',literal==al==j(B/'eight18_source/PUBLIC_TYPES.json')['literal_full_type'])
ck('no proof placeholders',not re.search(r'\b(?:sorry|admit|native_decide)\b',src.decode()+audit.decode()))
for f in (B/'eight18_source').rglob('*'):
 if f.is_file():
  n=str(f.relative_to(B/'eight18_source'));cp(f,'original_source_packet/'+n);ck('original source packet exact '+n,(O/'original_source_packet'/n).read_bytes()==f.read_bytes())
cp(R/'OuterElevenTenEightFourNineEighteen.lean.txt','draft/OuterElevenTenEightFourNineEighteen.lean.txt');cp(R/'ImportedAudit.lean.txt','draft/ImportedAudit.lean.txt');cp(R/'PROOF_DELTA.json','PROOF_DELTA.json');cp(Path('/home/agent/root_build_eight18_proof_repair.py'),'authoring/build_repair.py');cp(Path(__file__),'authoring/freeze_packet.py')
for n in ['PUBLIC_TYPES.json','EXACT_SOURCE_CLOSURE.json','ACCEPTED_INPUTS43.json','ADMISSION_BINDING.json','ENDPOINTS.json','API_BINDINGS.json']:
 cp(B/'eight18_source'/n,n)
cp(B/pins['source_authorities'][t['module']]['file'],'original_review/INDEPENDENT_SOURCE_REVIEW.json')
for n in ['OUTCOME.json','INDEPENDENT_ACTUAL_REVIEW.json']:
 cp(F/n,'original_failure/'+n)
for n in ['OuterElevenTenEightFourNineEighteen.compile.log','run.json']:
 cp(F/'original/r64-eight18-native/evidence'/n,'original_failure/'+n)
failure=j(F/'OUTCOME.json');ck('actual original failed and recovery rejected',failure['original']['run_id']==51878673235 and failure['compile_returncode']==1 and failure['error_lines']==[83,426,444,461] and failure['error_entries']==11 and failure['object'] is None and failure['recovered_endpoint_sorryAx_rejected'] is True and failure['theorem_acceptance'] is False)
binding={'schema':1,'source_parent':'58d0cd75f06bf77ca096e9b595e33e278b7157c8','source_parent_tree':'25217daf7df7d11ca3c8b61a1bdbad08af423895','original_failed_head':'ff6f283d306c7d9238b07f48b8d02eb3476851ba','original_failure_root':'research/checkpoints/f86-eight18-native-20261225/actual_51878673235_1','complete_failure_readback':'177d06d45d538d826912ce9e7ad574e5398c182e','failure_body_count':33,'failure_full_checks':17200,'original_source_commit':'f5f690dde616a2e0e3c5c79eab2193ff7b2961ac','original_source_review_commit':'f88f264c48c263729040577126fa49077c311ed5','accepted_input_count':43,'pending_input_count':0,'accepted49_original':'d7493b9d9a69416f562034db819e02e266ce8e36','original_scope':pins['new_scope'],'source':sp(src),'audit':sp(audit),'source_author':'root64','independent_source_review':'PENDING_GENUINE_CAP_FINAL_CANDIDATE_REVIEW','source_native_acceptance':None}
write('AUTHORITY_BINDINGS.json',binding)
write('SOURCE_REUSE.json',{'schema':1,'mathematical_origin':'The complete original Eight18 source and its prior genuine review are preserved. Only four proof-body spans in two private lemmas changed, directly addressing the authenticated original diagnostics.','private_proofs_changed':['a9_cases','future_seven_impossible'],'declaration_headers_changed':0,'public_type_changed':False,'public_proof_suffix_changed':False,'audit_changed':False,'additional_premises':0,'options_or_imports_changed':False,'finite_model_reruns':0,'actual_original_log':failure['compile_log'],'accepted43_manifest':sp((O/'ACCEPTED_INPUTS43.json').read_bytes()),'exact_closure':sp((O/'EXACT_SOURCE_CLOSURE.json').read_bytes()),'qualification':'No claim that this uncompiled repair succeeds. The original recovery sorryAx is rejected; future acceptance requires original compile, official replay and imported literal type/axiom audit.'})
write('STATUS.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED_PROOF_REPAIR','P196_status':'UNDECIDED','endpoint':t['endpoints'][0],'source':{'file':'draft/OuterElevenTenEightFourNineEighteen.lean.txt',**sp(src)},'audit':{'file':'draft/ImportedAudit.lean.txt',**sp(audit)},'original_binders':17,'original_premises':14,'new_modules':1,'endpoints':1,'accepted_inputs':43,'new_object':None,'native_processes':0,'provider_acquisitions':0,'model_evaluations':0})
(O/'README.md').write_text('# Eight18 exact proof repair 1\n\nThe original first attempt failed with eleven diagnostics at four source locations. This source-only candidate changes four spans in two private proofs. It normalizes the known high-row quotient before omega, exposes two local nextColumns definitions before rewriting, and removes a final addition of zero.\n\nThe entire public theorem, its proof suffix, all declaration headers, the literal original seventeen-binder/fourteen-premise audit, imports, options and the accepted forty-three-input closure remain unchanged. Both complete source reconstruction directions are recorded in PROOF_DELTA.json. The original source packet and original failed custody remain available.\n\nNo Lean, checker, model, provider or ref action was performed while preparing this candidate. Compilation remains pending. A failed compiler recovery containing sorryAx is not a theorem. P196 remains undecided.\n')
write('AUTHOR_STATIC_CHECKS.json',{'schema':1,'status':'PASS_SOURCE_ONLY_UNCOMPILED','checks':C,'check_count':len(C),'Lean_processes':0,'model_evaluations':0,'provider_acquisitions':0})
write('SOURCE_MANIFEST.json',{'schema':1,'excluded':['SOURCE_MANIFEST.json'],'files':{str(f.relative_to(O)):sp(f.read_bytes()) for f in sorted(O.rglob('*')) if f.is_file() and str(f.relative_to(O))!='SOURCE_MANIFEST.json'}})
assert set(j(O/'SOURCE_MANIFEST.json')['files'])=={str(f.relative_to(O)) for f in O.rglob('*') if f.is_file()}-{'SOURCE_MANIFEST.json'}
root='research/checkpoints/f86-eight18-proof-repair1-source-20261225';rows=[{'path':root+'/'+str(f.relative_to(O)),'mode':'100644','type':'blob','content':f.read_text()} for f in sorted(O.rglob('*')) if f.is_file()];p=R/'GIT_PAYLOAD.json';p.write_text(json.dumps(rows,ensure_ascii=False));print(json.dumps({'files':len(rows),'checks':len(C),'payload_chars':len(p.read_text()),'source':sp(src),'audit':sp(audit)}))
