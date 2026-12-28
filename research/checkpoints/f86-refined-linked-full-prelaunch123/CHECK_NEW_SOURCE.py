from pathlib import Path
import json,hashlib,re,ast
B=Path(__file__).resolve().parent;P=Path('/workspace/scratch/root64-refined-linked-normalization122/packet');O=Path('/workspace/scratch/root64-refined-rows-scalar120/packet')
records=[]
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def read(p):return json.loads(Path(p).read_text())
def ck(n,v):records.append({'check':n,'pass':bool(v)});assert v,n
def blocks(s):
 ms=list(re.finditer(r'^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|instance)\s+(\w+)',s,re.M));r={}
 for j,m in enumerate(ms):
  end=ms[j+1].start() if j+1<len(ms) else s.find('#print axioms',m.start())
  if end<0:end=len(s)
  r[m.group(1)]=s[m.start():end].rstrip()
 return r
before=(O/'FULL_SOURCE_REPAIRED.lean.txt').read_text();after=(P/'FULL_SOURCE_REPAIRED.lean.txt').read_text();old=blocks(before);new=blocks(after);spec=read(P/'EXACT_SOURCE_COMPARISON.json')
ck('new_source',fp(P/'FULL_SOURCE_REPAIRED.lean.txt')==spec['after'] and spec['after']['sha256']=='1dfc39d21e9ce23d9e0e926cceb154ea54b9e38b568b5199cedae9d542e5808b')
ck('before_source',fp(O/'FULL_SOURCE_REPAIRED.lean.txt')==spec['before'])
ck('same50names',set(old)==set(new) and len(new)==50)
for n in old:
 ck('sameheader.'+n,old[n].split(' :=',1)[0]==new[n].split(' :=',1)[0])
 if n not in spec['changed_original_bodies']:ck('samebody.'+n,old[n]==new[n])
pub='theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_refined'
ck('whole_public_suffix',before[before.index(pub):]==after[after.index(pub):])
ck('whole_original_audit',(O/'FULL_AUDIT_UNCHANGED.lean.txt').read_bytes()==(P/'FULL_AUDIT_UNCHANGED.lean.txt').read_bytes())
imports=['import '+s for s in spec['added_imports']];ck('only_added_imports',re.findall(r'^import .*$',after,re.M)==re.findall(r'^import .*$',before,re.M)+imports)
linked=read(B/'CHECKED_SCALAR_INPUTS.json');ck('exact_input_manifest',linked==read(P/'CHECKED_SCALAR_INPUTS.json'))
for call in spec['scalar_calls']:
 name=call['declaration'];item=linked['objects'][call['supplier_module']+'.olean'];directory=Path(item['path']).parent;r=read(directory/'LEAN_VERIFICATION.json');interfaces=read(directory/'PUBLIC_INTERFACES.json');th=call['supplier_theorem'].split('.')[-1]
 ck(name+'.header',new[name].split(' :=',1)[0]==interfaces[th]['header'].replace('theorem '+th,'private theorem '+name,1))
 ck(name+'.exact_call',new[name].split(' := by\n',1)[1]=='  exact '+call['supplier_theorem']+'\n    '+' '.join(interfaces[th]['argument_names']))
 ck(name+'.saved_threepass',r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and len(r['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] for x in r['stages']))
 ck(name+'.same_actual_stages',item['stages']==r['stages'])
 ck(name+'.report_binding',item['run']==fp(directory/'LEAN_VERIFICATION.json'))
 ck(name+'.fresh_complete_object',fp(item['path'])==item['binding']==r['object'])
 ck(name+'.same_source_audit',item['source']==r['source'] and item['audit']==r['audit'])
 ck(name+'.foundation_only',r['dependency_count']==0 and r['foundation']['sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4')
rows=blocks(Path('/workspace/scratch/root64-refined-rows-scalar120/RefinedRowsScalarIsolated.lean').read_text());forward=blocks(Path('/workspace/scratch/root64-forward-private14-normalization112/packet/FULL_SOURCE_REPAIRED.lean.txt').read_text())
ck('ten_row_exact_definition',rows['ElevenTwelveNextRows']==forward['ElevenTwelveNextRows'])
ck('five_row_exact_definition',rows['ElevenTwelveRefinedRows']==new['ElevenTwelveRefinedRows'])
ck('middle_exact_checked_reuse',new['middle_predecessor_scalar']==Path('/home/agent/audit-refined-middle-predecessor-reuse121-0001/REPLACEMENT_BLOCK.lean.txt').read_text().strip())
ck('future22_exact_author_block',new['eleven_twelve_future22_exclusions']==Path('/workspace/scratch/cap-refined-future22-normalization-0001/packet/REPAIRED_DECLARATION.lean.txt').read_text().strip())
reuse=read(B/'PREDECESSOR_REUSE.json');ck('68_exact_inputs',len(reuse['input_bindings'])==reuse['input_count']==68)
for rel,expected in reuse['input_bindings'].items():
 actual=fp(B/'objects'/rel);ck('input.'+rel,all(actual[k]==v for k,v in expected.items()))
ck('forward_report_reused',fp(B/'target_00/RUN.json')==reuse['forward_report']==fp(reuse['forward_source_run']))
ck('no_old_reruns',reuse['new_native_processes']==reuse['original_predecessor_stage_reruns']==reuse['original_scalar_stage_reruns']==0)
ck('wrapper_syntax',isinstance(ast.parse((B/'RUN_TARGET_LOCAL.py').read_text()),ast.Module))
out={'schema':1,'status':'PASS_ROOT_NEW_SOURCE_AND68_INPUTS_PEER_PENDING','candidate':'bc8b112b98e9ddcaf86d538a7d777928b25e6097','source':fp(P/'FULL_SOURCE_REPAIRED.lean.txt'),'audit':fp(P/'FULL_AUDIT_UNCHANGED.lean.txt'),'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'records':records,'count':len(records),'failed':0,'native_processes':0,'full_source_compiled':False,'P196':'UNDECIDED'}
(B/'ROOT_NEW_SOURCE_REVIEW.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':out['status'],'count':len(records),'failed':0,'native_processes':0}))
