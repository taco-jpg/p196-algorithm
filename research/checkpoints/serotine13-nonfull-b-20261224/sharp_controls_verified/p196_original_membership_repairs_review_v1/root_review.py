from pathlib import Path
import ast,hashlib,json,re,zipfile
R=Path(__file__).resolve().parents[1];out=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
gate=R/'nonfull_b_sharp_controls_v1/gate'
tree=ast.parse((gate/'sharp_context.py').read_text())
scanner=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='declaration_source')
def require(ok,label):assert ok,label
env={'require':require};exec(compile(ast.Module(body=[scanner],type_ignores=[]),'<declaration-scan>','exec'),env)
clean=env['declaration_source'];norm=lambda x:re.sub(r'\s+','',x)
def universal_type(decl):
 rest=decl.strip();values=[];hypotheses=[];hyp_names=[]
 while rest.startswith('('):
  depth=0;end=None
  for i,ch in enumerate(rest):
   if ch=='(':depth+=1
   elif ch==')':
    depth-=1
    if depth==0:end=i+1;break
  assert end is not None
  group=rest[:end];names,typ=group[1:-1].split(':',1);names=names.strip();typ=typ.strip()
  if names in {'ht','hcan','hp','hc','hpal'}:hypotheses.append(typ);hyp_names.append(names)
  else:
   assert not hypotheses and names in {'L','d','m','t m'},names
   values.append(group)
  rest=rest[end:].lstrip()
 assert rest.startswith(':')
 tail=rest[1:].strip()
 assert all(not re.search(r'\b'+name+r'\b',' '.join(hypotheses)+tail) for name in hyp_names)
 return ': ∀ '+' '.join(values)+', '+' → '.join(hypotheses+[tail])
rows=[]
with zipfile.ZipFile(R/'nonfull_b_sharp_controls_run51705308456/artifact17817165879.zip') as z:
 for number,old_hash,new_hash,count in [
  (113,'21ec0d010a640ba4eab7971bce4a787cc3338295658247fa741cabef52889400','1e391289bb7a23ee8064eab7402d6d7703b5ab41ddfa46b828e0a887752d0e58',3),
  (119,'8149bb664ff6339fc1bcc29a89884ee745e0b6e16feaafc160f0dee09cf15a90','16c3afb940098fd55077b52e114a71dea402e3190ac943a69ae83c1655042d67',1)]:
  stem=f'BOriginalTime{number}';p=R/f'p196_original_time{number}_membership_repair_v1'
  original=z.read(f'frozen_packet/sources/P196Research13/{stem}.lean.txt')
  source=(p/f'{stem}.lean.txt').read_bytes();audit=(p/f'{stem}.ImportedAudit.lean.txt').read_bytes()
  assert sha(original)==old_hash and sha(source)==new_hash
  assert original==(p/f'{stem}.original.lean.txt').read_bytes()
  before='[List.mem_cons,List.mem_singleton]';after='[List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]'
  if number==113:
   assert original.decode().count(before)==3;expected=original.decode().replace(before,after)
  else:
   old='    simpa only '+before+' using h\n';new='    simpa only '+after+' using h\n'
   assert original.decode().count(old)==1;expected=original.decode().replace(old,new)
  assert source.decode()==expected
  assert audit==z.read(f'frozen_packet/audits/P196Research13.{stem}.ImportedAudit.lean.txt')
  public=lambda s:re.findall(r'^theorem\s+(\w+)\s*([\s\S]*?)\s*:=',clean(s),re.M)
  old_types,new_types=public(original.decode()),public(source.decode())
  examples=re.findall(r'^example\b\s*([\s\S]*?)\s*:=',audit.decode(),re.M)
  assert old_types==new_types and len(examples)==len(new_types)==(3 if number==113 else 4)
  assert all(norm(universal_type(t))==norm(e) for (_,t),e in zip(new_types,examples))
  assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',clean(source.decode()))
  rows.append({'module':'P196Research13.'+stem,'original_source_sha256':old_hash,'repaired_source_sha256':new_hash,'full_type_audit_sha256':sha(audit),'unchanged_full_endpoints':len(examples),'normalization_sites':count,'prior_native_failure_observed':number==113})
 log=z.read('logs/01_P196Research13.BOriginalTime113_compile.log')
 assert sha(log)=='627170a8c1b60be3953f0a10efd836e84190273624c96c09acedc21653962120'
 assert log.decode().count('error:')==3
result={'status':'TWO_PROOF_LOCAL_NORMALIZATION_REPAIRS_REVIEWED_NATIVE_PENDING','modules':rows,'actual_failure_run':51705308456,'original_failure_log_sha256':sha(log),'time113_error_explanation':'List.mem_cons unfolds the final cons to an equality disjoined with membership in nil. Explicit not_mem_nil/or_false removes the residual false branches at all three reported sites.','time119_scope':'One analogous source-only compatibility correction before its first native attempt. No original Time119 failure is claimed.','all_other_source_bytes_preserved':True,'all_full_audit_bytes_preserved':True,'native_processes':0,'P196_verdict':'UNRESOLVED'}
f=out/'root_review.json';f.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'status':result['status'],'sha256':sha(f.read_bytes())}))
