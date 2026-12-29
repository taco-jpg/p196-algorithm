from pathlib import Path
import hashlib,json,re,traceback
ROOT=Path('/workspace/scratch/0650993c5835/.root-epsilon-native')
OUT=Path('/workspace/scratch/0650993c5835/.native-route-review/g7-reachable530')
OUT.mkdir(parents=True,exist_ok=True)
PINS={'build_g7_reachable530.py':'f42c5e0026714a475375b0cc42146fb3cdbdf7cc','G7Reachable530Input.json':'22930b5263952bae373921cc9a91408cc72e26b9','G7Reachable530Selection.json':'0463a4570650c33b020a41105c20de817d3eb8ad','G7Reachable530Context.json':'6ae860efbf3bda87aed91ec52190a1c9b505880b'}
checks=[]; source_records=[]; file_observations=[]; failures=[]
def ident(b):
 return {'bytes':len(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest()}
def fid(p):
 p=Path(p);n=p.stat().st_size;g=hashlib.sha1(b'blob '+str(n).encode()+b'\0');h=hashlib.sha256()
 with p.open('rb') as f:
  while True:
   b=f.read(1048576)
   if not b:break
   g.update(b);h.update(b)
 return {'bytes':n,'git_blob':g.hexdigest(),'sha256':h.hexdigest()}
def same(g,w):return all(g[k]==w[k] for k in ('bytes','git_blob','sha256'))
def check(n,p,d=None):checks.append({'name':n,'pass':bool(p),'detail':d})
def read(p):
 b=Path(p).read_bytes()
 return {'path':str(p),'identity':ident(b),'body':b.decode()}
def member(p,w,label):
 try:
  got=fid(p);ok=same(got,w);file_observations.append({'label':label,'path':str(p),'identity':got,'expected':w,'pass':ok})
  return ok
 except Exception as e:
  file_observations.append({'label':label,'path':str(p),'pass':False,'error':str(e)});return False
def comment_free(s):
 out=[];i=0;depth=0;quoted=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i):depth+=1;out.extend('  ');i+=2
   elif s.startswith('-/',i):depth-=1;out.extend('  ');i+=2
   else:out.append('\n' if s[i]=='\n' else ' ');i+=1
  elif quoted:
   out.append(s[i])
   if s[i]=='\\' and i+1<len(s):out.append(s[i+1]);i+=2
   elif s[i]=='"':quoted=False;i+=1
   else:i+=1
  elif s.startswith('/-',i):depth=1;out.extend('  ');i+=2
  elif s.startswith('--',i):
   while i<len(s) and s[i]!='\n':out.append(' ');i+=1
  else:
   if s[i]=='"':quoted=True
   out.append(s[i]);i+=1
 if depth:raise ValueError('unclosed block comment')
 return ''.join(out)
def header_imports(s):
 clean=comment_free(s);found=[];header=[];ended=False
 name=r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*'
 for line_no,line in enumerate(clean.splitlines(),1):
  t=line.strip()
  if not t:continue
  if not ended and t=='prelude':header.append({'line':line_no,'text':t});continue
  if re.match(r'^(?:public\s+)?import\b',t):
   if ended:raise ValueError('import after header at '+str(line_no))
   m=re.fullmatch(r'import\s+('+name+r'(?:\s+'+name+r')*)\s*',t)
   if not m:raise ValueError('unsupported import syntax at '+str(line_no))
   found.extend(m.group(1).split());header.append({'line':line_no,'text':t});continue
  ended=True
 return found,header
def write(name,obj):
 p=OUT/name;b=(json.dumps(obj,indent=2,ensure_ascii=False)+'\n').encode();p.write_bytes(b);return {'path':str(p),'identity':ident(b)}
controls={n:read(ROOT/n) for n in PINS}
for n,p in PINS.items():check('candidate_identity:'+n,controls[n]['identity']['git_blob']==p,controls[n]['identity'])
A=json.loads(controls['G7Reachable530Input.json']['body']);S=json.loads(controls['G7Reachable530Selection.json']['body']);C=json.loads(controls['G7Reachable530Context.json']['body'])
original=read(A['context']['path']);base_context=json.loads(original['body'])
check('exact_original216_context',same(original['identity'],A['context']['identity']),original['identity'])
base={p['module']:p for p in base_context['providers']};overlay={p['module']:p for p in A['accepted']}
check('original216_and78_unique',len(base)==len(base_context['providers'])==216 and len(overlay)==len(A['accepted'])==78,{'providers':len(base),'overlay':len(overlay)})
source=read(A['root_source']['path']);audit=read(ROOT/'G7GlobalActualFixed529Audit.lean')
plan=read(ROOT/'G7GlobalActualFixed529Plan.json');plan_data=json.loads(plan['body'])
driver=read(ROOT/'run_new_module_reuse_imports_v3.py')
check('root_source_exact_unchanged',source['identity']['git_blob']=='02ce08f198e4aad06ab9d248c96c9366121194bb' and same(source['identity'],A['root_source']['identity']) and same(source['identity'],plan_data['source']['identity']),source['identity'])
check('literal_full_audit_exact_unchanged',audit['identity']['git_blob']=='7d491ab3a8378b28e32a20a47f12cdcd171fa441' and same(audit['identity'],plan_data['audit']['identity']),audit['identity'])
check('driver_exact_unchanged',driver['identity']['git_blob']=='4d3d5a3e835caa1521d575ae812e5a874f4362e7',driver['identity'])
roots,root_header=header_imports(source['body']);audit_roots,audit_header=header_imports(audit['body'])
module=plan_data['module']
check('source_complete_header_matches_selection',roots==S['root_imports']==plan_data['imports'],root_header)
check('full_audit_root_covered',audit_roots==[module],audit_header)
nodes={};visiting=set();standard=set();overlay_receipts=[]
def visit(m):
 if m in ('Std','Lean'):standard.add(m);return
 if m in nodes:return
 if m in visiting:raise ValueError('recursive import cycle '+m)
 visiting.add(m)
 if m in overlay:
  p=overlay[m];r=read(p['receipt_path']);d=json.loads(r['body'])
  stages=d.get('stages',[])
  check('accepted_overlay_receipt:'+m,d.get('status')=='PASS' and d.get('module')==m and len(stages)==3 and [x['stage'] for x in stages]==['compile','official-replay','imported-full-audit'] and all(x['returncode']==0 and not x.get('timeout',False) for x in stages),r['identity'])
  member_ok=[]
  for k in ('source','object','audit'):member_ok.append(member(d[k]['path'],d[k]['identity'],m+':'+k))
  check('accepted_overlay_raw_bytes:'+m,all(member_ok))
  sb=read(d['source']['path']);im,hd=header_imports(sb['body'])
  row={'module':m,'kind':'accepted_overlay','imports':im,'source':d['source']['identity'],'object':d['object']['identity'],'receipt':r['identity'],'original_plan':p}
  overlay_receipts.append({'module':m,'receipt':r,'original_row':p})
 else:
  if m not in base:raise ValueError('missing project import '+m)
  p=base[m];member_ok=[]
  for k,v in p['members'].items():member_ok.append(member(v['context_path'],v['identity'],m+':'+k))
  check('original_provider_raw_bytes:'+m,all(member_ok))
  sb=read(p['members']['source']['context_path']);im,hd=header_imports(sb['body'])
  check('original_provider_full_import_header:'+m,im==p['imports'],hd)
  row={'module':m,'kind':'original_provider','imports':im,'source':p['members']['source']['identity'],'object':p['members']['object']['identity']}
 source_records.append({'module':m,'source':sb,'header':hd,'imports':im})
 for dep in im:visit(dep)
 nodes[m]=row;visiting.remove(m)
try:
 for m in roots:visit(m)
 for m in audit_roots:
  if m!=module:visit(m)
except Exception as e:failures.append({'phase':'independent_complete_import_closure','error':str(e),'traceback':traceback.format_exc()})
check('recursive_header_closure_complete',not failures,failures)
reported={p['module']:p for p in S['nodes']}
check('exact_52_node_set',set(nodes)==set(reported) and len(nodes)==52,{'independent_count':len(nodes),'reported_count':len(reported),'missing':sorted(set(nodes)-set(reported)),'extra':sorted(set(reported)-set(nodes))})
node_equal=[]
for m,row in nodes.items():node_equal.append(row==reported.get(m))
check('all_selected_node_imports_hashes_receipts_exact',all(node_equal),{'matched':sum(node_equal),'total':len(node_equal)})
expected_providers=[p for p in base_context['providers'] if p['module'] in nodes and nodes[p['module']]['kind']=='original_provider']
expected_overlay=[p for p in A['accepted'] if p['module'] in nodes and nodes[p['module']]['kind']=='accepted_overlay']
check('literal43_original_provider_rows',C['providers']==expected_providers and len(expected_providers)==43 and C['provider_count']==43)
check('literal9_overlay_rows',S['accepted_overlay']==expected_overlay and len(expected_overlay)==9)
provider_names={p['module'] for p in C['providers']};overlay_names={p['module'] for p in expected_overlay}
check('overlay_precedence_and_destinations',not(provider_names&overlay_names) and all((m in overlay)==(nodes[m]['kind']=='accepted_overlay') for m in nodes),{'intersection':sorted(provider_names&overlay_names)})
check('standard_leaf_only_Std',sorted(standard)==S['standard_leaves']==['Std'],sorted(standard))
restored={k:v for k,v in C.items() if k not in ('providers','provider_count','schema','parent_context','qualification')}
old_rest={k:v for k,v in base_context.items() if k not in ('providers','provider_count','schema','parent_context','qualification')}
check('other_context_metadata_literal',restored==old_rest)
check('selected_context_identity_matches_report',same(controls['G7Reachable530Context.json']['identity'],S['selected_context_identity']))
check('source_audit_and_driver_unchanged_claims',S['source_full_audit_and_proof_bytes_changed'] is False and S['resource_caps_changed'] is False and S['driver_changed'] is False and S['native_calls']==0)
D=driver['body']
check('driver_owned_overlay_only',D.count('dest.symlink_to(')==2 and 'if dest.exists(): raise RuntimeError("Duplicate provider overlay")' in D and 'env.update(LEAN_PATH=str(lib)' in D,'The inherited context LEAN_PATH is not used as the compiler search path; the unchanged driver materializes only selected rows into its fresh lib overlay.')
check('driver_caps_and_gate_order',all(x in D for x in ['resource.RLIMIT_CPU,(180,180)','resource.RLIMIT_AS,(8589934592,8589934592)','p.wait(timeout=210)','"-DwarningAsError=true"','"--trust=1"']) and D.index('run("official-replay"')>D.index('compilelog=run("compile"') and D.index('auditlog=run("imported-full-audit"')>D.index('run("official-replay"'))
check('official_checker_and_runtime_bytes',member(plan_data['checker'],plan_data['runtime']['checker'],'official-checker') and member(Path(plan_data['lean_root'])/'bin/lean',plan_data['runtime']['lean'],'lean-executable'))
check('candidate_controls_unchanged_during_review',all(fid(ROOT/n)['git_blob']==p for n,p in PINS.items()))
check('raw_member_checks_all_pass',all(x['pass'] for x in file_observations),{'raw_members':len(file_observations)})
core={'schema':'p196.g7-reachable530-independent-core-inputs.v1','controls':controls,'original_context_reference':{'path':original['path'],'identity':original['identity']},'root_source':source,'full_audit':audit,'original_plan':plan,'driver':driver,'root_header':root_header,'audit_header':audit_header,'overlay_receipts':overlay_receipts}
artifacts=[write('CoreInputs.json',core)]
parts=[];current=[]
for record in sorted(source_records,key=lambda x:x['module']):
 trial=current+[record]
 if current and len(json.dumps(trial,ensure_ascii=False).encode())>420000:parts.append(current);current=[record]
 else:current=trial
if current:parts.append(current)
for n,part in enumerate(parts,1):artifacts.append(write('SourceInputs%02d.json'%n,{'schema':'p196.g7-reachable530-exact-source-inputs.v1','part':n,'sources':part}))
artifacts.append(write('RawMemberIdentities.json',{'schema':'p196.g7-reachable530-raw-identities.v1','observations':file_observations}))
result={'schema':'p196.g7-reachable530-independent-first.v1','status':'PASS' if all(x['pass'] for x in checks) else 'COMPARISON_FAILURE','checks':checks,'passed':sum(x['pass'] for x in checks),'total':len(checks),'selected_nodes':len(nodes),'providers':len(expected_providers),'overlay':len(expected_overlay),'candidate_builder_executions':0,'Lean_calls':0,'checker_calls':0,'accepted_rebuilds':0,'accepted_replays':0,'ref_mutations':0,'import_inspection':'Comment-aware textual complete source header inspection, not a Lean parser. No candidate builder execution.','qualification':'No cause of previous timeout or future performance improvement is inferred. Original compiler/checker/audit stages remain unchanged.','artifacts':artifacts}
receipt=write('First.json',result)
print(json.dumps({'status':result['status'],'passed':result['passed'],'total':result['total'],'failed':[x for x in checks if not x['pass']],'receipt':receipt,'artifacts':artifacts}))
