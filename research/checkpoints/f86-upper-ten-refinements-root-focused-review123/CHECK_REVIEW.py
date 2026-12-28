from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
C=Path('/home/agent/uniform-upper-ten-refinements-0001')
P=Path('/home/agent/uniform-upper-ten-successor-0001')
checks=[]
def read(p):return json.loads(Path(p).read_text())
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def ck(n,v):
 checks.append({'check':n,'pass':bool(v)})
 (B/'ROOT_DATA_CHECKS.json').write_text(json.dumps({'checks':checks,'count':len(checks),'failed':sum(not x['pass'] for x in checks)},indent=2)+'\n')
 assert v,n
def norm(s):return re.sub(r'\s+','',s)
def header(s,n):
 i=s.index('theorem '+n+'\n');return s[i:s.index(':=',i)].rstrip()
def split(h):
 h=re.sub(r'^theorem\s+\w+','',h).removeprefix('example');depth=0
 for i,c in enumerate(h):
  if c in '({[':depth+=1
  elif c in ')}]':depth-=1
  elif c==':' and depth==0:return h[:i].strip(),h[i+1:].strip()
 raise ValueError('No outer colon')
def args(s):
 depth=0;out=[]
 for i,c in enumerate(s):
  if c=='(':
   if depth==0:start=i+1
   depth+=1
  elif c==')':
   depth-=1
   if depth==0:out.extend(s[start:i].split(':',1)[0].split())
 return out
def examples(s):return [s[m.start():s.index(':=',m.start())].rstrip() for m in re.finditer(r'^example\b',s,re.M)]
remote=read(B/'ROOT_REMOTE_BINDINGS.json')
for n,f in remote['files'].items():ck('whole_remote_local.'+n,fp(C/n)==f)
s=(C/'UpperTenRefinements.lean').read_text();a=(C/'UpperTenRefinementsAudit.lean').read_text()
p=(P/'UpperTenSuccessor.lean').read_text();pa=(P/'UpperTenSuccessorAudit.lean').read_text()
v=read(C/'LEAN_VERIFICATION.json');pv=read(P/'LEAN_VERIFICATION.json')
for k,n in [('source','UpperTenRefinements.lean'),('audit','UpperTenRefinementsAudit.lean'),('object','UpperTenRefinements.olean')]:ck('current.'+k,v[k]==fp(C/n))
for k,n in [('source','UpperTenSuccessor.lean'),('audit','UpperTenSuccessorAudit.lean'),('object','UpperTenSuccessor.olean')]:ck('parent.'+k,pv[k]==fp(P/n))
j=read('/workspace/scratch/root64-upper-ten-refinements-0001/ROOT_GENUINE_PARENT_JOIN121.json')
ck('genuine_parent_reused',j['count']==46 and j['failed']==0 and j['peer']==remote['parent_peer']['ref'])
ck('single_parent_import',re.findall(r'^import (.+)$',s,re.M)==['UpperTenSuccessor'])
ck('no_unproved_declaration',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s))
g='same_upper_five_next_profiles';n='same_u26_nine_one_fourteen_upper_ten_refinements';old='same_u26_nine_one_fourteen_upper_ten_successor'
ck('two_public_endpoints',re.findall(r'^theorem (\w+)',s,re.M)==[g,n])
gt,_=split(header(s,g));nt,ty=split(header(s,n));pt,pty=split(header(p,old))
ck('generic16',len(args(gt))==16);ck('actual51',len(args(nt))==51)
ck('original_telescope_byte_exact',nt==pt)
ck('complete_parent_conclusion',norm(ty).startswith('('+norm(pty)+')∧'))
ck('whole_parent_proof',('have previous := '+old+' '+' '.join(args(nt))) in s and 'refine ⟨previous,?_⟩' in s)
ex=examples(a);pex=examples(pa);ck('four_audit_examples',len(ex)==len(pex)==4)
ck('generic_named_audit_exact',norm(ex[0].removeprefix('example'))==norm(header(s,g).replace('theorem '+g,'',1)))
ck('actual_named_audit_exact',norm(ex[2].removeprefix('example'))==norm(header(s,n).replace('theorem '+n,'',1)))
_,literal=split(ex[3]);_,pliteral=split(pex[3])
ck('expanded_parent_literal',norm(literal).startswith('('+norm(pliteral)+')∧'))
ck('expanded_new_predicates',not re.search(r'\b(UpperFiveRows|UpperFiveHighProfiles)\b',ex[1]+ex[3]))
ck('complete_generic_audit_calls',a.count('  '+g+' '+' '.join(args(gt)))==2)
ck('complete_actual_audit_calls',a.count('  '+n+' '+' '.join(args(nt)))==2)
rowbody=s.split('def UpperFiveRows ',1)[1].split('\n\ndef ',1)[0].split(':=',1)[1]
rows=[tuple(map(int,m)) for m in re.findall(r't = (\d+) ∧ r = (\d+) ∧ q = (\d+) ∧ a = (\d+) ∧ b = (\d+) ∧ c = (\d+)',rowbody)]
ck('six_exact_correlated_rows',rows==[(11,2,5,0,0,0),(11,2,6,0,0,1),(11,3,7,0,1,0),(12,4,9,1,0,0),(12,4,10,1,0,1),(12,5,11,1,1,0)])
ck('conditional_guards_retained','(P 30 = 10 → Q U L 29 = 14' in ty and '(9 ≤ Q U L 30 → U 31 = 9' in ty)
ck('three_saved_stages',[x['stage'] for x in v['stages']]==['compile','official_replay','imported_audit'])
for x in v['stages']:
 ck(x['stage']+'.success',x['returncode']==0 and not x['timed_out'])
 ck(x['stage']+'.log',fp(C/x['log'])['sha256']==x['log_sha256'])
 ck(x['stage']+'.object',x['object']==v['object'])
 ck(x['stage']+'.inputs',x['dependency_objects_unchanged'])
ck('limits',v['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
ck('standard_axioms_only',set(v['axioms'])=={'Classical.choice','Quot.sound','propext'})
ck('logs_agree',(C/'compile.log').read_bytes()==(C/'imported_audit.log').read_bytes() and not (C/'official_replay.log').read_bytes())
dep=read(C/'INPUT_OBJECT_BINDINGS.json');pd=read(P/'INPUT_OBJECT_BINDINGS.json')
ck('31deps',len(dep)==31 and len(pd)==30)
ck('30_prior_bindings_retained',all(dep.get(k)==val for k,val in pd.items()))
ck('sole_new_dependency_parent',{k:val for k,val in dep.items() if k not in pd}=={str(P/'UpperTenSuccessor.olean'):pv['object']['sha256']})
report={'schema':1,'status':'PASS_FOCUSED_INDEPENDENT_SOURCE_AND_SAVED_NATIVE_REVIEW','candidate':remote['candidate'],'readback':remote['readback'],'source':v['source'],'audit':v['audit'],'object':v['object'],'checks':len(checks),'failed':0,'generic_arguments':16,'actual_arguments':51,'extra_actual_hypotheses':0,'native_reruns':0,'global_admission':False,'mathematical_findings':['Same U,T,R emissions and reflected recurrences give six necessary correlated rows after the existing HighExitBad filter; no realization claim.','Current U5 and incoming low101 imply next low010 by the actual recurrence.','Next U at most1 forces the three current reflected cuts zero and selects11/2/5.','High current Q forces the U cut1; the next upper bound9 and exact reflected recurrence force next U9 and following U cut1.','The three cases remain correlated: Q9 gives next T/R/Q9/9/18 and cuts100; Q10 gives9/9/9 and cuts101; Q11 gives9/0/(0or1) and cuts(1,1,Qnext).','The actual51 wrapper derives Q29=14,U30=5 and sufficient room from the retained parent under P30=10.','The high-Q30 branch derives U31=9,A31=18,P31=8,Matched A31 base9 and lowP32=0; A31=9 is excluded only under that implication.'],'qualification':'Checked local necessary consequences with complete literal audit; no full original196 endpoint or whole-K3 exclusion.','P196':'UNDECIDED'}
(B/'ROOT_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'failed':0,'native_reruns':0}))
