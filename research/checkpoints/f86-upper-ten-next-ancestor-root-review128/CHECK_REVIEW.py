from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
C=Path('/home/agent/uniform-upper-ten-next-ancestor-0001')
P=Path('/home/agent/uniform-upper-ten-refinements-0001')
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
for n,f in remote['files'].items():ck('remote.'+n,fp(C/n)==f)
s=(C/'UpperTenNextAncestor.lean').read_text();a=(C/'UpperTenNextAncestorAudit.lean').read_text()
p=(P/'UpperTenRefinements.lean').read_text();pa=(P/'UpperTenRefinementsAudit.lean').read_text()
v=read(C/'LEAN_VERIFICATION.json');pv=read(P/'LEAN_VERIFICATION.json')
for k,n in [('source','UpperTenNextAncestor.lean'),('audit','UpperTenNextAncestorAudit.lean'),('object','UpperTenNextAncestor.olean')]:ck('current.'+k,v[k]==fp(C/n))
g='same_eight_matched_nine_next_ancestor';n='same_u26_nine_one_fourteen_upper_ten_next_ancestor';old='same_u26_nine_one_fourteen_upper_ten_refinements'
gt,_=split(header(s,g));nt,ty=split(header(s,n));pt,pty=split(header(p,old))
ck('generic20_actual51',len(args(gt))==20 and len(args(nt))==51)
ck('exact_telescope',nt==pt)
ck('whole_parent_named',norm(ty).startswith('('+norm(pty)+')∧'))
ck('whole_parent_proof',('have previous := '+old+' '+' '.join(args(nt))) in s and 'refine ⟨previous,?_⟩' in s)
ck('same_index31','same_eight_matched_nine_next_ancestor A P U V W L 31' in s and 'same_high_profile_next_support U L 31' in s)
ck('conditional_guards','P30=10→9≤QUL30→' in norm(ty))
ex=examples(a);pex=examples(pa);ck('four_examples',len(ex)==len(pex)==4)
ck('named_generic',norm(ex[0].removeprefix('example'))==norm(header(s,g).replace('theorem '+g,'',1)))
ck('named_actual',norm(ex[2].removeprefix('example'))==norm(header(s,n).replace('theorem '+n,'',1)))
_,literal=split(ex[3]);_,pliteral=split(pex[3]);ck('expanded_parent',norm(literal).startswith('('+norm(pliteral)+')∧'))
ck('expanded_predicates',not re.search(r'\b(EightMatchedPorts|NextUpperSupport|UpperTenNextValues)\b',ex[1]+ex[3]))
ck('full_generic_calls',a.count('  '+g+' '+' '.join(args(gt)))==2)
ck('full_actual_calls',a.count('  '+n+' '+' '.join(args(nt)))==2)
ck('no_unproved_declarations',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s))
ck('exact_imports',re.findall(r'^import (.+)$',s,re.M)==['UpperTenRefinements','ActualAncestorPhaseClosure'])
ck('three_stages',[x['stage'] for x in v['stages']]==['compile','official_replay','imported_audit'])
for x in v['stages']:
 ck(x['stage']+'.return',x['returncode']==0 and not x['timed_out'])
 ck(x['stage']+'.log',fp(C/x['log'])['sha256']==x['log_sha256'])
 ck(x['stage']+'.object_inputs',x['object']==v['object'] and x['dependency_objects_unchanged'])
ck('axioms',set(v['axioms'])=={'Classical.choice','Quot.sound','propext'})
ck('limits',v['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
dep=read(C/'INPUT_OBJECT_BINDINGS.json');pd=read(P/'INPUT_OBJECT_BINDINGS.json')
ck('40deps_31prior',len(dep)==40 and len(pd)==31 and all(dep.get(k)==val for k,val in pd.items()))
ck('parent_object',dep[str(P/'UpperTenRefinements.olean')]==pv['object']['sha256']==fp(P/'UpperTenRefinements.olean')['sha256'])
ck('all40_objects',all(fp(path)['sha256']==sha for path,sha in dep.items()))
report={'schema':1,'status':'PASS_FOCUSED_INDEPENDENT_SOURCE_AND_SAVED_NATIVE_REVIEW','candidate':remote['candidate'],'readback':remote['readback'],'source':v['source'],'audit':v['audit'],'object':v['object'],'checks':len(checks),'failed':0,'generic_arguments':20,'actual_arguments':51,'new_actual_hypotheses':0,'native_reruns':0,'mathematical_findings':['Matched-nine phase and admissible P<=18 leave Pnext8 lower mismatch, Pnext9 matched base0, or Pnext>=10 matched base U_next-8; upper phase P19 is excluded.','The exact growing P-to-U emission gives lower pair8/16, zero pair9/(17or18), or Pnext=Unext+1.','Strict room i+2<V and i+4<L is derived for the two matched ports only; no extra lower-mismatch room was introduced.','Current U/T/R9/9/at-most9 and low010 imply next low010. Reflected recurrences preserve four correlated U supports keyed by Q30,Q31.','The actual51 proof retains the complete previous conclusion and applies both generic steps at the same index31; required room follows from the retained parent.','Q30=9 or10 restricts U32<=14, excluding lower16 and base0 17/18; the positive matched port then gives V>=34,L>=36.','P32=8 implies U32=16; the correlated support forces Q30=11,Q31=0. Remaining alternatives are necessary conditions, with no realization claim.'],'scope':'Selected necessary consequences only; full original196 admission and P196 proof remain open.','P196':'UNDECIDED'}
(B/'ROOT_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
manifest={p.name:fp(p) for p in sorted(B.iterdir()) if p.is_file() and p.name!='MANIFEST.json'}
(B/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'failed':0,'files':len(manifest),'native_reruns':0}))
