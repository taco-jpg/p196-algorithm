from pathlib import Path
import hashlib,json,re
BASE=Path('/workspace/scratch/uniform-lower-head-discharge-independent-review-0001')
OUT=BASE/'packet'
C=Path('/workspace/scratch/root468-lower-head-resolved168')
P=Path('/workspace/scratch/root468-lower-matched-exit-return167-core-tactic-correction')
NAME='same_u26_nine_one_fourteen_lower_matched_exit_head_resolved'
OLD='same_u26_nine_one_fourteen_lower_matched_exit_return'
def fp(t):
 b=t.encode();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def put(n,d):
 p=OUT/n;p.parent.mkdir(parents=True,exist_ok=True);t=d if isinstance(d,str) else json.dumps(d,ensure_ascii=False,indent=2)+'\n';p.write_text(t);return fp(t)
def copy(n,p):
 t=p.read_text();put(n,t);return t
def theorem(t,n):
 a=re.search(r'^theorem '+re.escape(n)+r'\b',t,re.M).end();b=t.index(' := by\n',a);head=t[a:b];dep=0
 for j,c in enumerate(head):
  if c in '([{':dep+=1
  elif c in ')]}':dep-=1
  elif c==':' and dep==0:break
 tel=head[:j];typ=head[j+1:];names=[];dep=0;start=0
 for k,c in enumerate(tel):
  if c=='(':
   if dep==0:start=k+1
   dep+=1
  elif c==')':
   dep-=1
   if dep==0:names+=tel[start:k].split(':',1)[0].split()
 return tel,typ,names,t[b:]
def outer(t):
 s=t.strip()
 while s.startswith('('):
  dep=0;end=None
  for i,c in enumerate(s):
   if c=='(':dep+=1
   elif c==')':
    dep-=1
    if dep==0:end=i;break
  if end!=len(s)-1:break
  s=s[1:-1].strip()
 return s
def conjunct(t):
 s=outer(t);dep=0
 for i,c in enumerate(s):
  if c in '([{':dep+=1
  elif c in ')]}':dep-=1
  elif c=='∧' and dep==0:return outer(s[:i]),outer(s[i+1:])
 raise ValueError('missing outer conjunction')
norm=lambda s:re.sub(r'\s+','',s)
source=copy('candidate/LowerNineMatchedExitHeadResolved.lean',C/'packet/LowerNineMatchedExitHeadResolved.lean')
audit=copy('candidate/LowerNineMatchedExitHeadResolvedAudit.lean',C/'packet/LowerNineMatchedExitHeadResolvedAudit.lean')
construction=json.loads(copy('candidate/SOURCE_CONSTRUCTION.json',C/'packet/SOURCE_CONSTRUCTION.json'))
copy('candidate/BUILD_SOURCE.py',C/'packet/BUILD_SOURCE.py')
parent=copy('reference/PARENT_SOURCE.lean',P/'packet/LowerNineMatchedExitReturn.lean')
parent_audit=copy('reference/PARENT_LITERAL_AUDIT.lean',P/'packet/LowerNineMatchedExitReturnAudit.lean')
for label,path in [('CANDIDATE_PUBLICATION',C/'PUBLICATION_COMPLETE.json'),('CANDIDATE_READBACK_PUBLICATION',C/'READBACK_COMPLETE.json'),('CANDIDATE_SOURCE_READBACK',C/'readback/SOURCE_READBACK.json'),('PARENT_PUBLICATION',P/'PUBLICATION_COMPLETE.json'),('PARENT_READBACK_PUBLICATION',P/'READBACK_COMPLETE.json')]:copy('reference/'+label+'.json',path)
foundation_path=Path('/workspace/scratch/b18db2e8ff6b/repo/lean/P196/Foundations/LychrelDigitSums.lean');foundation=foundation_path.read_text()
fstart=foundation.index('theorem outer_small_no_overflow ');fend=foundation.index('\n\ntheorem ',fstart)
supplier=foundation[fstart:fend].rstrip()+'\n';put('reference/FOUNDATION_PUBLIC_SUPPLIER.lean.txt',supplier)
checks=[]
def check(n,b,seen=None):checks.append(dict(id=n,pass_=bool(b),observed=seen))
st,sc,sa,sp=theorem(source,NAME);pt,pc,pa,pp=theorem(parent,OLD)
at,ac,aa,ap=theorem(audit,'literal_'+NAME);pat,pac,paa,pap=theorem(parent_audit,'literal_'+OLD)
sl,sr=conjunct(sc);pl,pr=conjunct(pc);al,ar=conjunct(ac);pal,par=conjunct(pac)
check('source_exact_declared_pin',fp(source)==construction['source'])
check('audit_exact_declared_pin',fp(audit)==construction['audit'])
check('source_telescope_byte_exact',st==pt)
check('literal_telescope_byte_exact',at==pat)
check('51_source_arguments_exact',sa==pa==construction['public_arguments'] and len(sa)==51)
check('51_literal_arguments_exact',aa==paa==sa)
for i,(a,b) in enumerate(zip(sa,pa)):check('argument_'+str(i+1)+'_'+a,a==b)
check('whole_parent_source_conjunct',norm(sl)==norm(pc))
check('whole_parent_literal_conjunct',norm(al)==norm(pac))
guard='Q U L 0 ≠ 8 →'
check('old_source_final_guard_at_start',pr.startswith(guard))
check('old_literal_final_guard_at_start',par.startswith(guard))
check('only_head_guard_dropped_in_new_source',norm(sr)==norm(pr[len(guard):]))
check('only_head_guard_dropped_in_new_literal',norm(ar)==norm(par[len(guard):]))
call='P196.Research.LowerNineMatchedExitReturn.'+OLD+' '+' '.join(sa)
check('exact_parent_call_51_arguments',sp.count(call)==1)
check('same_parent_witness_function','exact ⟨previous, previous.2 headNotEight⟩' in sp)
check('no_independent_exists_or_choice','obtain' not in sp and 'Classical.choose' not in sp)
check('existing_hQ_supplier_application','NormalizationBridge.outer_small_no_overflow\n      (Q U L) L hQ (by omega)' in sp)
check('supplier_exact_small_head_and_conclusion','(ha : Admissible L q) (hsmall : q 0 ≤ 8) : carry q L=0' in supplier)
check('original_growth_hypothesis_kept','(hcQ : carry (Q U L) L = 1)' in st)
check('head_eight_is_local_contradiction_case','have headNotEight : Q U L 0 ≠ 8 := by\n    intro headEight' in sp)
check('base_zero_not_removed','base ≤ 8' in sr and not re.search(r'1\s*≤\s*base',sr))
check('one_current_public_source_theorem',len(re.findall(r'^theorem ',source,re.M))==1)
check('one_literal_theorem',len(re.findall(r'^theorem ',audit,re.M))==1)
check('original_literal_axiom_query_retained',('#print axioms literal_'+NAME) in audit)
check('no_proof_placeholders',not re.search(r'\b(sorry|admit)\b',source+audit))
check('no_new_axiom',not re.search(r'^axiom ',source+audit,re.M))
check('historical_parent_pending_explicit',construction['status']=='SOURCE_ONLY_UNCOMPILED_PARENT_UNCOMPILED')
check('remaining_guards_seven',construction['remaining_branch_guards']==7)
check('new_actual_premises_zero',construction['new_premises']==0)
result={'schema':1,'count':len(checks),'passed':sum(r['pass_'] for r in checks),'failed':sum(not r['pass_'] for r in checks),'checks':checks,'native_or_author_generator_executions':0}
put('INDEPENDENT_SOURCE_DATA.json',result)
report={'schema':1,'status':'PASS_SOURCE_ONLY_PARENT_UNCOMPILED' if result['failed']==0 else 'CURRENT_SOURCE_REVIEW_FINDING',
 'candidate':{'commit':'72c344c9828bfd197202fef751443fc28bc52950','tree':'fb951fa14f579b126b996f49e8a405debe6d3787','root':'research/checkpoints/f86-lower-matched-exit-existing-head-guard-discharge168','readback':'eccc3957dc119e234518d89ab488df7b1ad3e535'},
 'source':fp(source),'audit':fp(audit),'independent_checks':result['count'],'failed':result['failed'],'candidate_corrections_requested':0,
 'parent':{'source':'2bc1562c226bd472a621f85cf8fa8d625d440e66','readback':'d370ef92eca9937c6af1b3e3ed42dae1e2b33ff4','status':'SOURCE_ONLY_UNCOMPILED'},
 'review_scope':['Complete current public proof read','51 arguments and both telescopes retained','Entire parent source and expanded literal conclusion retained as first conjunct','New final consequence removes exactly the leading head-not-eight guard','Existing Foundation theorem applied to the SAME Q U L with hQ; its carry-zero conclusion contradicts retained hcQ','Exactly previous.2 headNotEight supplies the original witness function; seven returned guards and base zero retained'],
 'proof_assessment':'No mathematical or concrete source defect identified. Equality Q U L 0 = 8 implies the existing supplier bound Q U L 0 ≤ 8; its zero-carry conclusion contradicts hcQ = 1. This uses no new original assumption and makes no new finite-run claim.',
 'foundation_source_reference':{'repository_commit':'5b869c5143fae1b5e1d7d4c917d76d04512258d9','path':'lean/P196/Foundations/LychrelDigitSums.lean','whole_file':fp(foundation),'exact_declaration':fp(supplier),'source_visibility':'public','native_supplier_rerun':False},
 'prior_role_disclosure':'Reviewer authored some transitive lower/ancestor suppliers and reviewed earlier lower results; reviewer did not author this selected head-discharge wrapper.',
 'source_compiled':False,'native_acceptance':False,'parent_native_acceptance_inferred':False,'new_premises':0,'original17_composition':False,'P196':'UNDECIDED'}
put('INDEPENDENT_SOURCE_REVIEW.json',report)
put('REVIEW_SOURCE.py',Path(__file__).read_text())
put('README.md','Focused source-only review of the exact head-guard discharge. All 51 inputs and the whole parent source/literal result remain unchanged. The new consequence applies the existing outer_small_no_overflow theorem and returns exactly previous.2 headNotEight. Parent and current wrapper remain uncompiled. No author generator, Lean, native controller or earlier suite was run.\n')
print(json.dumps({'checks':result['count'],'failed':[x['id'] for x in checks if not x['pass_']],'main':fp((OUT/'INDEPENDENT_SOURCE_REVIEW.json').read_text())},indent=2))
if result['failed']:raise SystemExit(1)
