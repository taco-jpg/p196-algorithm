from pathlib import Path
import json,re,hashlib,importlib.util,contextlib,io
P=Path(__file__).resolve().parent
def read(n):return(P/n).read_text()
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks=[]
def check(n,t):
 checks.append({'label':n,'pass':bool(t)})
 if not t:raise AssertionError(n)
def eq(n,a,b):check(n,a==b)
def top_and(s):
 while s.startswith('let '):s=s.split('\n',1)[1].strip()
 out=[];start=0;depth=0
 for i,ch in enumerate(s):
  if depth==0 and s[start:].lstrip().startswith(('∃','∀')):out.append(s[start:].strip());return out
  if ch in '([{':depth+=1
  if ch in ')]}':depth-=1
  if ch=='∧' and depth==0:out.append(s[start:i].strip());start=i+1
 out.append(s[start:].strip());return out
m=json.loads(read('ENDPOINTS.json'));source_name=m['module'].split('.')[-1]+'.lean.txt'
generated=[source_name,'ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json','PROVENANCE.json','CONTEXT_MANIFEST.json','PROOF.md','Header.lean.inc','CopiedHelpers.lean.inc','COPIED_HELPERS.json'];saved={n:read(n) for n in generated}
spec=importlib.util.spec_from_file_location('build',P/'build_source.py');B=importlib.util.module_from_spec(spec);spec.loader.exec_module(B)
with contextlib.redirect_stdout(io.StringIO()):B.main()
for n,t in saved.items():eq('exact regeneration '+n,read(n),t)
U=B.U;s=read(source_name);a=read('ImportedAudit.lean.txt');m=json.loads(read('ENDPOINTS.json'));c=json.loads(read('CONSTRUCTION.json'));p=json.loads(read('PROVENANCE.json'))
eq('full1 arguments15',[x['argument_count'] for x in m['endpoints']],[15]);eq('source pin',m['source'],pin(s));eq('audit pin',m['audit'],pin(a));eq('source provenance',p['source'],pin(s));eq('audit provenance',p['audit'],pin(a))
eq('only literal accepted import',m['imports'],['P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit']);eq('accepted source pin',p['accepted_paired_supplier']['source']['sha256'],pin(read('context/PairedFirstExit.lean.txt'))['sha256'])
eq('options unchanged',re.findall(r'(?m)^set_option .+$',s),re.findall(r'(?m)^set_option .+$',read('context/PairedFirstExit.lean.txt')))
ep=m['endpoints'][0];typ=U.theorem(s,ep['name']);args,result=U.split_type(typ);eq('all15 argument order',U.binders(args),['e','u','E','L','k','selected','pairCount','hu','hL','hU0','hEL','hZero','hOne','hTwo','hStop'])
for text in ['(hL : 3≤L)','(hZero : u 0=1)','(hOne : u 1=7)','(hTwo : u 2=15)','(hStop : MirroredPairedStop e u E L k selected pairCount)']:check('exact public premise '+text,text in args)
for text in ['carry (nextColumns u L) 3=1','p+2<E','hT0','hR0']:check('no extra premise '+text,text not in args)
eq('original stop retained plus exact stronger room',result,'MirroredPairedStop e u E L k selected pairCount ∧\n    (k+2*pairCount+1)+2<E')
copied=json.loads(read('COPIED_HELPERS.json'));eq('two literal helper copies',len(copied),2)
for n,v in copied.items():
 origin=B.declaration(read(v['origin']),n);eq('helper full origin '+n,v['declaration'],origin);eq('helper full source '+n,B.declaration(s,n),origin);eq('helper pin '+n,v['pin'],pin(origin))
prefix=read('PrefixThree.lean.inc');public=read('PublicPoint.lean.inc')
for text in ['prefix_one_seven_t_carry_two u L hu (by omega) hU0 hZero hOne','change (u 0+0)/10=0','change (u 1+carry u 1)/10=0','rw [hOne,hULowOne]','carry_bounded u L hu.2.2.1 (L-(2+1)) (Nat.sub_le L (2+1))','ng_emission u L 2 hu (by omega) hU0','rw [hTwo,hULowTwo]','T 2=(15+0)%10+(15+carry u (L-(2+1)))%10','10≤T 2 ∧ T 2≤11','change (T 2+carry T 2)/10=1','rw [hTTwo]']:check('actual prefix derivation '+text,text in prefix)
for inner in [0,1]:
 t2=(15+0)%10+(15+inner)%10;eq('supplied inner-bit emission '+str(inner),t2,10+inner);eq('supplied T carry3 '+str(inner),(t2+1)//10,1)
for text in ['(hRoom : p+1<E)','(hTThree : carry T 3=1)','(hBack : carry T (L-p)=0)','have hUnequal : p+2≠E','have hIndex : L-p=3','Nat.one_ne_zero (hTThree.symm.trans hZero)']:check('exact boundary contradiction '+text,text in prefix)
frame=top_and(c['external_definitions']['MirroredPairFrame']['body']);stop=top_and(c['external_definitions']['MirroredPairedStop']['body']);eq('paired frame8 fields',len(frame),8);eq('paired stop7 fields',len(stop),7)
eq('frame exact T-back field6',frame[5],'carry (nextColumns u L) (L-(k+1))=0');eq('stop retained room field3',stop[2],'stop+1<E')
for text in ['let p := k+2*pairCount+1','have hFrame := hStop.1','_hTL,hTB,_hRL,_hRB','have hBack : carry (nextColumns u L) (L-p)=0 := hTB','have hRoom : p+1<E := hStop.2.2.1','exact ⟨hStop,third_carry_excludes_back_boundary']:check('same stop projection '+text,text in public)
check('no new existential',not re.search(r'\b(?:obtain|rcases)\b[^\n]*⟨[^\n]*(?:pairCount|selected)',public));eq('no finite corridor call',s.count('mirrored_paired_first_non_nine'),0)
for n,v in json.loads(read('CONTEXT_MANIFEST.json')).items():eq('context exact '+n,pin(read('context/'+n)),v)
native=json.loads(read('context/CompiledPrefixParentNativeResult.json'));eq('literal compiled source bound',native['source_sha256'],pin(read('context/CompiledPrefixParent.lean.txt'))['sha256']);eq('recorded parent stages',[(x['stage'],x['exit_code']) for x in native['stages']],[('compile',0),('replay',0),('audit',124)]);eq('no parent admission promoted',native['acceptance_credit'],0)
for n,v in c['external_definitions'].items():
 inv={v:k for k,v in c['audit_local_binder_renamings'][n].items()};restored=re.sub(r'\b[A-Za-z_][A-Za-z0-9_\']*\b',lambda x:inv.get(x[0],x[0]),c['audit_definitions'][n]['body']);eq('full audit alpha inverse '+n,restored,v['body'])
eq('complete public type',typ,ep['source_type']);ea,ua=U.expand(args,c['audit_definitions']);er,ur=U.expand(result,c['audit_definitions']);eq('full expanded input and result',ep['expanded_type'],ea+' :\n    '+er);check('entire full example',ep['complete_audit_example'] in a)
for n in c['external_definitions']:check('fully expanded '+n,re.search(r'\b'+n+r'\b',ep['expanded_type']) is None)
eq('one full audit example',len(re.findall(r'(?m)^example\b',a)),1);eq('one axiom query',len(re.findall(r'(?m)^#print axioms',a)),1)
for n,t in [('source',s),('audit',a)]:check(n+' no holes/custom axioms',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|extern|implemented_by)\b',t));check(n+' final LF',t.endswith('\n'))
for k in ['native','provider_original','ref_main','new_scalar_table']:eq('no operation '+k,p['actions'][k],0)
eq('no admission claim',p['actions']['acceptance_claim'],False)
findings=['The full15 domain contains the actual three leading digits and the existing paired stop.','No T carry3, extra room, T/R nongrowth or ancestor growth premise is added.','The two existing private prefix/emission helpers are literal compiled source bytes.','The parent helper source compiled/replayed, while its audit timed out; that status is retained.','Actual U carry2 is0 from digits1,7.','The Foundation folded-emission identity at2 gives T2=10 or11 from actual inner carry0..1.','The already derived T carry2=1 then gives actual T carry3=1.','Two supplied inner-bit substitutions check these equalities without an assignment search.','The retained frame has T-back0 at the same stop.','The retained stop room already gives p+2<=E.','The collision p+2=E forces L-p=3, contradicting the actual T carry values.','The original stop, selected index, pairCount, ordered pairs, prior points and strict/equality alternatives are returned verbatim.','No witness is chosen again and no finite supplier is rerun.','The full audit expands every original stop field in premise and conclusion.','No ancestor transport or U12 bound is duplicated.','This is a source-only candidate with no new native/admission claim.']
report={'schema':'p196-paired-stop-third-carry-author-v1','module':m['module'],'status':'PASS_SOURCE_DATA_NATIVE_PENDING','source':pin(s),'audit':pin(a),'checks_passed':len(checks),'findings_count':len(findings),'checks':checks,'findings':findings,'native':0,'provider_original':0,'ref_main':0,'acceptance_claim':False}
(P/'AUTHOR_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'checks':len(checks),'findings':len(findings),'source':pin(s),'audit':pin(a),'report':pin(read('AUTHOR_CHECKS.json'))}))
