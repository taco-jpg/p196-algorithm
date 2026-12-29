import json,hashlib,re,pathlib,sys
ROOT=pathlib.Path('/workspace/scratch/p196-388-NOPQ-compatibility-native-v111/growing-B/original8')
I=json.loads((ROOT/'AUTHOR_INPUT_R1.json').read_text())
checks=[]
def pin(x):
 b=x.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def ck(label,condition,evidence=None):
 rec={'id':len(checks)+1,'label':label,'pass':bool(condition)}
 if evidence is not None:rec['evidence']=evidence
 checks.append(rec)
 if not condition:
  fail={'status':'FAILED_SOURCE_COMPARISON','checks':checks,'source':I['source_pin'],'audit':I['audit_pin'],'native':0}
  (ROOT/'AUTHOR_FAILURE.json').write_text(json.dumps(fail,ensure_ascii=False,indent=2)+'\n')
  raise AssertionError(label)
def ws(x):return ' '.join(x.split())
PAIRS={'(':')','[':']','{':'}','⟨':'⟩'}
def positions(x,needle):
 stack=[];out=[];j=0
 while j<len(x):
  c=x[j]
  if not stack and x.startswith(needle,j):out.append(j)
  if c in PAIRS:stack.append(PAIRS[c])
  elif c in PAIRS.values():
   if not stack or stack.pop()!=c:raise ValueError('unbalanced expression')
  j+=1
 if stack:raise ValueError('unclosed expression')
 return out
def unparen(x):
 x=x.strip()
 while x.startswith('('):
  depth=0;end=None
  for j,c in enumerate(x):
   if c=='(':depth+=1
   if c==')':
    depth-=1
    if depth==0:end=j;break
  if end!=len(x)-1:break
  x=x[1:-1].strip()
 return x
def split_top(x,needle):
 p=positions(x,needle);out=[];a=0
 for b in p:out.append(x[a:b].strip());a=b+len(needle)
 out.append(x[a:].strip());return out
def conj(x):return split_top(unparen(x),'∧')
def decl(s,n,kind='theorem'):
 m=re.search(r'^'+kind+r'\s+'+re.escape(n)+r'\b',s,re.M)
 if not m:raise ValueError('missing '+n)
 rest=s[m.start():];z=re.search(r'\n(?:theorem|def|end)\b',rest)
 return rest[:z.start() if z else len(rest)].strip()
def signature(s,n,kind='theorem'):
 d=decl(s,n,kind);return d[len(kind)+1+len(n):d.index(':=')].strip()
def body(s,n,kind='theorem'):
 d=decl(s,n,kind);return d[d.index(':=')+2:].strip()
def binders(sig):
 x=sig.strip();out=[]
 while x and x[0] in '({[':
  opening=x[0];closing=PAIRS[opening];stack=[closing];j=1
  while stack:
   c=x[j]
   if c in PAIRS:stack.append(PAIRS[c])
   elif c in PAIRS.values():
    if stack.pop()!=c:raise ValueError('bad binder')
   j+=1
  b=x[1:j-1];colon=positions(b,':')[0]
  typ=b[colon+1:].strip()
  for n in b[:colon].split():out.append((n,typ))
  x=x[j:].strip()
 if not x.startswith(':'):raise ValueError('missing result colon')
 return out,x[1:].strip()
def existential(x):
 x=unparen(x)
 if not x.startswith('∃'):raise ValueError('not existential')
 k=positions(x,',')[0];return x[1:k].strip(),x[k+1:].strip()
def atoms(x):
 stack=[];out=[];a=None
 for j,c in enumerate(x):
  if a is None and not c.isspace():a=j
  if c in PAIRS:stack.append(PAIRS[c])
  elif c in PAIRS.values():
   if not stack or stack.pop()!=c:raise ValueError('bad operand nesting')
  if c.isspace() and not stack and a is not None:out.append(x[a:j]);a=None
 if a is not None:out.append(x[a:])
 if stack:raise ValueError('unclosed operand')
 return out
S=I['source'];A=I['audit'];P=I['parent'];H=I['native_helper'];L=I['ledger']
for key,text in [('source',S),('audit',A),('parent',P),('native_helper',H)]:
 ck('exact '+key+' bytes',pin(text)==I[key+'_pin'],I[key+'_pin'])
ck('new source reads literal frozen file',(ROOT/'SOURCE.lean').read_text()==S)
ck('new audit reads literal frozen file',(ROOT/'AUDIT.lean').read_text()==A)
ck('source-only explicit qualification','SOURCE_ONLY_UNCOMPILED' in S and I['original8_native_calls']==0)
ck('no proof placeholders',not re.search(r'\b(?:sorry|admit|axiom)\b',S))
ck('only intended two imports',re.findall(r'^import\s+(\S+)',S,re.M)==['P196.Direct196Nongrowth.K3NotNineFifteenSixteenFirstJBCompatibility','P196.Direct196Nongrowth.NOPQGrowingBCompatibility'])
ck('public declarations exactly two',re.findall(r'^theorem\s+(\w+)',S,re.M)==[L['new_local'],L['new_global']])
ck('new definition exactly one',re.findall(r'^def\s+(\w+)',S,re.M)==[L['new_def']])
local_sig=signature(S,L['new_local']);global_sig=signature(S,L['new_global'])
lb,lr=binders(local_sig);gb,gr=binders(global_sig)
ck('full4 local binders',[n for n,t in lb]==['t','L','p','hChain'])
ck('local4 exact types',[ws(t) for n,t in lb]==['Nat','Nat','Nat → Nat','ActualFirstJBCompatibleChain t L p'])
ck('local retains whole parent result',ws(lr)=='ActualFirstJBCompatibleChain t L p ∧ ActualFirstJGrowingBContractedChain t L p')
ck('full8 original global binders',[n for n,t in gb]==['t','ell','W','d','e','g','hCommon','hK3'])
old_sig=signature(P,L['old_global'])
ck('whole global public type exact additive inverse',global_sig.replace(L['new_last'],L['old_last'])==old_sig)
ck('one final conclusion strengthening',global_sig.count(L['new_last'])==1)
ob,ox=existential(body(P,L['old_def'],'def'));nb,nx=existential(body(S,L['new_def'],'def'))
ck('outer existential binder block literal',ob==nb)
outer_names=[n for n,t in binders(ob+' : True')[0]]
ck('same outer14 names',outer_names==I['outer_witnesses'])
np=conj(nx)
ck('new outer has exactly two conjuncts',len(np)==2)
ck('whole old outer payload literal',unparen(np[0])==unparen(ox))
op=conj(ox)
ck('parent outer grouped fields retained',len(op)==2)
old_arrow=split_top(unparen(op[1]),'→')
new_arrow=split_top(unparen(np[1]),'→')
ck('same first-I antecedent',len(old_arrow)==2 and len(new_arrow)==2 and old_arrow[0]==new_arrow[0])
ib,ix=existential(old_arrow[1]);jb,jx=existential(new_arrow[1])
ck('inner existential binder block literal',ib==jb)
inner_names=[n for n,t in binders(ib+' : True')[0]]
ck('same selected inner14',inner_names==I['inner_witnesses'])
jp=conj(jx)
ck('inner new tuple two parts',len(jp)==2)
ck('whole old selected payload literal',unparen(jp[0])==unparen(ix))
ck('new conditional block matches saved hash',pin(np[1])==L['new_conditional_type_pin'])
ixparts=conj(ix);fields=conj(ixparts[0])
ck('retained selected core65',len(fields)==65)
local_body=body(S,L['new_local'])
names_match=re.search(r'obtain\s+⟨([^⟨⟩]+)⟩\s*:=\s*hInner\b',local_body)
names=[x.strip() for x in names_match.group(1).split(',')]
ck('core65 destructuring arity',len(names)==65)
field_map=dict(zip(names,fields))
expected_fields={
'hNewNCols':'(∀ i, i < E → nextColumns (columnSum n F) F i = columnSum m E i)',
'hNewNPair':'(wordPrefix (columnSum m E) 6, wordPrefix (columnSum n F) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs',
'hNewNZero':'carry (columnSum n F) F = 0','hFWidth':'F = E',
'hNewOCols':'(∀ i, i < F → nextColumns (columnSum o G) G i = columnSum n F i)',
'hNewOPair':'(wordPrefix (columnSum n F) 6, wordPrefix (columnSum o G) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs',
'hNewPCols':'(∀ i, i < G → nextColumns (columnSum p0 H0) H0 i = columnSum o G i)',
'hNewPPair':'(wordPrefix (columnSum o G) 6, wordPrefix (columnSum p0 H0) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs',
'hH0Width':'H0 + 1 = F',
'hNewQCols':'(∀ i, i < H0 → nextColumns (columnSum q0 I0) I0 i = columnSum p0 H0 i)',
'hNewQPair':'(wordPrefix (columnSum p0 H0) 6, wordPrefix (columnSum q0 I0) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateQCuts.survivingPQPairs',
'hI021':'21 ≤ I0'
}
for n,t in expected_fields.items():ck('retained exact field '+n,ws(unparen(field_map[n]))==ws(unparen(t)),{'type':field_map[n]})
for n,age,d,w in [('hqAt',14,'q0','I0'),('hpAt',13,'p0','H0'),('hoAt',12,'o','G'),('hnAt',11,'n','F')]:
 ck('canonical clock '+n,ws(field_map[n])==f'Canonical (orbit 196 ((t - 6) - {age})) {d} {w}')
ck('no witness resampling','canonical_exists' not in local_body and 'orbit_positive' not in local_body)
ck('same selected witnesses extracted','obtain ⟨'+', '.join(I['inner_witnesses'])+', hInnerAndProfile⟩ := hFirstB hFirst' in local_body)
ck('whole selected payload saved','have hInnerOriginal := hInnerAndProfile' in local_body)
ck('whole outer payload saved','have hAllOriginal := hAll' in local_body)
ck('same selected tuple returned','exact ⟨'+', '.join(I['inner_witnesses'])+', hInnerOriginal, hGrowthProfile⟩' in local_body)
ck('whole source parent returned','exact ⟨hOriginal, '+', '.join(I['outer_witnesses'])+', hAllOriginal, hNew⟩' in local_body)
fb,fr=binders(signature(I['foundation']['declaration'],'canonical_admissible'))
ck('Foundation full4 explicit API',[n for n,t in fb]==['n','d','L','hc'])
canon_calls=re.findall(r'NormalizationBridge\.canonical_admissible ([^\n]+)',local_body)
expected_canon=[f'(orbit 196 ((t - 6) - {age})) {d} {w} {n}' for n,age,d,w in [('hqAt',14,'q0','I0'),('hpAt',13,'p0','H0'),('hoAt',12,'o','G'),('hnAt',11,'n','F')]]
ck('exact four canonical calls',len(canon_calls)==4)
for k,(a,e) in enumerate(zip(canon_calls,expected_canon)):
 ck('canonical call '+str(k)+' all4 operands',atoms(a)==atoms(e),{'arguments':atoms(a)})
hb,hr=binders(signature(H,'retained_B_growing_Q_sixth_profiles'))
expected_hnames=['q','p','o','n','m','N','hq','hp','ho','hn','hN','hQGrow','hPZero','hOGrow','hNZero','hQP','hPO','hON','hNM','hPQ','hOP','hNO','hMN','hB']
ck('accepted helper full24 API',[n for n,t in hb]==expected_hnames)
marker='P196.Direct196Nongrowth.NOPQGrowingBCompatibility.retained_B_growing_Q_sixth_profiles'
call=local_body.split(marker,1)[1].split('\n      simpa only',1)[0].strip()
actual_args=atoms(call)
expected_args=['(columnSum q0 I0)','(columnSum p0 H0)','(columnSum o G)','(columnSum n F)','(columnSum m E)','I0','hAdmQ','hAdmP','hAdmO','hAdmN','(by omega)','hQGrow','(by simpa only [hQWidth] using hPhaseP.2.1)','(by simpa only [hQWidth, hPhaseP.2.2] using hOGrow)','(by simpa only [hFExact] using hNewNZero)','(by intro i hi; exact hNewQCols i (by omega))','(by intro i hi; simpa only [hQWidth] using hNewPCols i (by omega))','(by intro i hi; simpa only [hQWidth, hPhaseP.2.2] using hNewOCols i (by omega))','(by intro i hi; simpa only [hFExact] using hNewNCols i (by omega))','hNewQPair','hNewPPair','hNewOPair','hNewNPair','hB']
ck('full24 supplied operands',len(actual_args)==24)
for n,a,e in zip(expected_hnames,actual_args,expected_args):ck('helper operand '+n,ws(a)==ws(e),{'actual':a,'formal_type':dict(hb)[n]})
phaseP=split_top(unparen(field_map['hNewPPhase']),'∨')
phaseO=split_top(unparen(field_map['hNewOPhase']),'∨')
phaseQ=split_top(unparen(field_map['hNewQPhase']),'∨')
ck('P has both old phases',len(phaseP)==2)
ck('O has both old phases',len(phaseO)==2)
ck('Q has three old phases',len(phaseQ)==3)
p8=conj(phaseP[1]);o17=conj(phaseO[1]);q17=conj(phaseQ[2])
for label,a,e in [
 ('P phase Oouter',p8[0],'columnSum o G 0 = 17'),
 ('P phase Pzero',p8[2],'carry (columnSum p0 H0) H0 = 0'),
 ('P phase equal width',p8[3],'H0 = G'),
 ('O phase growth',o17[1],'carry (columnSum o G) G = 1'),
 ('Q phase growth',q17[2],'carry (columnSum q0 I0) I0 = 1'),
 ('Q phase width',q17[3],'I0 + 1 = H0')]:
 ck(label,ws(a)==ws(e),a)
for j in [0,1]:ck('Q zero phase '+str(j)+' elimination',ws(conj(phaseQ[j])[2])=='carry (columnSum q0 I0) I0 = 0')
ck('strict room derived from retained21','(by omega) hQGrow' in call and ws(field_map['hI021'])=='21 ≤ I0')
ck('B outer from same prefix','congrArg (fun xs : List Nat => xs.getD 0 0) hB' in local_body)
ck('width proof is exact inherited equality','have hFExact : I0 + 2 = F := by omega' in local_body)
ck('tail rewrite only accepted Q width','simpa only [hQWidth] using hNewProfile.2' in local_body)
conds=split_top(unparen(jp[1]),'→')
ck('exact two conclusion-side conditions',len(conds)==3 and ws(conds[0])=='wordPrefix (columnSum p0 H0) 6 = [8,14,13,9,4,2]' and ws(conds[1])=='carry (columnSum q0 I0) I0 = 1')
out=conj(conds[2])
expected_out=['columnSum q0 I0 5 = 0','columnSum q0 I0 6 = 9','carry (columnSum q0 I0) 6 = 0','carry (columnSum q0 I0) 7 = 0','carry (columnSum q0 I0) (I0 - 5) = 0','carry (columnSum q0 I0) (I0 - 6) = 1','carry (columnSum q0 I0) (I0 - 7) = 1','columnSum p0 H0 6 = 10','carry (columnSum o G) 7 = 0','carry (columnSum o G) (H0 - 6) = 0','columnSum o G 6 = carry (columnSum p0 H0) (H0 - 7)','columnSum n F 6 = 5 + carry (columnSum p0 H0) (H0 - 7)']
ck('new tail has exactly12 fields',len(out)==12)
for j,(a,e) in enumerate(zip(out,expected_out)):ck('new correlated field '+str(j),ws(a)==ws(e),a)
ck('beta remains symbolic',all(ws(a) not in ['carry (columnSum p0 H0) (H0 - 7) = 0','carry (columnSum p0 H0) (H0 - 7) = 1'] for a in out))
global_body=body(S,L['new_global'])
ck('old global full8 call literal',L['old_namespace']+'.'+L['old_global']+'\n      t ell W d e g hCommon hK3' in global_body)
ck('new local full4 call literal','actual_chain_growing_B_contraction t L p hPrevious.2' in global_body)
ck('whole old global final pair returned','exact ⟨hPrevious, hNew.2⟩' in global_body)
obt=re.search(r'obtain ⟨(hResult0[^⟨⟩]+)⟩ := hAll',global_body)
got=[x.strip() for x in obt.group(1).split(',')]
ck('global32 destructuring exact',got==['hResult'+str(i) for i in range(32)])
ref=re.search(r'refine ⟨hHead, p, L, ([^⟨⟩]+)⟩',global_body)
gotref=[x.strip() for x in ref.group(1).split(',')]
ck('global first31 preserved',gotref==['hResult'+str(i) for i in range(31)]+['?_'])
exs=list(re.finditer(r'^example\b',A,re.M));ck('two complete imported examples',len(exs)==2)
for j,(name,sig,args) in enumerate([(L['new_local'],local_sig,'t L p hChain'),(L['new_global'],global_sig,'t ell W d e g hCommon hK3')]):
 start=exs[j].end();end=A.index(':= by',start)
 ck('audit literal full type '+name,A[start:end].strip()==sig)
 tail=A[end:A.index('#print axioms',end)]
 ck('audit full application '+name,ws(tail)==':= by exact '+L['new_namespace']+'.'+name+' '+args)
 ck('fully qualified query '+name,A.count('#print axioms '+L['new_namespace']+'.'+name)==1)
ck('old repair remains externally qualified',I['parent_repair']['old_author174_omitted_explicit_canonical_arguments'] and I['parent_repair']['native_attempts']==0)
ck('one completed selected comparison after two reader failures',I['author_comparisons_before_this']==2 and I['selected_complete_comparisons_before_this']==0 and I['old_proof_replays']==0)
ck('existing physical beta0 remains a limitation',I['mathematical_limits']['beta_free'] and not I['mathematical_limits']['growing_Q_branch_closed'])
ck('family no reset',abs(I['native_family']['total_seconds']+I['native_family']['remaining_seconds']-300)<1e-9 and not I['native_family']['reset'])
report={'schema':'p196-388-growing-B-original8-author-report-v1','status':'PASS_SOURCE_ONLY_COMPARISON','checks':checks,'check_count':len(checks),'manual_findings':I['manual_findings'],'manual_finding_count':len(I['manual_findings']),'source':I['source_pin'],'audit':I['audit_pin'],'parent':I['parent_pin'],'parent_repair':I['parent_repair'],'source_operands':52,'audit_operands':12,'new_field_count':12,'whole_selected_core_fields':65,'same_outer_witnesses':14,'same_selected_witnesses':14,'old_native_family':I['native_family'],'new_native_calls':0,'old_replays':0,'comparison_runs':3,'successful_comparisons':1,'reader_failures':2,'candidate_source_edits':0,'candidate_audit_edits':0,'failures':2,'limits':I['mathematical_limits'],'claim':'p196-root370-NOPQ-growing-B-sixth-contraction/f1'}
out=json.dumps(report,ensure_ascii=False,indent=2)+'\n'
(ROOT/'AUTHOR_REPORT.json').write_text(out)
print(json.dumps({'status':report['status'],'checks':len(checks),'manual_findings':len(I['manual_findings']),'report_pin':pin(out),'source_operands':52,'audit_operands':12,'native':0}))
