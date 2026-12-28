from pathlib import Path
import json,re,hashlib
root=Path(__file__).resolve().parent
packet=root/'packet'
parent_root=Path('/workspace/scratch/audit-return40-next-ports51-source-0001')
checked_root=Path('/workspace/scratch/audit-ten-nine50-redundant-simp-retry-native-0001')
generic_root=Path('/workspace/scratch/audit-nine-zero-low-future-transition-source-0001')
def text(p):return Path(p).read_text()
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def js(o):return json.dumps(o,ensure_ascii=False,indent=2)+'\n'
def header(s,name):
 a=s.index('theorem '+name);b=s.index(' :=',a);return s[a:b]
def typ(h,name):return h[len('theorem '+name):]
def telescope(h,name):return typ(h,name).split(' :\n',1)[0]
def goal(h):return h.split(' :\n',1)[1]
def guards_and_conclusion(g):
 parts=g.split('→\n',12);assert len(parts)==13
 return parts[:12],parts[12]
def strip_outer(s):
 s=s.strip()
 while s.startswith('(') and s.endswith(')'):
  level=0;closes_at_end=True
  for i,c in enumerate(s):
   if c=='(':level+=1
   elif c==')':level-=1
   if level==0 and i!=len(s)-1:closes_at_end=False;break
  if not closes_at_end:break
  s=s[1:-1].strip()
 return s
def split_and(s):
 s=strip_outer(s);level=0
 for i,c in enumerate(s):
  if c in '([{':level+=1
  elif c in ')]}':level-=1
  elif c=='∧' and level==0:return s[:i].strip(),s[i+1:].strip()
 raise ValueError('No top-level conjunction')
def project(s,directions):
 for d in directions:s=split_and(s)[int(d)-1]
 return strip_outer(s)
g=text(generic_root/'NineZeroLowFutureTransition.lean')
ga=text(generic_root/'NineZeroLowFutureTransitionAudit.lean')
a=text(root/'SeventeenOneU26OneReturn40FuturePorts51.lean')
aa=text(root/'SeventeenOneU26OneReturn40FuturePorts51Audit.lean')
p=text(parent_root/'packet/SeventeenOneU26OneReturn40NextPorts51.lean')
pa=text(parent_root/'packet/SeventeenOneU26OneReturn40NextPorts51Audit.lean')
pi=json.loads(text(parent_root/'packet/PUBLIC_INTERFACES.json'))
parent=json.loads(text(parent_root/'PUBLICATION_COMPLETE.json'))
checked=json.loads(text(checked_root/'CHECKED_PUBLICATION_COMPLETE.json'))
provider=text(checked_root/'source/ThreeTwelveTenSamePredecessorReturn.lean')
checks=[]
def check(n,b,details=None):
 checks.append({'name':n,'pass':bool(b),**({'details':details} if details is not None else {})})
 assert b,n
check('immediate-parent-exact-immutable-pair',parent['candidate']['commit']=='d10687772227f66c83b50c2f30c48aa94bb62234' and parent['readback']['commit']=='22899883dba06d47c509e33a7f28e8fedd1b66d8')
check('immediate-parent-source-only',parent['source_only'] and parent['native_attempts']==0)
check('checked-ten-nine-parent-six-passed-stages',checked['all_stages_pass'] and checked['stage_count']==6 and checked['all_column50_seconds']=='797.1953806639926')
prefix=provider[provider.index('private theorem row_bit'):provider.index('private theorem room_after_nonhead')]
check('five-exact-checked-row-copies',prefix in g and len(re.findall(r'^private theorem ',prefix,re.M))==5)
names=['future_ten_nine_zero_low_entry','future_nine_zero_next_low_support']
arglists=[
'q L i hq hB hi hg hB0 hqi hqnext hBl hCl'.split(),
'q L i hq hB hi hg hB0 hC0 hsmall hqi hql hBl hCl'.split()]
generic_interfaces=[]
audit_examples=ga.split('example')[1:]
check('two-complete-generic-audit-examples',len(audit_examples)==2)
for n,args,ex in zip(names,arglists,audit_examples):
 h=header(g,n);atype=ex[:ex.index(' :=')]
 check('generic-literal-type:'+n,typ(h,n)==atype)
 check('generic-exact-argument-application:'+n,
  'P196.Research.NineZeroLowFutureTransition.'+n+' '+' '.join(args) in ex)
 generic_interfaces.append({'endpoint':'P196.Research.NineZeroLowFutureTransition.'+n,'arguments':args,'complete_source_header':h,'complete_literal_audit_type':atype})
an='same_u26_one_return40_future_ports51';pn='same_u26_one_return40_next_ports51'
ah=header(a,an);aah=header(aa,'literal_'+an)
ph=header(p,pn);pah=header(pa,'literal_'+pn)
check('actual50-exact-telescope',telescope(ah,an)==telescope(ph,pn))
check('actual-literal-telescope',telescope(aah,'literal_'+an)==telescope(pah,'literal_'+pn))
pg,pc=guards_and_conclusion(goal(ph));cg,cc=guards_and_conclusion(goal(ah))
plg,plc=guards_and_conclusion(goal(pah));clg,clc=guards_and_conclusion(goal(aah))
check('same-twelve-returned-source-guards',pg==cg)
check('same-twelve-returned-literal-guards',plg==clg)
check('complete-parent-source-first-conjunct',strip_outer(split_and(cc)[0])==strip_outer(pc))
check('complete-parent-literal-first-conjunct',strip_outer(split_and(clc)[0])==strip_outer(plc))
check('same-new-appendix-source-and-audit',split_and(cc)[1]==split_and(clc)[1])
actual_args=pi['actual_arguments']
guard_args='h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40'
call='P196.Research.SeventeenOneU26OneReturn40NextPorts51.'+pn+'\n    '+' '.join(actual_args)+' '+guard_args
check('same-fifty-parent-arguments-and-twelve-guards',a.count(call)==1 and len(actual_args)==50)
check('five-late-guards-remain-conclusions','intro q4215 q4415 u4 q483 q4910' in a and '(q4910' not in telescope(ah,an))
rows49=project(pc,'11112')
current50=project(pc,'12')
check('rows49-projection-reaches-correct-guarded-result',rows49.startswith('Q U L 42=15 → Q U L 44=15 → U 46=4 →') and 'P 49≤13 ∧' in rows49[:150])
check('current50-projection-reaches-correct-guarded-result',current50.startswith('Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →') and '51≤V ∧ 53≤L' in current50[:160])
r49=rows49.split('→',3)[3]
c50=current50.split('→',5)[5]
check('exact-C-low50-projection',project(r49,'221')=='carry (nextColumns (nextColumns (Q U L) L) (L+1)) 50=1')
qcases=project(r49,'222221')
check('exact-Q49-case-projection','Q U L 49=1' in qcases and 'Q U L 49=6' in qcases and 'Q U L 49=10' in qcases and 'Q U L 49=15' in qcases)
check('exact-L53-projection',project(c50,'21')=='53≤L')
check('exact-Q50-nine-projection',project(c50,'222221')=='Q U L 50=9')
check('generic-entry-call12', '(Q U L) L 49 hQ hB (by omega) hcQ hcB q4910 q50 bl50 cl50' in a)
check('generic-support-call14','(Q U L) L 50 hQ hB (by omega) hcQ hcB hcC hsmall q50\n    entry.1 entry.2.2.2.1 entry.2.2.2.2' in a)
check('no-admission-in-current-proof',not re.search(r'\b(sorry|admit|axiom)\b',g+'\n'+a))
check('small-modulus-public-exclusions',all('q (i+1)≠'+str(v) in header(g,names[1]) for v in [3,8,12,17]))
check('q-nine-future-low-carries-retained','carry (nextColumns q L) (i+2)=0' in header(g,names[1]) and 'carry (nextColumns (nextColumns q L) (L+1)) (i+2)=0' in header(g,names[1]))
scalar=[]
for x in range(19):
 for d in range(2):
  for b in range(2):
   for c in range(2):
    k=(x+d)//10;y=(x+1)%10+(9+k)%10;z=y%10+(y+b)%10;small=z%10+(z+c)%10<=9
    scalar.append({'x':x,'d':d,'b':b,'c':c,'k':k,'B':y,'C':z,'small':small})
    if small:
     assert x not in [3,8,12,17]
     if x==9:
      assert y<10 and z<10 and ((k==0 and y==9 and z==9 and b==1 and c==1) or (k==1 and y==0 and z==b))
check('new-zero-low-scalar-port-check',len(scalar)==152,{'assignments':152,'satisfying':sum(r['small'] for r in scalar),'not_a_realizability_claim':True,'historical_enumeration_reruns':0})
files={
'generic/NineZeroLowFutureTransition.lean':g,'generic/NineZeroLowFutureTransitionAudit.lean':ga,
'SeventeenOneU26OneReturn40FuturePorts51.lean':a,'SeventeenOneU26OneReturn40FuturePorts51Audit.lean':aa,
'PUBLIC_INTERFACES.json':js({'schema':1,'generic':generic_interfaces,'actual_endpoint':'P196.Research.SeventeenOneU26OneReturn40FuturePorts51.'+an,'actual_arguments':actual_args,'complete_actual_source_header':ah,'complete_actual_literal_audit_header':aah,'returned_guards':12,'late_guards':5,'new_caller_premises':0}),
'PARENT_PRESERVATION.json':js({'schema':1,'parent_source_header':ph,'parent_literal_audit_header':pah,'complete_first_conjunct_preservation':True,'same_fifty_telescope':True,'same_witnesses':True}),
'EXACT_PRIVATE_COPIES.json':js({'schema':1,'provider_file':'reference/CheckedTenNineGeneric.lean','whole_prefix':prefix,'binding':pin(prefix),'five_complete_private_declarations':True}),
'NEW_SCALAR_PORT_CHECK.json':js({'schema':1,'status':'PASS_BOUNDED_NEW_ZERO_LOW_STATE','rows':scalar,'native_proof':False,'complete_actual_histories':False}),
'SOURCE_SCOPE.json':js({'schema':1,'status':'SOURCE_ONLY_UNCOMPILED_THREE_ENDPOINTS','task':'p196-f86-u26-one-sevenrows49-column50-continuation','owner_agent':468,'basis_fence':4,'immediate_parent':parent['candidate'],'immediate_parent_readback':parent['readback'],'immediate_parent_native_status':'SOURCE_ONLY_UNCOMPILED','checked_ancestor':checked['candidate'],'checked_ancestor_readback':checked['readback'],'current_generic_argument_counts':[12,14],'actual_argument_count':50,'retained_returned_guards':12,'new_caller_premises':0,'full_parent_source_and_literal_preserved':True,'q_only_conditional_carry_preservation':True,'full_APU_invariant':False,'branch_exclusion':False,'current_native_processes':0,'historical_native_reruns':0,'column50_seconds':'797.1953806639926','P196':'UNDECIDED','deduplication_qualification':'No exact matching public supplier in the held NormalSixteen index; not a repository-wide absence claim.'}),
'reference/ParentActual.lean':p,'reference/ParentActualAudit.lean':pa,
'reference/Parent_PUBLIC_INTERFACES.json':text(parent_root/'packet/PUBLIC_INTERFACES.json'),
'reference/Parent_PUBLICATION_COMPLETE.json':text(parent_root/'PUBLICATION_COMPLETE.json'),
'reference/Parent_SOURCE_READBACK.json':text(parent_root/'readback/SOURCE_READBACK.json'),
'reference/CheckedTenNineGeneric.lean':provider,
'reference/CheckedTenNine_PUBLICATION_COMPLETE.json':text(checked_root/'CHECKED_PUBLICATION_COMPLETE.json'),
'reference/CheckedTenNine_LEAN_VERIFICATION.json':text(checked_root/'LEAN_VERIFICATION.json'),
'BUILD_SOURCE_PACKET.py':Path(__file__).read_text()}
for history_name in ['history/BeforeGuardWhitespaceSource.lean.txt','history/BeforeGuardWhitespaceAudit.lean.txt','history/Initial_BUILD_SOURCE_PACKET.py.txt','AUTHOR_GUARD_WHITESPACE_CORRECTION.json']:
 files[history_name]=text(root/history_name)
files['AUTHOR_DATA_REPORT.json']=js({'schema':1,'status':'PASS_CURRENT_BOUNDED_SOURCE_COMPOSITION','passed':len(checks),'failed':0,'checks':checks,'new_scalar_assignments':152,'native_processes':0,'historical_suites_rerun':0})
files['SOURCE_MANIFEST.json']=js({'schema':1,'rows':[{'path':k,**pin(v)} for k,v in sorted(files.items())],'self_excluded':True})
assert not packet.exists()
for name,body in files.items():
 pth=packet/name;pth.parent.mkdir(parents=True,exist_ok=True);pth.write_text(body)
(root/'FILES.json').write_text(js(files))
print(js({'files':len(files),'checks':len(checks),'source':pin(g),'audit':pin(ga),'actual':pin(a),'actual_audit':pin(aa),'native_processes':0}))
