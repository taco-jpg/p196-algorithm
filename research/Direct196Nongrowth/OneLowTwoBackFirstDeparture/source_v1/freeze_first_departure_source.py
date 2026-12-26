from pathlib import Path
import re,json,hashlib
R=Path('/workspace/scratch/ab208c869d0b');D=R/'research_cache/first_departure_reduced';S=(D/'OneLowTwoBackFirstDeparture.lean').read_text();N=(R/'research_cache/one_low_two_back_nine_corridor/OneLowTwoBackNineCorridor.lean').read_text();B=(R/'research_cache/one_low_two_back_native/attempt2/work/P196/Direct196Nongrowth/OneLowTwoBackBoundary.lean').read_text()
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def write(n,v):p=D/n;p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n');return pin(p.read_bytes())
def definition(s,name):return re.search(r'def '+name+r'\b.*? : Prop :=\n(.*?)(?=\n\n)',s,re.S).group(1)
frame=definition(N,'Frame');rows=definition(B,'BoundaryRows')
def subst(s,m):return re.sub(r'\b('+'|'.join(m)+r')\b',lambda q:m[q.group(0)],s)
def expand(t):
 t=re.sub(r'Frame e u E L (i|j|start) (1|b|8)',lambda m:'('+subst(frame,{'i':'('+m.group(1)+')','base':'('+m.group(2)+')'})+')',t)
 term='BoundaryRows (u j) (T j) (R j) (Q j)\n        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))'
 return t.replace(term,'('+subst(rows,dict(x='(u j)',y='(T j)',z='(R j)',q='(Q j)',eta='(carry u (L-(j+1)))',theta='(carry T (L-(j+1)))',phi='(carry R (L-(j+1)))'))+')')
names=['physical_matched_one_no_eight','first_non_nine_reduced'];args=[['e','u','E','L','i','he','hu','hEL','heg','heu','hi0','hRoom','hU0','hT0','hR0','hFrame','hNine','hNextCover'],json.loads((R/'research_cache/one_low_two_back_nine_corridor/ENDPOINTS.json').read_text())[2]['argument_names']]
endpoints=[];audit='import P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n'
for name,aa in zip(names,args):
 t=re.search(r'theorem '+name+r'\b(.*?) := by',S,re.S).group(1);full=expand(t);assert not re.search(r'\b(?:Frame|BoundaryRows)\b',full)
 endpoints.append(dict(name=name,arguments=len(aa),argument_names=aa,source_type=t,full_type=full));audit+='\nexample'+full+' := by\n  exact '+name+' '+' '.join(aa)+'\n\n#print axioms '+name+'\n'
(D/'ImportedAudit.lean').write_text(audit);write('ENDPOINTS.json',endpoints)
contexts={}
for n,p in [('Boundary','research_cache/one_low_two_back_native/attempt2/work/P196/Direct196Nongrowth/OneLowTwoBackBoundary.lean'),('Nine','research_cache/one_low_two_back_nine_corridor/OneLowTwoBackNineCorridor.lean'),('Eight','research_cache/u8_departure/OneLowTwoBackEightDeparture.lean.txt'),('Odd','research_cache/one_low_two_back_odd_departure/OneLowTwoBackOddDeparture.lean.txt')]:
 b=(R/p).read_bytes();contexts[n]=dict(path=p,**pin(b))
helpers=[]
for n in ['back_equation','growth_identity']:
 pattern=r'private theorem '+n+r'\b.*?(?=\nprivate theorem|\ntheorem|\nend )';new=re.search(pattern,S,re.S).group(0).strip();old=re.search(pattern,N,re.S).group(0).strip();assert new==old;helpers.append(dict(name=n,bytes=len(new.encode()),literal_nine_reuse=True))
assert len(re.findall(r'^theorem ',S,re.M))==2 and not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',S)
checks={'schema':'p196-first-departure-source-check-v1','status':'SOURCE_SPECIFICATION_AND_LITERAL_REUSE_CHECKED_NATIVE_PENDING','public_endpoints':2,'full_argument_counts':[len(a) for a in args],'literal_private_reuse':helpers,'explicit_hypotheses':['point i+1<E','finite selected<E','SAME e/u and E/L','actual prefix and selected witness retained'],'context_pins':contexts,'source':pin(S.encode()),'audit':pin(audit.encode()),'new_mathematics':['At odd-base1 U8, SAME growing history forces current E7/16.','The next low011/back001 point forces U3, contradicting next growth from E7/16.','Combine with Odd noSix and Nine finite witness: strict first departure is base8/U8 or base1/U4; selected equality U8 remains.'],'native_processes':0,'independent_review_pending':True}
write('SOURCE_CHECK.json',checks);files={}
for name in ['OneLowTwoBackFirstDeparture.lean','ImportedAudit.lean','ENDPOINTS.json','SOURCE_CHECK.json']:
 b=(D/name).read_bytes();files[name]=dict(content=b.decode(),**pin(b))
packet=dict(schema='p196-one-low-two-back-first-departure-source-packet-v1',status='SOURCE_ONLY_UNCOMPILED',module='P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture',source=pin(S.encode()),audit=pin(audit.encode()),full_endpoints=2,contexts=contexts,files=files,dependent_originals={'Nine':'ADMITTED203','Eight':'NATIVE3_PASS_ORIGINAL_REVIEW_PENDING','Odd':'NATIVE3_PASS_ORIGINAL_REVIEW_PENDING'},native_processes=0)
pp=write('SOURCE_PACKET.json',packet);print(json.dumps({'source':packet['source'],'audit':packet['audit'],'packet':pp,'full_endpoints':2,'arguments':[len(a) for a in args]}))
