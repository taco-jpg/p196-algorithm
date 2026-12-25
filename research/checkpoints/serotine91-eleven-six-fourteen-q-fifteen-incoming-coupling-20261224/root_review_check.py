from pathlib import Path
import hashlib,json,re
B=Path('/workspace/scratch/ab208c869d0b/research_cache')
D=B/'q_fifteen_incoming_coupling'
s=(D/'ElevenSixFourteenQFifteenIncomingCoupling.lean.txt').read_text()
a=(D/'ImportedAudit.lean.txt').read_text()
m=json.loads((D/'ENDPOINTS.json').read_text())
six=(B/'original_sixth_coupling_f5/actual-files/P196/Direct196Nongrowth/ElevenSixFourteenSixthCoupling.lean').read_text()
inc=(B/'original_incoming_seventh_r2_7510/actual-files/P196/Direct196Nongrowth/ElevenSixFourteenIncomingSeventh.lean').read_text()
checks=[]
def check(name, value):
    assert value,name
    checks.append({'name':name,'passed':True})
def declaration(text,name):
    start=text.index('theorem '+name+'\n')
    return text[start:text.index(':= by',start)]
def helper(text,name):
    start=text.index('private theorem '+name+' ')
    return text[start:text.index('\n\n',start)]
decl=declaration(s,'actual196_q15_incoming_coupling')
old=declaration(six,'actual196_six_fourteen_future_sixth')
head,conclusion=decl.split(' :\n',1)
oldhead,oldconclusion=old.split(' :\n',1)
check('final source pin',hashlib.sha256(s.encode()).hexdigest()=='d8bc7e1a87bbb710c5f67c82e5a270578490be38fc00bc7a400263fc7429d203')
check('full1 audit pin',hashlib.sha256(a.encode()).hexdigest()=='985a0242e516741ff0b14ec3c22dcccd2c60f42e7f37dc7e230ca71b8696c287')
check('genuine Sixth source pin',hashlib.sha256(six.encode()).hexdigest()=='318faa1e504672c9b7bb291571d5b1ec4258f38b510c3259d4f9e8ddebc02d0e')
check('genuine Incoming R2 source pin',hashlib.sha256(inc.encode()).hexdigest()=='a103dde3298c97cb8708f78f44b205a09044bde07be3a27df95c86dad74c0055')
check('original public premises byte-identical',head.split('\n',1)[1]==oldhead.split('\n',1)[1])
check('entire Sixth sixteen-clause conclusion literal',oldconclusion.strip() in conclusion)
check('entire Incoming current-only conclusion literal',declaration(inc,'actual196_seventh_restriction').split(' :\n',1)[1].strip() in conclusion)
check('exact accepted project imports',re.findall(r'^import (.+)$',s,re.M)==['P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh','P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling'])
check('sole public endpoint',re.findall(r'^theorem (\w+)',s,re.M)==['actual196_q15_incoming_coupling'])
check('back transition helper copied from accepted source',helper(s,'back_equation')==helper(six,'back_equation'))
check('NG emission helper copied from accepted source',helper(s,'ng_emission')==helper(six,'ng_emission'))
check('actual incoming width supplies interior index','have hIncoming := ElevenSixFourteenIncomingSeventh.actual196_seventh_restriction' in s and 'obtain ⟨hWidth,hIncomingCases⟩ := hIncoming' in s)
check('original current prefix, not another witness','[1,7,15,11,6,14]' in head and 'let u := columnSum d L' in s)
check('Q15 implication is a conclusion','Q 5 = 15' not in head and 'intro hQ15' in s)
check('entire parents returned before new implication','refine ⟨hSixth,hIncoming,?_⟩' in s)
check('same actual rows throughout',all(x in s for x in ['let T := nextColumns u L','let R := nextColumns T L','let Q := nextColumns R L']))
check('three actual bit bounds',all(x in s for x in ['have hEta := carry_bounded u','have hTheta := carry_bounded T','have hPhi := carry_bounded R']))
check('all three actual reflected recurrences',all('back_equation '+x+' L 6' in s for x in ['u','T','R']))
check('all three actual NG emissions',all('ng_emission '+x+' L 6' in s for x in ['u','T','R']))
check('all five small scalar arguments present',all('private theorem scalar_'+x in s for x in ['zero_impossible','one_profile','two_profile','three_profile','nine_profile']))
check('redundant private bounds retained with underscore', '(_he : eta ≤ 1) (_ht : theta ≤ 1) (hp : phi ≤ 1)' in s)
check('full public theorem type in imported example',decl.replace('theorem actual196_q15_incoming_coupling','example',1).rstrip() in a)
expected=m['audit_header']+'\n'.join(m['type_examples'])+'\n'+'\n'.join('#print axioms '+x for x in m['endpoints'])+'\n'
check('complete imported audit regenerated',expected==a)
check('no holes, new axioms or native shortcuts',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b',s))
check('same strict source options',all(x in s for x in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']))
findings=[
 {'statement':'Q5=14+2*Tback6+Rback6 with both actual bits <=1; Q5=15 forces Tback6=0,Rback6=1.','assessment':'Correct scalar deduction from the retained Sixth identity.'},
 {'statement':'The current coefficient u5=14 forces low_u6=1 using the actual low carry bound.','assessment':'Correct, irrespective of the preceding low carry value.'},
 {'statement':'Accepted incoming current-only restriction gives L>=10 and u6<=3 or u6=9.','assessment':'Correct use of accepted source; no age or preimage witness is added to the public premises.'},
 {'statement':'T6=(u6+1)%10+(u6+eta)%10; R6=T6%10+(T6+theta)%10; Q6=(R6+1)%10+(R6+phi)%10.','assessment':'Correct actual NG emission equations for u,T,R.'},
 {'statement':'0=(u6+eta)/10; 0=(T6+theta)/10; 1=(R6+phi)/10.','assessment':'Correct actual reflected recurrences. Their bits remain correlated by the same rows.'},
 {'statement':'T6<=9 and 9<=R6<=18 imply low_T7=0 and low_R7=1.','assessment':'Correct low carry transitions; R upper bound comes from admissibility.'},
 {'statement':'u6=0 gives T6<=2,R6<=5, contradicting R6+phi>=10.','assessment':'Correct exclusion without an inverse or orbit enumeration.'},
 {'statement':'u6=1 gives T6=3+eta,R6=6+2eta+theta; R6+phi>=10 forces eta=theta=phi=1, hence T6=4,R6=9,Q6=0.','assessment':'Correct. All seven correlated conclusions, including low_u7=0, are retained.'},
 {'statement':'u6=2 gives T6=5+eta,R6=10+2eta+theta,Q6=1+4eta+2theta+phi,low_u7=0.','assessment':'Correct using coefficient ranges5..6 and10..13.'},
 {'statement':'u6=3 gives T6=7+eta,R6=14+2eta+theta,Q6=9+4eta+2theta+phi,low_u7=0.','assessment':'Correct using coefficient ranges7..8 and14..17.'},
 {'statement':'u6=9 gives eta=theta=0,T6=9,R6=18,Q6=17+phi,low_u7=1.','assessment':'Correct. Reflected zero equations force eta/theta; their upper-bound premises are mathematically redundant but retained.'},
 {'statement':'Entire Sixth16 and Incoming current-only2 are literal first conjuncts of the new endpoint.','assessment':'No parent conclusion is dropped. Public actual premises remain byte-identical to SixthCoupling.'},
 {'statement':'Source contains no proof escapes; the audit checks the entire full1 proposition.','assessment':'Static source/API review only. Original strict Lean compilation, same-object replay and allowed-axiom audit remain mandatory.'}
]
def pin(data):return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob':hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()}
out={'status':'PASS_INDEPENDENT_STATIC_SOURCE_API_REVIEW_NOT_NATIVE_ACCEPTANCE','author':'root','source_author':'direct196_frontier','checks':checks,'check_count':len(checks),'mathematical_findings':findings,'finding_count':len(findings),'source':pin(s.encode()),'audit':pin(a.encode()),'native_executions':0,'new_inverse_orbit_enumerations':0,'accepted_dependencies':['413b75e028fe7e4efeb2606bb2b12b9d457e1e68','cfc954eccd5f9a6c1f23fba4f00ab9194cba762e']}
data=(json.dumps(out,indent=2,ensure_ascii=False)+'\n').encode()
(D/'root_source_review.json').write_bytes(data)
print(json.dumps({'checks':len(checks),'findings':len(findings),'review':pin(data)}))
