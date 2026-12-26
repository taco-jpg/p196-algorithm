"""Check only supplied literal rows and exact cached API text. No search or native."""
from pathlib import Path
import hashlib,json
H=Path(__file__).resolve().parent
C=H.parent
checks=[]
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
  'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def ck(name,yes):
 assert yes,name
 checks.append({'name':name,'status':'PASS'})
raw=(H/'DERIVATION.md').read_text(); supplied_raw=(H/'SUPPLIED_ROW_SUBSTITUTIONS.json').read_text()
ck('Exact proposed derivation',pin(raw)['bytes']==3415 and pin(raw)['sha256']=='46aedcc60309f0b7b49b3f2cba9eade81fa718edc9accf0fdd80d0cb1b37b2e6')
ck('Exact supplied rows record',pin(supplied_raw)['bytes']==2910 and pin(supplied_raw)['sha256']=='7c1bb3d6a1a1c11fd9206ac110bb7f9c281d9a2c026fe36aacb87ef7af2a6af1')
supplied=json.loads(supplied_raw)
literal=[[5,11,2,5,0,0,1],[5,11,3,6,0,1,0],[5,11,3,7,0,1,1],
 [5,12,4,9,1,0,1],[6,13,7,14,0,1,0],[6,13,7,15,0,1,1],[6,14,8,16,1,0,0]]
ck('Seven supplied rows and no generated candidates',[x['supplied_row'] for x in supplied['checks']]==literal and supplied['row_count']==7)
cover={5,6,7,9,14,15,16}
for n,(u,t,r,q,eta,theta,phi) in enumerate(literal):
 statements={
  'U reflected quotient':(u+eta)//10==0,
  'T reflected quotient':(t+theta)//10==1,
  'R reflected quotient':(r+phi)//10==0,
  'actual U-to-T emission':t==(u+1)%10+(u+eta)%10,
  'actual T-to-R emission':r==t%10+(t+theta)%10,
  'actual R-to-Q emission':q==r%10+(r+phi)%10,
  'inherited FourTail cover':q in cover,
  'three next low carries':((u+1)//10,t//10,r//10)==(0,1,0),
  'actual bit and coefficient bounds':all(x in (0,1) for x in [eta,theta,phi]) and all(0<=x<=18 for x in [u,t,r,q])}
 for name,yes in statements.items():ck(f'Literal row{n}: {name}',yes)
five_path=C/'swapped_r_nine_run/ElevenSixFourteenSwappedRNineRun.lean.txt'
ordinary_path=C/'swapped_r_nine_run/context/OrdinaryNinePrefixR1.lean.txt'
four_path=C/'frozen17_repair_diagnostic/work/P196/Direct196Nongrowth/Q1127161716FourTailStep.lean'
five=five_path.read_text();ordinary=ordinary_path.read_text();four=four_path.read_text()
ck('Final previously reviewed full3 source exact',pin(five)['bytes']==51722 and pin(five)['sha256']=='b152915a56d9e3a3963c3b0df4547edf98c01955965d82bb2538b5981dd16446')
ck('Accepted ordinary prefix R1 source exact',pin(ordinary)['bytes']==3782 and pin(ordinary)['sha256']=='701aa35aeeb9f470d92f6257930117f9adcd34041a5c8505bc6d4b45e930ec8b')
plan=json.loads((C/'frozen17_r3_controller/BASELINE_RESTORATION_PLAN.json').read_text())
four_id=plan['exact_expected_prepared_dependencies']['P196.Direct196Nongrowth.Q1127161716FourTailStep']
ck('FourTail exact accepted source identity',pin(four)['sha256']==four_id['source_sha256'])
five_def=five[five.index('def FiveFollowingProfile'):five.index('theorem same_rows_swapped_r_five_following')]
ports=ordinary[ordinary.index('def OrdinaryNinePorts'):ordinary.index('private theorem step_from_ports')]
four_header=four[four.index('theorem growth_two_nongrowths_four_tail_step'):four.index(' := by',four.index('theorem growth_two_nongrowths_four_tail_step'))]
for name,phrase in [
 ('same shifted index','let j := (i+1)+1'),
 ('exact A/E/U values','a j=14 ∧ e j=4 ∧ u j=10'),
 ('full Q ports and profile retained','OrdinaryNinePorts Q L j ∧ OrdinaryNineStepProfile Q L j'),
 ('outgoing next lows','carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0'),
 ('Q2/Q4 actual cut correlations','eta=0 ∧ T j=0 ∧ phi=0 ∧ R j=1+theta'),
 ('Q value alias','Q j=2+2*theta')]:ck('FiveFollowing API: '+name,phrase in five_def)
for name,phrase in [
 ('previous9 and actual Q low','q (i-1)=9 ∧ carry q i=1'),
 ('actual reflected Q zeros','carry q (L-(i-1))=0 ∧ carry q (L-i)=0'),
 ('Q2 next reflected cuts','q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0'),
 ('Q4 next reflected cuts','q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0')]:ck('Ordinary ports API: '+name,phrase in ports)
for name,phrase in [
 ('interior room','(hi : i < L)'),('previous4','(hprev : q (i-1) = 4)'),
 ('Q low0','(hqLow : carry q i = 0)'),('Q previous reflected0','(hqBackPrev : carry q (L-(i-1)) = 0)'),
 ('S low1','(hsLow : carry (nextColumns q L) i = 1)'),
 ('S reflected1','(hsBack : carry (nextColumns q L) (L+1-i) = 1)'),
 ('Z low1','(htLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)'),
 ('Z reflected0','(htBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0)'),
 ('complete Q cover','(q i=5 ∨ q i=6 ∨ q i=7 ∨ q i=9 ∨ q i=14 ∨ q i=15 ∨ q i=16)')]:ck('FourTail interface: '+name,phrase in four_header)
findings=[
 {'topic':'Room','finding':'With j=i+2 and m=i+3, i+1<floor(A/2) implies A>=2i+4, hence m<A for every natural i. E=A+1 and L=A+2 give m<E<L. The weaker previously supplied j<A alone would not suffice; retain the selected-exit half-width hypothesis until this deduction.'},
 {'topic':'Q2/Q4 selected arm','finding':'FiveFollowingProfile keeps eta=U-back(m)=0, phi=R-back(m)=0 and Q_j=2+2theta. Q2 forces theta0, Q4 forces theta1; these are actual reflected carries, not replacement bits.'},
 {'topic':'Q2 boundary','finding':'Ordinary ports and Q_j2 give S_j12, Z_j4 and next low cuts(0,1,0). The ordinary Q2 profile supplies S-back(m)=Z-back(m)=0.'},
 {'topic':'Q2 next interior','finding':'Q growth at m gives S_m=Q_m%10+2+Q-back(m)>=2. Actual S-back(m)=0 forces S_m+S-back(m+1)<=9, in particular S_m<=9.'},
 {'topic':'Q2 wrap retained','finding':'If S_m<=8, next Z_m=2S_m+1+S-back(m+1)>=5. If S_m9, S-back(m+1)0 and the low output wraps to0, so Z_m9. The wrap does not produce Z_m19 or an omitted case.'},
 {'topic':'Q2 contradiction','finding':'Z-low(m)=Z-back(m)=0 makes both Z output digits unwrapped; W_m=2Z_m+Z-back(m+1)>=10, contradicting the retained W-small premise at the same interior m. No global realization is inferred.'},
 {'topic':'Q4 accepted API','finding':'Q_j4 gives S_j14,Z_j9 and next low cuts(0,1,1), next reflected S1/Z0. At m, all ten actual carry/previous-value premises of the accepted FourTailStep match literally after m-1=j and width L+1 normalization. Retain its whole conclusion.'},
 {'topic':'U interval','finding':'U-back(m)=0 gives U_m<=9; E growth with E_j4, E-low(m)0, E-back(j)0 gives U_m>=4. Every outgoing split is within this derived interval.'},
 {'topic':'U4/U9 excluded by cover','finding':'U4 eta0 gives T9,theta1,R9,phi0,Q18; U4 eta1 gives T10,R<=1,Q<=3. U9 forces eta0,T9,theta1,R9,phi0,Q18. All violate the exact FourTail cover.'},
 {'topic':'U7/U8 excluded','finding':'For U7/8, T=2U+1+eta is15..18 and R=2(T-10)+theta>=10, contradicting R-back(m)=0.'},
 {'topic':'U5 four rows','finding':'U5 eta0 gives T11 and R2/3, then Q4+phi or6+phi, retaining exactly(2,5,theta0,phi1) and(3,6/7,theta1,phi0/1). Eta1 gives T12; only theta0,phi1 yields R4,Q9.'},
 {'topic':'U6 three rows','finding':'U6 eta0 gives T13; theta0 yields Q12/13 and is excluded, theta1 yields R7,Q14/15. Eta1 gives T14; theta0 requires phi0 forQ16, while theta1 yields R9,Q18 and is excluded.'},
 {'topic':'E correlation','finding':'A growth gives4<=E_m<=14. For U_m5/6, E-back(m)0 would imply E_m<=9 and U_m>=8; hence E-back(m)1, E_m10/11 and E-low(m+1)1. The lower10/11 aliases are retained.'},
 {'topic':'A correlation','finding':'With E_m=U_m+5, the equation (A_m+1)%10+A-back(m)=U_m+1 and actual quotient A-back(m)=(A_m+A-back(m+1))/10 exclude A_m9. They give A_m=U_m+9*A-back(m) and A-low(m+1)=A-back(m), retaining A5/14 and A6/15. No F-row premise is inserted.'}
]
report={'schema':'p196-support-modified-u5-q2-q4-bounded-review-v1',
 'status':'PASS_BOUNDED_ARITHMETIC_AND_CACHED_API_REVIEW','reviewer':'support_witness_lean',
 'check_count':len(checks),'checks':checks,'mathematical_finding_count':len(findings),'findings':findings,
 'inputs':{'derivation':pin(raw),'supplied_rows':pin(supplied_raw),
 'previously_reviewed_generic_full3':pin(five),'accepted_ordinary_prefix_R1':pin(ordinary),'accepted_four_tail_source':pin(four)},
 'api_spans':{'FiveFollowingProfile':five_def,'OrdinaryNinePorts_and_profile':ports,'FourTail_full_header':four_header},
 'scope':'Exact supplied bounded derivation and cached interfaces only; not a full review of any new Lean implementation.',
 'assignment_searches':0,'supplied_scalar_rows_checked':7,'native_executions':0,'proof_source_edits':0,
 'ref_mutations':0,'source_correction_requested':False,'new_canonical_acceptance_claimed':False}
out=json.dumps(report,indent=2,ensure_ascii=False)+'\n'
(H/'support_bounded_review.json').write_text(out)
assert (H/'support_bounded_review.json').read_text()==out
print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'review':pin(out),'program':pin(Path(__file__).read_bytes())},indent=2))
