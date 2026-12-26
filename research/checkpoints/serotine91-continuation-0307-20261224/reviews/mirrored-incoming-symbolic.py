"""Bounded same-row arithmetic/API review; no Lean or assignment search."""
from pathlib import Path
import difflib,hashlib,json,re
B=Path(__file__).resolve().parent;C=B.parent
def pin(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks=[]
def ck(n,ok,e=None):
 d={'name':n,'status':'PASS' if ok else 'FAIL'}
 if e is not None:d['evidence']=e
 checks.append(d);assert ok,n
raw=(B/'ARGUMENT_PACKET.json').read_text();p=json.loads(raw)
ck('Immutable full packet exact',pin(raw)=={'bytes':14875,'sha256':'6bb427f9f9c95b47ca293b5ec010c302291aee141420c2f9659b4c81330b8c2b','git_blob':'f942513db5e3edbdf6c50459b4329699763a5f42'})
ck('Exactly five argument/context files',len(p['files'])==5)
files={}
for n,f in p['files'].items():
 t=f['content'];files[n]=t
 for k,v in pin(t).items():ck('Exact '+k+' for '+n,f[k]==v)
 ck('Local raw text '+n,(B/n).read_text()==t)
note=files['DERIVATION.md'];old=files['context/SmallInlet.original-private.lean.txt'];new=files['context/SmallInlet.current-private.lean.txt']
parent=(C/'five_q_two_four/ElevenSixFourteenSwappedRFiveFourFollowing.lean.txt').read_text()
mirrored=(C/'five_four_mirrored_exit/ElevenSixFourteenSwappedRFiveFourMirroredExit.lean.txt').read_text()
actual=(C/'actual_five_four_mirrored_exit/ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredExit.lean.txt').read_text()
current=(C/'frozen17_repair_diagnostic/work/P196/Direct196Nongrowth/ElevenSixFourteenQSixteenFiveFourNineThirteen.lean').read_text()
original=(C/'five_four_nine_complete/ElevenSixFourteenQSixteenFiveFourNineThirteen.lean.txt').read_text()
foundation=(C/'r5_review_dependencies/LychrelDigitSums.lean.txt').read_text()
for n,s,h in [
 ('Q4 parent',parent,'7d618dbea01b394485c353607075d0a6b0e0fefbc13732a8dd8604b7134e886d'),
 ('Mirrored generic',mirrored,'c0358e1ef8510df035e9b635dbdaea577c85650ea7f63488ef283ffb7ad88d1f'),
 ('Mirrored actual',actual,'79b2fce69ab6adcdf9517545a46a517b5da4f9e8e942b44d614f2459a5dac644'),
 ('Current helper owner',current,'4295bf4fc29f6aecdeb80516dfabdc2d22ec0c80dac4c520723d8dc43fc55756'),
 ('Original helper owner',original,'de08765455e1a99cf042e8629291447289401b600db73cf8acec60e4230deada'),
 ('Foundation',foundation,'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')]:
 ck('Whole context exact: '+n,pin(s)['sha256']==h)
def helper(s):
 t=s[s.index('private theorem actual_reflected_one_small_inlet'):]
 return t[:re.search(r'\n(?:private theorem|theorem|def) ',t).start()+1]
ck('Original private helper raw span exact',helper(original)==old)
ck('Current private helper raw span exact',helper(current)==new)
ck('Private statement unchanged',old.split(' := by\n',1)[0]==new.split(' := by\n',1)[0])
restored=new
for line in ['rw [hUNine,hULow]','rw [hTNine,hTL]','rw [hRNine,hRL]']:
 ck('Exactly one terminal carry rewrite '+line,new.count('    '+line+'\n')==1)
 restored=restored.replace('    '+line+'\n','    '+line+'\n    omega\n',1)
ck('Only three redundant omega deletions reverse exactly',restored==old and len(old.encode())-len(new.encode())==30)
patch=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original-reviewed-private',tofile='current-staged-private'))
ck('Supplied exact helper diff reproduced',patch==files['context/SmallInlet.diff.patch'])
ck('Helper remains private',new.startswith('private theorem actual_reflected_one_small_inlet'))
ck('No public arbitrary-index API invented','not an equivalent public' in note and 'does not grant\na new canonical acceptance' in note)
for v in ['(hULow : carry u i = 0)','(hUBack : carry u (L-i) = 1)',
 '(hTLow : carry (nextColumns u L) i = 1)','(hTBack : carry (nextColumns u L) (L-i) = 0)',
 '(hRLow : carry (nextColumns (nextColumns u L) L) i = 0)',
 '(hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 1)','(hUpper : u i ≤ 10)']:
 ck('Exact retained helper inlet '+v,v in new)
ck('Complete actual helper conclusion','u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧\n    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧\n    carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0' in new)
ck('Different public QNine API does require supplied next9','(h9 : nextColumns q L i=9)' in files['context/QNine.public-type.lean.txt'])

rows=[(5,11,2,5,0,0,1),(5,11,3,6,0,1,0),(5,11,3,7,0,1,1),(5,12,4,9,1,0,1),(6,13,7,14,0,1,0),(6,13,7,15,0,1,1),(6,14,8,16,1,0,0)]
for u,t,r,q,eta,theta,phi in rows:
 ck('Supplied row remains exact '+str((u,t,r,q)),f'u m={u} ∧ T m={t} ∧ R m={r} ∧ Q m={q} ∧ eta={eta} ∧ theta={theta} ∧ phi={phi}' in parent)
ck('Qm9 selects exactly supplied row4',[n+1 for n,r in enumerate(rows) if r[3]==9]==[4])
for fact in ['carry u (m+1)=0 ∧ carry T (m+1)=1 ∧ carry R (m+1)=0','e m=u m+5','carry e m=0','carry e (E-m)=1','carry e (m+1)=1','carry a m=1','a m=u m+9*carry a (A-m)','carry a (m+1)=carry a (A-m)','carry a (A-m)≤1']:
 ck('Parent incoming/outgoing fact '+fact,fact in parent)
ck('Row4 coefficient e_m10',5+5==10)
ck('Both previous A aliases retained',[5+9*0,5+9*1]==[5,14] and 'two prior A_m aliases5/14 both remain' in note)

# Polynomial coefficient identities only; no search over possible histories.
def poly(**kw):return {x:v for x,v in kw.items() if v}
def plus(a,b):
 c=dict(a)
 for x,v in b.items():c[x]=c.get(x,0)+v
 return {x:v for x,v in c.items() if v}
def neg(a):return {x:-v for x,v in a.items()}
def sub(a,b):return plus(a,neg(b))
egrowth=poly(U=1,ELnext=10,e=-1,EB=-1,const=-1)
ecol=poly(outE=1,ELnext=10,e=-1,const=-1)
ck('E growth plus column cancellation is exact',sub(egrowth,ecol)==poly(U=1,outE=-1,EB=-1))
ck('Actual U bound ten from output and back',9+1==10)
agrowth=poly(E=1,ALnext=10,a=-1,AB=-1,const=-5)
acol=poly(outA=1,ALnext=10,a=-1,delta=-1)
ck('A growth plus column cancellation is exact',sub(agrowth,acol)==poly(E=1,delta=1,outA=-1,AB=-1,const=-5))
ck('Incoming E bound fifteen',9+5+1==15)
ck('A balance at E8 has constant3',8-5==3)
ck('Original A growth carries cancel both delta aliases',10-9-1==0)
ck('Actual room inequality difference is i',sub(poly(i=2,const=4),poly(i=1,const=4))==poly(i=1))
ck('Generic room limitation is explicit','m<A alone\nwould not justify the A-interior equation' in note)
ck('Actual i uses SAME selected x/n','i=(x+2)+n and x>=13' in note)
ck('Exact actual x bound supplied','13≤x' in actual and '((x+2)+n)' in actual)
ck('The existing parent strict half premise is unchanged','(hBefore : i+1<A/2)' in mirrored)

for fact in ['carry q (N-i) = (q i + carry q (N-(i+1))) / 10',
 'nextColumns q N i + 10 * carry q (N-(i-1)) =',
 'output q i + q (i-1) + carry q (N-i)']:
 ck('Exact prior physical identity '+fact,fact in parent)
ck('Column equation exact','output q i + 10 * carry q (i + 1) = q i + carry q i' in foundation)
ck('Coefficient admissibility bound retained','(∀ i, i < L → q i ≤ 18)' in foundation)
ck('Actual carry bound API','∀ i, i ≤ L → carry q i ≤ 1' in foundation)
ck('Low8 branch gives actual U9',(8+1)%10+(8+0)//10==9 and (8+1)%10+(8+1)//10==9)
ck('High17 branch also gives actual U9 before incoming upper',(17+1)%10+(17+0)//10==9 and (17+1)%10+(17+1)//10==9)
ck('Wrap9 branch gives at most1',(9+1)%10==0 and (9+1)//10==1)
ck('Incoming upper excludes17',17>15)
ck('E8 gives actual reflected and next low zero',(8+1)//10==0)
ck('A3 case retains correlated zero carries',(3+1)//10==0 and 3+0==3+10*0)
ck('A12 case retains correlated one carries',(12+0)//10==1 and (12+1)//10==1 and 12+1==3+10*1)
ck('A9 wrap is impossible for either low bit',9+1<3+10 and 9>3)
ck('Selected mirrored exit lower bound retained','∃ t, k≤t ∧ t<L ∧ (Q t=10 ∨ Q t=11 ∨ Q t=14)' in mirrored)
ck('Original intervening-nine field retained','(∀ p, k≤p → p<t → Q p=9)' in mirrored)
ck('Known Qk9 differs from all exit values',all(9!=x for x in [10,11,14]))
ck('Claim is strictly k<t without replacement','SAME selected t satisfies k+1<=t<L' in note)
ck('No periodic state claim','It does not establish a repeating incoming state or a global return.' in note)
ck('Not the old E9 state explicitly retained','not the old NineRunState, which requires e_k9' in note)

findings=[
 {'topic':'Scope','result':'The fixed Q_j4,Q_m9 branch selects exactly the existing fourth supplied row. All other Q4 rows and both prior A_m5/14 aliases remain in the whole retained parent.'},
 {'topic':'E room','result':'m<A and k=m+1 imply k<E=A+1 and k<L. Thus E growth and the actual E column equation are available without the stronger A-interior assumption.'},
 {'topic':'U upper','result':'E growth with e_m10,EB_m1,EL_k1 gives U_k+10EL_next=e_k+1+EB_k. Subtracting the actual column equation gives U_k=output(e,k)+EB_k<=10.'},
 {'topic':'Actual small inlet','result':'Row4 supplies current low/back pairs(0,1),(1,0),(0,1). The exact private helper takes those SAME rows and three nongrowth bits and derives all four coefficients9 plus next low0/1/0 and next reflected1/0/1.'},
 {'topic':'Helper provenance','result':'The current3648-byte private helper is byte-exact in the staged19748-byte owner. It differs from the reviewed3678-byte original by only three final redundant omega lines. Its full type is unchanged; it is not a publicly exported endpoint.'},
 {'topic':'Physical inlet argument','result':'U<=10 and Uback1 force U9/10. U10 gives T<=1 and then R<=4, contradicting Rback1. U9 forces eta1,T9,theta0,R9,phi1,Q9 by the actual quotient/emission equations.'},
 {'topic':'Selected exit','result':'The existing selected t has k<=t and Q_t10/11/14. Q_k9 eliminates only t=k, so k<t while retaining that exact witness, all cuts and every old intervening-nine field.'},
 {'topic':'E coefficient cover','result':'With EL_k1, the identity9=(e_k+1)%10+(e_k+epsilon)/10 and e_k<=18,epsilon<=1 gives e_k8/17. The e_k9 wrap yields at most1 and is explicitly excluded.'},
 {'topic':'A room','result':'The A growth identity needs k<A, which m<A alone does not establish. The actual i=(x+2)+n,x>=13 has i>=1; i+1<A/2 implies A>=2i+4>i+4=k. A generic theorem must retain this room or derive it from the stronger center-gap endpoint.'},
 {'topic':'E upper from SAME A','result':'A_m=5+9delta,AB_m=AL_k=delta make the A growth equation E_k+delta=output(a,k)+5+AB_k. Therefore E_k<=15 and the candidate17 is excluded.'},
 {'topic':'E exact correlations','result':'E_k8 forces EB_k=(8+epsilon)/10=0 and EL_(k+1)=(8+1)/10=0; EL_k1 remains. No next reflected carry is freely selected.'},
 {'topic':'A exact classification','result':'The same A equation gives a_k+AB_k=3+10AL_(k+1), with AB_k=(a_k+alpha)/10 and AL_(k+1)=(a_k+delta)/10. The low/wrap/high split gives a_k3/12 and AL_next=AB_k, preserving both actual alpha/delta aliases.'},
 {'topic':'No old-state closure','result':'The new E_k8 and outgoing cuts differ from NineRunState. The result supplies one exact incoming step and strict progress of the existing mirrored exit; no periodic or global return claim follows.'},
 {'topic':'Review boundary','result':'All checks are source/API text, fixed supplied substitutions and symbolic polynomial cancellation. No Lean source was authored, no native/proof stage ran, and no assignment or orbit search occurred. Future source-level reuse must resolve the private helper visibility explicitly.'},
]
report={'schema':'p196-r91-mirrored-inlet-independent-bounded-review-v1','status':'PASS_BOUNDED_ARITHMETIC_WITH_EXPLICIT_A_ROOM_AND_PRIVATE_REUSE_OBLIGATIONS',
 'reviewer':'support_witness_lean','author':'direct196_frontier','packet':pin(raw),'immutable_packet_readback_exact':True,
 'check_count':len(checks),'checks':checks,'mathematical_finding_count':len(findings),'mathematical_findings':findings,
 'context_pins':{n:pin(s) for n,s in [('Q4',parent),('GenericMirrored',mirrored),('ActualMirrored',actual),('CurrentHelperOwner',current),('OriginalHelperOwner',original),('Foundation',foundation)]},
 'original_helper':pin(old),'current_helper':pin(new),'source_changes':False,'new_lean_source':False,'native_executions':0,'assignment_searches':0,'inverse_orbit_queries':0,'ref_mutations':0,'canonical_acceptance_claim':False,'program':pin(Path(__file__).read_bytes())}
out=json.dumps(report,ensure_ascii=False,indent=2)+'\n';(B/'support_bounded_review.json').write_text(out)
print(json.dumps({'checks':len(checks),'findings':len(findings),'report':pin(out),'program':report['program']},indent=2))
