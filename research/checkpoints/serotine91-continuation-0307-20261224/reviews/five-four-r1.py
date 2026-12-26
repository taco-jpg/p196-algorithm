from pathlib import Path
import json,re,hashlib
D=Path('/workspace/scratch/ab208c869d0b/research_cache/verification_route/u5_q4_source_review')
checks=[]
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def eq(a,b,label):
 if a!=b:raise AssertionError(label)
 checks.append(label)
def ok(a,label):
 if not a:raise AssertionError(label)
 checks.append(label)
def pp(v):return {k:v[k] for k in ('bytes','sha256','git_blob')}
def package(path,sha):
 raw=(D/path).read_bytes();eq(pin(raw)['git_blob'],sha,'Immutable packet '+path)
 p=json.loads(raw)
 for k,v in p['files'].items():eq(pin(v['content']),pp(v),'Complete package body '+path+'/'+k)
 return raw,p,{k:v['content'] for k,v in p['files'].items()}
def decl(s,name):
 m=re.search(r'^(?:private )?(?:theorem|def) '+re.escape(name)+r'\b',s,re.M)
 if not m:raise AssertionError('Missing declaration '+name)
 tail=s[m.start():];end=re.search(r'\n(?:(?:private )?(?:theorem|def) |#print axioms |end )',tail)
 return tail[:end.start()+1] if end else tail
def header(s,name):return decl(s,name).split(' := by',1)[0]
def db(s,name):return decl(s,name).split(': Prop :=\n',1)[1].strip()
def bind(body,bs):return '(\n'+'\n'.join('let '+k+' := '+v+';' for k,v in bs)+'\n'+body+'\n)'
def profile_end(s):
 start=s.index('(hProfile :');level=0
 for n in range(start,len(s)):
  if s[n]=='(':level+=1
  elif s[n]==')':
   level-=1
   if level==0:return n+1
 raise AssertionError('Unclosed full hProfile binder')

v0raw,v0,f=package('QUEUED_SOURCE_PACKET.json','9fe7b351934387c5b0fdca97b223312e49cc99c2')
r1raw,r1,g=package('AUTHOR_R1_PACKET.json','66b7cda9aa5911f7d12afd41cc333ae76da8b0eb')
tworaw,two_packet,tf=package('ORDINARY_TWO_API_PACKET.json','ea70d8a119879f94f2e2e34e5feffa88a4cb3886')
eq(pin(v0raw)['sha256'],'db12f7d97ce5277dc727af030b5079786100ff3a32635584fb20c9bc5f4ea8a7','Original complete packet SHA256')
eq(pin(r1raw)['sha256'],'b7b0393c304599380c39fea957e83ebc53df2965017c472242e76e7a93331b30','Final preventive packet SHA256')
eq(len(f),18,'All18 original files retained');eq(len(g),9,'All9 preventive revision files retained')
module='P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing';name='same_rows_five_following_four_or_nine'
source0=f['ElevenSixFourteenSwappedRFiveFourFollowing.lean.txt'];source=g['ElevenSixFourteenSwappedRFiveFourFollowing.lean.txt'];audit=g['ImportedAudit.lean.txt']
meta0=json.loads(f['ENDPOINTS.json']);meta=json.loads(g['ENDPOINTS.json']);prov=json.loads(f['PROVENANCE.json'])
eq(pin(source0),{'bytes':23526,'sha256':'7d618dbea01b394485c353607075d0a6b0e0fefbc13732a8dd8604b7134e886d','git_blob':'12b11470c27d76d287c2ff33239da32fc1371d7d'},'Exact original source identity')
eq(pin(source)['bytes'],23527,'Exact final source byte count');eq(pin(source)['sha256'],'31d8ea7c860e2261379e278481f045069f03a056ccc0aaa65d7a9784b8ac99db','Exact final source SHA256')
eq(source0.count('(hxLower : 4≤x)'),1,'Single private binder occurrence')
eq(source,source0.replace('(hxLower : 4≤x)','(_hxLower : 4≤x)',1),'Exact private binder alpha rename only')
eq(source.replace('(_hxLower : 4≤x)','(hxLower : 4≤x)',1),source0,'Byte-exact inverse revision')
eq(g['history/PRE_REVISION_SOURCE.lean.txt'],source0,'Whole original source history retained')
eq(g['history/PRE_REVISION_ENDPOINTS.json'],f['ENDPOINTS.json'],'Whole original metadata history retained')
eq(audit,f['ImportedAudit.lean.txt'],'Full8508-byte audit unchanged')
eq(pin(audit),{'bytes':8508,'sha256':'14ddd4c4a5680e6bb9b93ee20b46cdf93ecc955439da7648438fa5a92003c4fd','git_blob':'9270c622a41c375809cb2462b0aa8d497fdad7f8'},'Exact full1 audit identity')
eq(set(meta),set(meta0),'No added or removed metadata field')
for k in meta:
 if k!='source':eq(meta[k],meta0[k],'Complete original metadata field '+k)
eq({k:v for k,v in meta['source'].items() if k not in ('bytes','sha256','git_blob')},{k:v for k,v in meta0['source'].items() if k not in ('bytes','sha256','git_blob')},'Source locator semantics unchanged')
eq(pp(meta['source']),pin(source),'Metadata binds final source');eq(pp(meta['audit']),pin(audit),'Metadata binds unchanged audit')
eq(v0['new_native_runs'],0,'Original source-only native count0');eq(r1['new_native_runs'],0,'Preventive revision native count0')
eq(prov['parent_canonical_acceptance'],False,'Pending canonical parent is not promoted')
eq(prov['assignment_searches'],0,'Original no-assignment-search provenance')

parent=f['context/FiveNineReturn.lean.txt'];pm=json.loads(f['context/FiveNineReturn.ENDPOINTS.json']);four=f['context/FourTailStep.accepted.lean.txt'];ordinary=f['context/OrdinaryNineExitCenter.accepted.lean.txt']
eq(pin(parent),pp(prov['parent_source']),'Complete saved FiveNine parent source')
eq(pin(four),pp(prov['four_tail_source']),'Complete accepted FourTail source')
eq(pin(parent)['git_blob'],'85f213bfaf165afe00b4a0a94ec481190a624c9c','Known reviewed parent identity')
eq(pin(four)['git_blob'],'243a745a6f6471a7732946601340e9f5e1e5587d','Known accepted FourTail source identity')
eq(prov['four_tail_genuine_carrier'],'8ec042457553bbee23450187cd3960d220b641c6','Recorded genuine FourTail carrier')
helpers=parent[parent.index('private theorem back_equation'):parent.index('private theorem middle_phase_of_nine')]
copied=source[source.index('private theorem back_equation'):source.index('private theorem ordinary_exit_profile')]
eq(copied,helpers,'Both back/growth helpers byte-exact');eq(pin(copied),prov['back_growth_helpers'],'Back/growth helper provenance')
ordinary_old=ordinary[ordinary.index('private theorem ordinary_exit_profile'):ordinary.index('theorem ordinary_nine_exit_center_restriction')]
ordinary_new=source[source.index('private theorem ordinary_exit_profile'):source.index('def FourTailPoint')]
eq(ordinary_new,ordinary_old,'Whole copied ordinary-exit helper exact');eq(pin(ordinary_new),prov['ordinary_exit_helper'],'Ordinary helper provenance')
eq(len(re.findall(r'^theorem ',source,re.M)),1,'Exactly one public theorem')
eq(re.findall(r'^def (\w+)',source,re.M),['FourTailPoint','FiveFourOutputProfile','FiveFourNextProfile'],'Only three transparent profile definitions')
eq(len(re.findall(r'^private theorem ',source,re.M)),9,'Exactly nine local private proofs')
eq(re.findall(r'^import (\S+)',source,re.M),meta['imports'],'Actual imports match metadata')
eq(meta['imports'],['P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn','P196.Direct196Nongrowth.Q1127161716FourTailStep','P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion'],'Exact three semantic imports')
eq(re.findall(r'^set_option .+$',source,re.M),['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000'],'Unchanged strict options')
for token in [r'\bsorry\b',r'\badmit\b',r'^axiom ',r'\bnative_decide\b',r'\brun_tac\b',r'^unsafe ',r'^#eval ',r'^set_option .*warningAsError']:
 ok(not re.search(token,source,re.M),'No proof escape '+token)
eq(re.findall(r'^#print axioms (\S+)',source,re.M),[module+'.'+name],'Only complete public endpoint axiom print')
oldhead=header(parent,'same_rows_five_nine_returns_original_state');newhead=header(source,name)
oldparams,oldconclusion=oldhead.split(' :\n',1);newparams,newconclusion=newhead.split(' :\n',1)
eq(newparams.replace(name,'same_rows_five_nine_returns_original_state',1),oldparams,'Whole original public parameter block byte-exact')
eq(newhead,header(source0,name),'Preventive revision leaves whole public header unchanged')
expected_conclusion='    ('+oldconclusion.strip()+') ∧\n    (let Q := nextColumns (nextColumns (nextColumns u L) L) L\n     let j := (i+1)+1\n     (Q j=4 ∨ Q j=9) ∧ (Q j=4 → FiveFourNextProfile a e u A E L i))'
eq(newconclusion,expected_conclusion,'Entire parent conclusion retained as first conjunct')
ok('have hParent := same_rows_five_nine_returns_original_state a e u A E L i\n    ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile' in source,'Parent is applied to exactly the same rows and premises')
ok('refine ⟨hParent,hFourOrNine,?_⟩' in source,'Whole parent result returned unchanged')
four_body=header(four,'growth_two_nongrowths_four_tail_step').split(' :\n',1)[1].strip()
eq(db(source,'FourTailPoint'),four_body,'Complete accepted FourTail result retained')

rows=[(5,11,2,5,0,0,1),(5,11,3,6,0,1,0),(5,11,3,7,0,1,1),(5,12,4,9,1,0,1),(6,13,7,14,0,1,0),(6,13,7,15,0,1,1),(6,14,8,16,1,0,0)]
profile=decl(source,'FiveFourOutputProfile').split(': Prop :=\n',1)[1].rstrip()
pat=r'u m=(\d+) ∧ T m=(\d+) ∧ R m=(\d+) ∧ Q m=(\d+) ∧ eta=(\d+) ∧ theta=(\d+) ∧ phi=(\d+)'
eq([tuple(map(int,x)) for x in re.findall(pat,profile)],rows,'All seven exact correlated output rows')
pat2=r'x=(\d+) ∧ t=(\d+) ∧ r=(\d+) ∧ q=(\d+) ∧ eta=(\d+) ∧ theta=(\d+) ∧ phi=(\d+)'
eq([tuple(map(int,x)) for x in re.findall(pat2,header(source,'seven_following_scalar'))],rows,'Same seven scalar conclusion rows in order')
row_checks=[]
for n,(x,t,r,q,eta,theta,phi) in enumerate(rows):
 facts={'U reflected quotient':(x+eta)//10==0,'T reflected quotient':(t+theta)//10==1,'R reflected quotient':(r+phi)//10==0,'U to T emission':t==(x+1)%10+(x+eta)%10,'T to R emission':r==t%10+(t+theta)%10,'R to Q emission':q==r%10+(r+phi)%10,'FourTail cover':q in (5,6,7,9,14,15,16),'Next low carries':((x+1)//10,t//10,r//10)==(0,1,0),'Actual bit bounds':all(0<=z<=1 for z in (eta,theta,phi))}
 for label,value in facts.items():ok(value,'Supplied row'+str(n)+' '+label)
 row_checks.append({'row':list(rows[n]),'checks':facts})
supplied=json.loads(f['SUPPLIED_ROW_SUBSTITUTIONS.json'])
eq([tuple(x['supplied_row']) for x in supplied['checks']],rows,'Supplement checks only the same seven supplied rows')
eq(supplied['status'],'SUPPLIED_SEVEN_ROWS_ONLY_NO_ASSIGNMENT_SEARCH','No assignment-search claim')

oldex=pm['type_examples'][0].split(' := by',1)[0];end=profile_end(oldex);oldexp=oldex[:end];oldtail=oldex[end:].strip()
ok(oldtail.startswith(':'),'Expanded parent conclusion delimiter exact');oldresult=oldtail[1:].strip()
next_body=decl(source,'FiveFourNextProfile').split(': Prop :=\n',1)[1].rstrip()
expanded=next_body.replace('FourTailPoint Q L m',bind(four_body,[('q','Q'),('L','L'),('i','m')])).replace('FiveFourOutputProfile u L m',bind(profile,[('u','u'),('L','L'),('m','m')]))
example=oldexp+' :\n    ('+oldresult+') ∧\n    (let Q := nextColumns (nextColumns (nextColumns u L) L) L\n     let j := (i+1)+1\n     (Q j=4 ∨ Q j=9) ∧ (Q j=4 → '+bind(expanded,[('a','a'),('e','e'),('u','u'),('A','A'),('E','E'),('L','L'),('i','i')])+')) := by\n  exact '+module+'.'+name+' a e u A E L i ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile\n'
eq(meta['type_examples'],[example],'Independently expanded entire old parent and new profiles match literal full1 type')
eq(meta['endpoints'],[module+'.'+name],'Single named endpoint');eq(meta['audit_layout'],'batched','Canonical batched layout')
eq(meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in meta['endpoints']),audit,'Exact executable audit renderer')
eq(meta['audit_header']+'\n\n'.join(x.rstrip('\n') for x in meta['type_examples'])+'\n\n'+'\n'.join('#print axioms '+x for x in meta['endpoints'])+'\n',audit,'Independent full audit renderer')
for macro in ['FiveFollowingProfile','FiveNineReturnProfile','NineRunState','OrdinaryNinePorts','OrdinaryNineStepProfile','FourTailPoint','FiveFourOutputProfile','FiveFourNextProfile']:
 ok(macro not in example,'Fully expanded predicate '+macro)
eq(len(re.findall(r'^example(?:\s|:|$)',audit,re.M)),1,'One complete example')
eq(re.findall(r'^#print axioms (\S+)',audit,re.M),meta['endpoints'],'Full audit axiom print exact')

two=tf['Q1127161716OrdinaryTwoExitExclusion.lean.txt']
expected_two='''theorem ordinary_two_exit_impossible
    (q : Nat → Nat) (L j : Nat)
    (hq : Admissible L q) (hj0 : 1≤j) (hnext : j+1<L)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) (j+1)≤9)
    (hports : OrdinaryNinePorts q L j)
    (hpoint : OrdinaryNineStepProfile q L j)
    (htwo : q j=2) : False'''
eq(header(two,'ordinary_two_exit_impossible'),expected_two,'Exact independently fetched Q2 public signature')
eq(ordinary_new,two[two.index('private theorem ordinary_exit_profile'):two.index('theorem ordinary_two_exit_impossible')],'Q2 and new Q4 reuse the same exact ordinary helper')
ok('Q L j hQAdm hj0 hmL hQg hS0 hZ0 hNextSmall hPorts hPoint hTwo' in source,'Q2 API argument order retains every same-row premise')
prefix=tf['context/OrdinaryNinePrefix.accepted.lean.txt']
eq(pin(prefix)['sha256'],'701aa35aeeb9f470d92f6257930117f9adcd34041a5c8505bc6d4b45e930ec8b','Known accepted OrdinaryNinePrefix R1 identity')
for api in ['OrdinaryNinePorts','OrdinaryNineStepProfile']:
 ok('def '+api in prefix,'Existing ordinary public definition '+api)
ok('have hNextBacks := hpoint.2.1 htwo' in two,'Q2 wrapper takes its actual reflected cuts from existing profile')
ok('q L (j+1) hq (by omega) hnext hg hs0 hz0 hPrevious hQLNext hPreviousBack\n    hSLNext hNextBacks.1 hZLNext hNextBacks.2 hsmall' in two,'Q2 wrapper retains its exact next-index core call')

source_spans={}
expected_tokens={
 'seven_following_scalar':[
  '(_hxLower : 4≤x)','(hxBack : 0=(x+eta)/10)','(htBack : 1=(t+theta)/10)','(hrBack : 0=(r+phi)/10)',
  'have hQBalance : q=2*r+phi','have hTBalance : t=2*x+1+eta','have hRBalance : r+20=2*t+theta','have hxCases : x=5 ∨ x=6',
  'have htNine : t=9','have hrNine : r=9','have hpZero : phi=0','have htLower : 10≤t','have htUpper : t≤18'],
 'incoming_five_six_scalar':[
  '(hAB : ab=(a+ac)/10) (hEB : eb=(e+ec)/10)','(hAE : e=(a+1)%10+4+ab)',
  '(hEU : u=e%10+4+eb) (hu : u=5 ∨ u=6)','eb=1 ∧ e=u+5 ∧ a=u+9*ab ∧ (a+1)/10=ab',
  'have hebOne : eb=1','have heTen : 10≤e','have hE : e=u+5','have hA : a=u','have hA : a=u+9'],
 'ordinary_four_exit_next':[
  '(hnext : j+1<L)','(hports : OrdinaryNinePorts q L j)','(hpoint : OrdinaryNineStepProfile q L j)',
  'have hNextBacks := hpoint.2.2.1 hfour','carry S (L+1-(j+1))=1 ∧ carry Z (L+1-(j+1))=0',
  'have hZLNext : carry Z (j+1)=1','rw [hfour,hNextBacks.1] at hZLFormula',
  'q L (j+1) hq (by omega) hnext hg hs0 hz0 hPrevious hQLNext hPreviousBack\n    hSLNext hNextBacks.1 hZLNext hNextBacks.2 hsmall'],
 'physical_five_four_next':[
  '(hUL : carry u m=1) (hUB : carry u (L-m)=0)','(hTB : carry (nextColumns u L) (L-m)=1)',
  '(hRB : carry (nextColumns (nextColumns u L) L) (L-m)=0)',
  'have hUBack := back_equation u L m hu hm','have hTBack := back_equation T L m hT hm','have hRBack := back_equation R L m hR hm',
  '(carry u (L-(m+1))) (carry T (L-(m+1))) (carry R (L-(m+1)))',
  'hLower hEta hTheta hPhi hUBack hTBack hRBack hUOut hTOut hROut hCover',
  'have hULNext : carry u (m+1)=0','have hTLNext : carry T (m+1)=1','have hRLNext : carry R (m+1)=0',
  'exact ⟨hRows,hUCover,hULNext,hTLNext,hRLNext,hEta,hTheta,hPhi⟩'],
 'incoming_five_four_next':[
  '(hroom : j+1<A)','(hA14 : a j=14) (hAB : carry a (A-j)=1)','(hE4 : e j=4) (hEB : carry e (E-j)=0)',
  'growth_identity a A (j+1) ha hag','growth_identity e E (j+1) he heg',
  'rw [hIndex,hae (j+1) hmE,hA14,hAB] at hAGrow','rw [hIndex,heu (j+1) hmL,hE4,hEB] at hEGrow',
  'e (j+1)=(a (j+1)+1)%10+4+carry a (A-(j+1))',
  'u (j+1)=e (j+1)%10+4+carry e (E-(j+1))',
  '(carry a (A-(j+1))) (carry a (A-((j+1)+1)))',
  '(carry e (E-(j+1))) (carry e (E-((j+1)+1)))',
  'hABack hEBack hAEq hEUq hUCover','exact ⟨hEValue,hEBOne,hELNext,hAValue,hALNext,hABound⟩'],
 'next_room':['(h : i+1<A/2)','((i+1)+1)+1<A := by omega'],
 name:[
  'have hmA : j+1<A := next_room A i hBefore','have hmE : j+1<E','have hmL : j+1<L',
  'simpa only [wU] using NormalizationBridge.admissible_next u L hu',
  'simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm',
  'simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm',
  'hSmall (j+1) (by omega)','have hFourOrNine : Q j=4 ∨ Q j=9',
  'have hTheta : carry T (L-(j+1))=1','have hFour := ordinary_four_exit_next Q L j hQAdm hj0 hmL',
  'rw [hPrevious,heu (j+1) hmL,hE4,hEB] at hEGrow','have hLower : 4≤u (j+1)',
  'hUL hBacks.1 hTL hBacks.2.1 hRL hBacks.2.2 hLower hFour.1',
  'hA14 hAB hALNext hE4 hEB hELNext hNext.2.1',
  'hFour,hNext,hEValue,hELNext,hEBOne,hELNextNext,hALNext,hAValue,hALNextNext,hABound']}
for symbol,tokens in expected_tokens.items():
 block=decl(source,symbol);source_spans[symbol]=pin(block)
 for text in tokens:ok(text in block,'Exact source/API obligation '+symbol+' / '+text.split('\n')[0])
for symbol in re.findall(r'^(?:private )?theorem (\w+)',source,re.M):
 block0=decl(source0,symbol);block=decl(source,symbol)
 if symbol=='seven_following_scalar':eq(block,block0.replace('(hxLower : 4≤x)','(_hxLower : 4≤x)',1),'Only alpha-equivalent private scalar header changes')
 else:eq(block,block0,'Entire unaffected theorem body/header '+symbol)
eq(source[source.index('private theorem seven_following_scalar'):source.index('private theorem ordinary_four_exit_next')].strip(),f['seven_scalar.lean.txt'].strip().replace('(hxLower : 4≤x)','(_hxLower : 4≤x)',1),'Both scalar proofs retain supplied source fragments')
eq(source[source.index('private theorem ordinary_four_exit_next'):source.index('theorem '+name)].strip(),f['physical_helpers.lean.txt'].strip(),'All physical helpers retain supplied source fragment')
body=decl(source,name)[len(header(source,name)):].strip()
eq(body,f['public_proof.lean.txt'].strip(),'Entire public proof retains supplied fragment')

alias_rows=[(5,10,5,0),(5,10,14,1),(6,11,6,0),(6,11,15,1)]
for n,(uv,ev,av,ab) in enumerate(alias_rows):
 facts={'E actual quotient independent of its bounded next bit':ev//10==(ev+1)//10==1,
        'A actual quotient independent of its bounded next bit':av//10==(av+1)//10==ab,
        'A to E actual growth':ev==(av+1)%10+4+ab,
        'E to U actual growth':uv==ev%10+4+1,
        'A correlated alias':av==uv+9*ab,
        'A next low':(av+1)//10==ab,
        'E next low':ev//10==1}
 for label,value in facts.items():ok(value,'Supplied A/E family'+str(n)+' '+label)

findings=[
 {'topic':'Complete parent','finding':'The entire original public parameter block is byte-identical. The complete FiveFollowingProfile and conditional Q9 return are the first result conjunct, applied to the same A/E/U rows and every original clock, agreement, W-small and half-width premise.'},
 {'topic':'Indices and interior room','finding':'Here j=i+2 and m=i+3. The existing i+1<floor(A/2) gives A>=2i+4, hence m<A even at i=0; E=A+1 and L=A+2 give m<E<L. No new interior or age premise is added.'},
 {'topic':'Actual row construction','finding':'T, R and Q are successive nextColumns of the same U. The three nongrowth clocks derive their widths and admissibility before any ordinary Q API is used.'},
 {'topic':'Q2/Q4 cuts','finding':'The retained small arm has Q_j=2+2*carry T(L-m), U-back(m)=0 and R-back(m)=0. Q_j=4 therefore forces the actual T-back(m)=1; the separate Q9 arm contradicts Q_j=4.'},
 {'topic':'Q2 exclusion API','finding':'The independently read OrdinaryTwoExitExclusion signature requires the same ordinary ports/profile, actual Q growth/S-Z nongrowth clocks, next interior m<L and W_m<=9. The new call supplies exactly those arguments; it introduces no new cut or free carry.'},
 {'topic':'Q2 wrap case','finding':'For Q_j=2, the ordinary profile gives S_j=12,Z_j=4, next lows(0,1,0), and S/Z reflected zeros. At m, S_m>=2 and S_m<=9. S_m<=8 gives Z_m>=5; S_m=9 wraps one digit and gives Z_m=9. Either forces W_m>=10, contradicting the same W-small premise.'},
 {'topic':'Q4 complete FourTail API','finding':'At Q_j=4 the copied ordinary helper and existing profile give S_j14,Z_j9, next low cuts(0,1,1), and S/Z reflected cuts(1,0). Together with Q_(m-1)=4 and the actual previous reflected Q zero, every accepted FourTail argument matches. Its entire conclusion is retained.'},
 {'topic':'Derived U interval','finding':'E growth at m with E_j4 and the actual reflected zero gives U_m>=4. The actual U-back(m)=0 gives U_m+eta<=9. This interval is derived from the same rows rather than added to the public hypotheses.'},
 {'topic':'Scalar nonwrap balances','finding':'R-back(m)=0 makes Q_m=2R_m+phi. U_m=9 forces eta0,T9,theta1,R9,phi0,Q18 and is excluded by the FourTail cover. T_m=9 gives the same excluded Q18. The surviving balances are T=2U+1+eta and R+20=2T+theta.'},
 {'topic':'Scalar U cover','finding':'The exact Q cover and those balances leave U=5 or6. U=4 either gives Q18 or Q<=3; U>=7 with U<=8 forces R>=10, contradicting its actual reflected zero. This is a symbolic interval argument, not an assignment search.'},
 {'topic':'Four U5 rows','finding':'U5 with eta0 gives T11 and R2+theta: theta0 requires phi1/Q5, while theta1 retains phi0/Q6 and phi1/Q7. Eta1 gives T12 and retains only theta0,phi1,R4,Q9.'},
 {'topic':'Three U6 rows','finding':'U6 with eta0 gives T13; theta0 gives excluded Q12/13, and theta1 retains R7/Q14 or15. Eta1 gives T14 and retains only theta0,phi0,R8,Q16.'},
 {'topic':'Correlated actual carries','finding':'All eta/theta/phi symbols are carry functions at the same reflected m+1 index. Their bounds come from admissibility; the seven result rows retain each actual triple and make no complete-word realization claim.'},
 {'topic':'Next low carries','finding':'The seven rows give U in5/6,T in11..14,R<=8. Together with the actual entry lows(1,0,0), the carry successor equations yield next lows(0,1,0), which are explicitly returned.'},
 {'topic':'Same E alias','finding':'A growth gives E_m>=4. If E-back(m)=0, its reflected quotient gives E_m<=9 and U_m=E_m+4>=8, contradicting U5/6. Thus E-back(m)=1; E_m=9 is also impossible, leaving E_m=U_m+5 in10/11 and its next low carry1.'},
 {'topic':'Same A aliases','finding':'The actual A reflected quotient and E_m=(A_m+1)%10+4+A-back(m) exclude A_m9. With A-back0, A_m=U_m; with A-back1, A_m=U_m+9. Both A5/14 and A6/15 remain, and the next A low carry equals the same reflected carry.'},
 {'topic':'Reflected index normalization','finding':'The copied back equation uses N-(m+1), derived from N-1-m. The copied growth equation uses the actual previous reflected port N-(m-1). All conversions have the required interior bounds, including m<A for both incoming rows.'},
 {'topic':'Preserved conditional return','finding':'The original Q_j9 implication still returns the full phase4 NineRunState, ordinary ports/profile and its original center-room conclusion. The new Q4 arm does not claim that same return and retains all seven alternatives.'},
 {'topic':'Current room scope','finding':'The new Q4 profile explicitly proves m<A and m<L. A stronger m<A/2 conclusion is not asserted here; any later center-gap strengthening is a separate theorem.'},
 {'topic':'No additional predecessor premise','finding':'The source keeps the same public A->E->U agreements and inherited U/T/R/Q/S/Z clocks. It adds no predecessor-to-F assumption, future-palindrome assumption or whole-word realization assertion.'},
 {'topic':'Copied helper provenance','finding':'The696-byte back/growth span is identical to the reviewed FiveNine parent. The2291-byte ordinary-exit span is identical to the accepted OrdinaryNineExitCenter source and the separately read Q2 wrapper. No inaccessible private declaration is invoked across modules.'},
 {'topic':'Complete endpoint audit','finding':'The full1 example preserves every expanded parent binder and result. The new FourTailPoint, seven-output profile and E/A correlations are expanded independently and match all8508 audit bytes under both canonical renderings; no named predicate hides a missing conjunct.'},
 {'topic':'Preventive private binder revision','finding':'The final23527-byte R1 changes only private hxLower to _hxLower. The stronger needed lower bound already follows from the other scalar premises. This preventive propagation follows the observed U4 strict unused-binder diagnostic; no new compile failure is claimed.'},
 {'topic':'Verification boundary','finding':'This is an independent static mathematical/source/API/full-type review. No author builder, Lean compiler, native checker, old object replay or ref mutation was executed. Pending canonical dependencies and new source acceptance remain explicit.'}
]
bounded=json.loads(f['support_bounded_review.json'])
eq(bounded['check_count'],88,'Prior bounded88 check count retained')
eq(bounded['mathematical_finding_count'],14,'Prior bounded14 findings retained')
ok('not a full review' in bounded['scope'],'Prior bounded review is not mislabeled as full source review')
report={'schema':'p196-independent-u5-q4-full-source-api-r1-review-v1','status':'PASS_COMPLETE_SOURCE_MATHEMATICS_API_FULL1_AND_PREVENTIVE_PRIVATE_BINDER_R1_NO_NATIVE','reviewer':'verification_route','source_author':'direct196_frontier','original_packet':pin(v0raw),'final_packet':pin(r1raw),'module':module,'source':pin(source),'original_source':pin(source0),'audit':pin(audit),'metadata':pin(g['ENDPOINTS.json']),'public_endpoint':module+'.'+name,'complete_public_header':newhead,'complete_expanded_example':example,'full_type_count':1,'parent_source':pin(parent),'parent_source_packet':prov['parent_source_packet'],'parent_canonical_acceptance':False,'four_tail_source':pin(four),'four_tail_genuine_carrier':prov['four_tail_genuine_carrier'],'ordinary_two_api_packet':pin(tworaw),'ordinary_two_public_header':header(two,'ordinary_two_exit_impossible'),'copied_helpers':{'back_growth':pin(copied),'ordinary_exit':pin(ordinary_new)},'source_spans':source_spans,'supplied_rows':row_checks,'supplied_incoming_alias_families':alias_rows,'check_count':len(checks),'checks':checks,'mathematical_finding_count':len(findings),'findings':findings,'prior_bounded_review':{'pin':pin(f['support_bounded_review.json']),'checks':88,'findings':14,'scope':bounded['scope']},'preventive_revision':{'old_private_binder':'hxLower','new_private_binder':'_hxLower','observed_new_compile_failure':False,'inverse_exact':True,'public_headers_unchanged':True,'proof_bodies_unchanged':True,'audit_unchanged':True},'requested_remaining_source_corrections':[],'compiler_executions':0,'generated_controller_executions':0,'assignment_searches':0,'old_native_rebuilds':0,'ref_mutations':0,'canonical_acceptance_claimed':False,'program':pin(Path(__file__).read_bytes())}
body=json.dumps(report,ensure_ascii=False,indent=2)+'\n';out=D/'verification_source_r1_review.json';out.write_text(body)
if out.read_text()!=body:raise AssertionError('Exact full report readback')
print(json.dumps({'status':report['status'],'checks':report['check_count'],'findings':report['mathematical_finding_count'],'report':pin(body),'program':report['program'],'source':pin(source),'audit':pin(audit)},indent=2))
