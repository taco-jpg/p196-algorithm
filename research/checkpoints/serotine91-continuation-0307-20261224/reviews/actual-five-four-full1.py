"""Independent static source/API review. No Lean or generated control execution."""
from pathlib import Path
import ast,hashlib,json,re

B=Path(__file__).resolve().parent
def pin(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
  'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks=[]
def ck(name,value,evidence=None):
 row={'name':name,'status':'PASS' if value else 'FAIL'}
 if evidence is not None:row['evidence']=evidence
 checks.append(row)
 if not value:raise AssertionError(name)
raw=(B/'SOURCE_PACKET.json').read_text();packet=json.loads(raw)
ck('Immutable packet byte count',len(raw.encode())==1318584)
ck('Immutable packet SHA256',pin(raw)['sha256']=='54acfb0697f0a1b28bd69ffa1074095d0591343010d167d20caaebdae0f32106')
ck('Immutable packet Git identity',pin(raw)['git_blob']=='7a976cd437c54ac3637b92a49dd4eb18a0bac3f0')
ck('Exactly twenty included files',len(packet['files'])==20)
files={}
for name,entry in packet['files'].items():
 text=entry['content'];files[name]=text;actual=pin(text)
 ck('Included byte count: '+name,actual['bytes']==entry['bytes'])
 ck('Included SHA256: '+name,actual['sha256']==entry['sha256'])
 ck('Included Git identity: '+name,actual['git_blob']==entry['git_blob'])
 ck('Local complete bytes: '+name,(B/name).read_text()==text)

MOD='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourFollowing'
NAME='actual196_q_sixteen_five_nine_swapped_r_five_four_following'
PARENT='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRReturnWidth'
PNAME='actual196_q_sixteen_five_nine_swapped_r_return_width'
GENERIC='P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing'
src=files[MOD.split('.')[-1]+'.lean.txt'];audit=files['ImportedAudit.lean.txt']
meta=json.loads(files['ENDPOINTS.json']);c=json.loads(files['CONSTRUCTION.json'])
parent=files['context/ReturnWidth.lean.txt'];pm=json.loads(files['context/ReturnWidth.ENDPOINTS.json'])
pc=json.loads(files['context/ReturnWidth.CONSTRUCTION.json'])
g=files['context/FiveFourFollowing.lean.txt'];gm=json.loads(files['context/FiveFourFollowing.ENDPOINTS.json'])
oldactual=files['context/ActualFiveReturn.helper_source.lean.txt']
prior_raw=files['context/ReturnWidth.support_source_review.json'];prior=json.loads(prior_raw)
proof=files['PUBLIC_PROOF.lean.txt'];extra=files['NEW_CONSEQUENCE.lean.txt'].rstrip('\n')
added=files['ADDED_CONCLUSION.lean.txt'].rstrip('\n');expanded_extra=files['EXPANDED_NEW_CONSEQUENCE.lean.txt'].rstrip('\n')
ck('Exact frozen source',pin(src)=={'bytes':38022,'sha256':'5ac9b928a9622c9ec6207df7de380fd600995b8207b4354d44cd3917d8e3cb39','git_blob':'56218bd956ed9342099666c252809a30ed810b19'})
ck('Exact frozen full1 audit',pin(audit)=={'bytes':203712,'sha256':'85a256a183bbc3ebd87c347392405d840f146d5d9614da8ef325066af88b3f89','git_blob':'39123b2b6fc74bfdf8611cbfee329e34803d15b9'})
ck('Prior ReturnWidth source exact',pin(parent)['sha256']=='3aee35875f7cc9a139d7ff3beca84b580c63a5d03ed9392fac7662e5b80574e9')
ck('Prior independent review exact raw pin',pin(prior_raw)=={'bytes':28221,'sha256':'756a4696d68b8144d34b0c3ba0319346fb761f5b2a6da5bcb6aaf9b570bf5aec','git_blob':'0ef207ffa4c7908f25f1bec2dcf2048674923b3d'})
ck('Prior independent review source binding',prior['source']['sha256']==pin(parent)['sha256'])
ck('Prior independent full1 verdict preserved',prior['check_count']==131 and prior['mathematical_finding_count']==18 and prior['source_edited'] is False)
ck('Generic source exact API context',pin(g)['sha256']=='7d618dbea01b394485c353607075d0a6b0e0fefbc13732a8dd8604b7134e886d')
ck('Generic source metadata agrees',{k:gm['source'][k] for k in ['bytes','sha256','git_blob']}==pin(g))
ck('Generic metadata source path exact',gm['source']['path']=='ElevenSixFourteenSwappedRFiveFourFollowing.lean.txt')
ck('Original helper-source binding',pin(oldactual)['sha256']=='6ff5b12988b915fd3d7a28f5bb1530f83da09cd29c4281bc2348bd0f63fb511b')

def public_parts(s,name):
 z=s.split('theorem '+name+'\n',1)[1]
 head,rest=z.split(' := by\n',1)
 params,goal=head.split(' :\n',1)
 body=rest.split('\n#print axioms ',1)[0]
 return params,goal,body
params,goal,body=public_parts(src,NAME)
pparams,pgoal,pbody=public_parts(parent,PNAME)
ck('All 757 original public parameter bytes retained',params==pparams==c['original_public_arguments']==pc['original_public_arguments'] and len(params.encode())==757)
ck('Public parameters agree with prior independent review',params==prior['full_public_parameters'])
ck('Whole original parent is literal first conjunct',goal=='    (\n'+pgoal+'\n    ) ∧ (\n'+added+'\n    )')
ck('Construction retained parent exact',c['retained_parent_goal']==pgoal)
ck('Full original parent called once',proof.count(PNAME)==1 and 't d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal' in proof)
ck('Parent proof result returned without alteration','refine ⟨hparent,?_⟩' in proof)
ck('Public proof frozen body exact',body==proof)
ck('Construction added goal exact',c['added_conclusion']==added)
ck('Construction new consequence exact',c['new_consequence']==extra)
ck('Whole earlier selected-x/r/n profile retained',added==pc['added_conclusion'][:-1]+' ∧\n'+extra+')')
ck('Old Q9 return-width consequence retained literally',pc['new_consequence'] in added)
ck('Existing odd-terminal alternative retained','ElevenSixFourteenSwappedRNineRun.OddCenterExitProfile' in added)
ck('Original width40 and exact x bound retained','40+2*r+2*n≤L ∧ 2*x+2*n+14≤L' in added)
ck('Original r/n/returned-index parity retained','r%2=0 ∧ n%2=0 ∧ (((((x+2)+n)+1)+1)+1)%2=0' in added)
ck('Original earlier F growth retained','carry (columnSum f F) F=1' in added and '(∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j)' in added)
ck('No new premise-level coefficient guard',all(x not in params for x in ['Q 5=16','u 10=5','Q 11=9','u (((x+2)+n)+1)=5']))
ck('New consequence guarded only by U5',extra.startswith('            (u (((x+2)+n)+1)=5 →\n'))
ck('Q4 profile is implication side', '(Q ((((x+2)+n)+1)+1)=4 →\n' in extra)
ck('Exactly old selected-x/r choice used',proof.count('hparent.2 h16 hU10 hQ11 f a e F A E hf ha he')==1)
ck('Exactly old selected-n choice used',proof.count('hRun hQNextNine hThirteen')==1)
ck('Same x/r fields returned','refine ⟨hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,' in proof)
ck('Same n and old exit fields returned','n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal,hFiveFollowing,hReturned,hReturnedWidth,?_⟩' in proof)
ck('Original outer conclusion guards used','intro h16 hU10 hQ11 f a e F A E hf ha he' in proof and 'intro hQNextNine hThirteen' in proof)
ck('No replacement witness construction',all(s not in proof for s in ['canonical_exists','Classical.choose','choose ','rcases canonical']))

helper=oldactual[oldactual.index('private theorem five_exit_is_interior'):oldactual.index('theorem actual196_q_sixteen_five_nine_swapped_r_five_return')]
source_helper=src[src.index('private theorem five_exit_is_interior'):src.index('theorem '+NAME)]
ck('Private five-exit interior helper copied byte-for-byte',helper==source_helper)
ck('Known exact helper span',pin(helper)=={'bytes':507,'sha256':'09cc6aef79d6607d6fabb16ee74e82b1eb4a2afbf702d05729c1e093e98b57e9','git_blob':'080e5a9e13151e0a5bac4ae1e2992567655d7077'})
ck('Interior helper uses same actual terminal/profile','(ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n) hTerminal hFive' in proof)
ck('Canonical A admissibility retains time and witness','NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha' in proof)
ck('Canonical E admissibility retains time and witness','NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he' in proof)
ck('Canonical U admissibility retains original current witness','NormalizationBridge.canonical_admissible (orbit 196 t) d L hd' in proof)
ck('Only those three canonical-admissibility calls',proof.count('NormalizationBridge.canonical_admissible')==3)
for x in ['u','T','R','Q','S','Z']:
 h={'u':'hcU','T':'hcT','R':'hcR','Q':'hcQ','S':'hcS','Z':'hcZ'}[x]
 width='(L+1)' if x in ['S','Z'] else 'L'
 value='1' if x=='Q' else '0'
 ck('Clock alias is explicit for '+x,f'change carry {x} {width}={value} at {h}' in proof)
ck('Two exact parent projections precede reused ancestry','have hOriginalRunParent := hparent.1.1\n  have hContinuationParent := hOriginalRunParent.1.1.1' in proof)
oldchain=oldactual[oldactual.index('  have hContinuationParent := hparent.1.1.1'):oldactual.index('  have hReturn :=',oldactual.index('  have hContinuationParent := hparent.1.1.1'))]
newchain=proof[proof.index('  have hContinuationParent :='):proof.index('  have hNew :=')]
ck('Entire known all-small ancestry retained with only corrected parent alias',newchain==oldchain.replace('hparent.1.1.1','hOriginalRunParent.1.1.1',1))
ck('All-small exact SAME W endpoint','have hSmall : ∀ j, j<L+1 → W j≤9 := hGeneric.2.1' in proof)
ck('Generic attachment actual index unchanged','(columnSum a A) (columnSum e E) u A E L ((x+2)+n)\n      haAdm heAdm hu hEA hLE hag heg hae heu hcU hcT hcR hcQ hcS hcZ\n      hSmall hBeforeExit (hFiveFollowing hFive)' in proof)
ck('Generic result second component is returned','  exact hNew.2\n'==proof[-len('  exact hNew.2\n'):])
ghead=g.split('theorem same_rows_five_following_four_or_nine\n',1)[1].split(' := by\n',1)[0]
ck('Generic API includes original width equations','(hAE : E=A+1) (hEL : L=E+1)' in ghead)
ck('Generic API uses same strict-half condition','(hBefore : i+1<A/2)' in ghead)
ck('Generic API accepts the actual FiveFollowingProfile','(hProfile : FiveFollowingProfile a e u A E L i)' in ghead)
ck('Generic API second conclusion matches Q4-or-Q9 and full profile','(Q j=4 ∨ Q j=9) ∧ (Q j=4 → FiveFourNextProfile a e u A E L i)' in ghead)

old_example=pm['type_examples'][0]
ep,eg=old_example.removeprefix('example\n').split(' := by\n',1)[0].split(' :\n',1)
new_example=meta['type_examples'][0]
nep,neg=new_example.removeprefix('example\n').split(' := by\n',1)[0].split(' :\n',1)
ck('Expanded audit parameters retain all actual arguments',nep==ep==params)
ck('Expanded original whole parent exact first conjunct',neg=='    (\n'+eg+'\n    ) ∧ (\n'+c['expanded_added_conclusion']+'\n    )')
ck('Expanded original selected-r/n profile preserved',c['expanded_added_conclusion']==pc['expanded_added_conclusion'][:-1]+' ∧\n'+expanded_extra+')')
ck('Canonical batched full1 audit renderer',audit==meta['audit_header']+new_example.rstrip()+'\n\n#print axioms '+MOD+'.'+NAME+'\n')
ck('Native batched full1 audit renderer',audit==meta['audit_header']+'\n'.join(meta['type_examples'])+'\n#print axioms '+MOD+'.'+NAME+'\n')
ck('Full1 endpoint metadata matches',[MOD+'.'+NAME]==meta['endpoints'] and len(meta['type_examples'])==1 and meta['audit_layout']=='batched')
ck('Metadata source bytes/hash/Git exact',meta['source']==pin(src))
ck('Metadata audit bytes/hash/Git exact',meta['audit']==pin(audit))

def balanced_span(s,start):
 assert s[start]=='('
 depth=0
 for i in range(start,len(s)):
  if s[i]=='(':depth+=1
  if s[i]==')':
   depth-=1
   if depth==0:return s[start:i+1]
 raise ValueError('Unclosed parenthesis')
gt=gm['type_examples'][0].split(' := by',1)[0]
pattern='(Q j=4 → '
gprof=balanced_span(gt,gt.rindex(pattern)+len(pattern))
prefix='(\nlet a := a;\nlet e := e;\nlet u := u;\nlet A := A;\nlet E := E;\nlet L := L;\nlet i := i;'
replacement='(\nlet a := columnSum a A;\nlet e := columnSum e E;\nlet u := u;\nlet A := A;\nlet E := E;\nlet L := L;\nlet i := ((x+2)+n);'
ck('Generic expanded profile has exact bound parameter prefix',gprof.startswith(prefix))
specialized=replacement+gprof[len(prefix):]
call='ElevenSixFourteenSwappedRFiveFourFollowing.FiveFourNextProfile\n                (columnSum a A) (columnSum e E) u A E L ((x+2)+n)'
ck('All new profile expansion bytes match generic alpha-specialization',expanded_extra==extra.replace(call,specialized))
ck('Expanded profile includes exact next room','m<A ∧ m<L ∧ Q j=4' in specialized)
ck('Expanded profile includes actual entry lows/backs','carry u m=1 ∧ carry u (L-m)=0 ∧\n  carry T m=0 ∧ carry T (L-m)=1 ∧\n  carry R m=0 ∧ carry R (L-m)=0' in specialized)
rows=[(5,11,2,5,0,0,1),(5,11,3,6,0,1,0),(5,11,3,7,0,1,1),(5,12,4,9,1,0,1),(6,13,7,14,0,1,0),(6,13,7,15,0,1,1),(6,14,8,16,1,0,0)]
for row in rows:
 u,t,r,q,e,th,ph=row
 literal=f'u m={u} ∧ T m={t} ∧ R m={r} ∧ Q m={q} ∧ eta={e} ∧ theta={th} ∧ phi={ph}'
 ck('Retained complete seven-row tuple '+str(row),literal in specialized and literal in g)
ck('All seven actual-carry rows and no omitted row',len(re.findall(r'u m=[56] ∧ T m=',specialized))==7)
for fact in ['carry u (m+1)=0 ∧ carry T (m+1)=1 ∧ carry R (m+1)=0','eta≤1 ∧ theta≤1 ∧ phi≤1','e m=u m+5 ∧ carry e m=0 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1','carry a m=1 ∧ a m=u m+9*carry a (A-m)','carry a (m+1)=carry a (A-m) ∧ carry a (A-m)≤1']:
 ck('Exact correlated next-profile fact: '+fact,fact in specialized)
ck('Four-tail seven coefficient cover retained','(q i=5 ∨ q i=6 ∨ q i=7 ∨ q i=9 ∨ q i=14 ∨ q i=15 ∨ q i=16)' in specialized)
opaque=r'\b(?:NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile|OrdinaryNinePorts|OrdinaryNineStepProfile|SwappedRFrame|SwappedRPoint|OddCenterExitProfile|FiveFollowingProfile|FiveNineReturnProfile|FiveFourNextProfile|FiveFourOutputProfile|FourTailPoint)\b'
ck('Full imported audit expands every named profile',re.search(opaque,new_example) is None)
ck('Source imports only the retained parent and generic Q4 API',re.findall(r'^import (\S+)',src,re.M)==[PARENT,GENERIC])
ck('Audit imports only the current module',re.findall(r'^import (\S+)',audit,re.M)==[MOD])
ck('Single public endpoint',re.findall(r'^theorem (\w+)',src,re.M)==[NAME])
ck('Only byte-identical copied private helper',re.findall(r'^private theorem (\w+)',src,re.M)==['five_exit_is_interior'])
ck('No scalar search in actual proof',all(x not in proof for x in ['omega','decide','native_decide','interval_cases','fin_cases']))
for label,text in [('source',src),('audit',audit)]:
 ck(label+' balanced parentheses',text.count('(')==text.count(')'))
 ck(label+' no proof escape',re.search(r'\b(?:sorry|admit|unsafe|native_decide|elab|run_tac)\b|^\s*axiom\s|#eval\b|#reduce\b',text,re.M) is None)
 ck(label+' no linter suppression','linter.' not in text)
ck('Author constructor parses as Python text',isinstance(ast.parse(files['build_source.py']),ast.Module))
ck('Author constructor performs no external process invocation',all(x not in files['build_source.py'] for x in ['subprocess','os.system','exec_command']))
prov=json.loads(files['PROVENANCE.json'])
ck('Generic proof review left to its assigned verifier',prov['generic_source_review_status']=='PENDING')
ck('No native/ref/census claims',all(prov[k]==0 for k in ['native_executions','new_orbit_inverse_queries','assignment_searches','ref_mutations']) and prov['canonical_acceptance_claim'] is False)

findings=[
 {'topic':'Public interface','result':'The complete 757-byte actual parameter block is unchanged: the same canonical current word, six-coordinate prefix, six actual clock hypotheses, and palindrome at t+7.'},
 {'topic':'Parent preservation','result':'The entire 28,437-byte ReturnWidth goal is the literal first conjunct. Its 168,398-byte fully expanded audit goal is also retained exactly.'},
 {'topic':'Witness preservation','result':'The proof obtains x/r once from the parent, then n once from that selected run, and returns the same three witnesses with all previous fields.'},
 {'topic':'Conditional scope','result':'The new Q4-or-Q9 and following profile occur only under the existing Q5=16, U10=5, Q11=9, Q(x+1)=9, U(x+2)=13 and selected U5 conclusion-side conditions; none is a new premise.'},
 {'topic':'Old alternatives','result':'The U4 exit, odd-center alternative, all preceding nine points, prior no-return facts and original Q9 return remain in the retained selected profile.'},
 {'topic':'Width and parity','result':'The existing bounds L>=40+2r+2n and L>=2x+2n+14, plus r/n/returned-index parity, remain conditional on the original U5/Q9 arm and are returned unchanged.'},
 {'topic':'Interior room','result':'The copied helper excludes the parent odd terminal alternative only under U5, because that alternative gives the same U coefficient equal to four. The original strict half-width premise for the generic Q4 consumer follows.'},
 {'topic':'Earlier history','result':'The supplied f/a/e canonical witnesses, their widths and actual F-to-A-to-E-to-U agreements are retained. No replacement canonical witness is selected.'},
 {'topic':'Admissibility','result':'The three canonical_admissible calls use exactly the already supplied A at t-2, E at t-1 and current U at t.'},
 {'topic':'Clock aliases','result':'All six original clock hypotheses are explicitly normalized to the local U/T/R/Q/S/Z aliases before the generic application.'},
 {'topic':'Smallness ancestry','result':'Two additional first-component projections remove ReturnWidth and FiveReturn. The remaining chain to the original all-small W conclusion is byte-identical to the previously reviewed attachment.'},
 {'topic':'Generic API application','result':'The generic call uses index i=(x+2)+n and the same A/E/U rows, growth equations, nongrowth clocks, inherited W-small fact, derived strict-half room and original FiveFollowingProfile.'},
 {'topic':'Index alignment','result':'The generic j=(i+1)+1 and m=j+1 specialize exactly to the following and next-following selected columns; the imported type changes only bound row aliases and i.'},
 {'topic':'Seven complete rows','result':'Every one of the seven U/T/R/Q/eta/theta/phi tuples is retained literally, together with next low cuts (0,1,0), the three actual reflected-bit bounds, and the full FourTailPoint profile.'},
 {'topic':'Incoming correlations','result':'The attached profile retains E_m=U_m+5, the actual E low/back/next cuts, A_m=U_m+9*A_back_m, and A_low_next=A_back_m. Thus both modulo aliases remain represented.'},
 {'topic':'Result projection','result':'hNew.2 is exactly the generic Q4-or-Q9 conjunction plus the Q4 implication. The old generic first component is already preserved through the actual parent fields.'},
 {'topic':'Full imported type','result':'The complete expanded parent and added profile are checked against their exact source contexts. Both full1 batched audit renderings reproduce the frozen audit bytes.'},
 {'topic':'Review boundary','result':'This is independent actual-source, API, witness and audit review. The generic Q4 arithmetic review remains assigned to VerificationRoute; no generic canonical acceptance is inferred.'},
 {'topic':'Execution boundary','result':'Only this static reviewer program ran. The author constructor was inspected and parsed, not executed; no Lean/compiler/checker/controller, old proof, query or ref mutation was run.'}
]
report={'schema':'p196-r91-actual-selected-q4-independent-source-review-v1',
 'status':'PASS_INDEPENDENT_FULL1_SOURCE_API_MATHEMATICS','reviewer':'support_witness_lean','author':'direct196_frontier',
 'source_owner':None,'immutable_packet':pin(raw),'immutable_packet_raw_readback_verified':True,
 'module':MOD,'endpoint':MOD+'.'+NAME,'source':pin(src),'audit':pin(audit),'metadata':pin(files['ENDPOINTS.json']),
 'prior_parent_review':{'raw':pin(prior_raw),'source':pin(parent),'checks':131,'findings':18,'reused_verbatim':True},
 'generic_api_context':{'source':pin(g),'metadata':pin(files['context/FiveFourFollowing.ENDPOINTS.json']),'mathematical_review_owner':'verification_route','this_report_does_not_certify_generic_native_acceptance':True},
 'file_pins':{n:pin(v) for n,v in files.items()},'check_count':len(checks),'checks':checks,
 'mathematical_finding_count':len(findings),'mathematical_findings':findings,'failed_checks':[],
 'source_changes_requested':[],'source_edited':False,'full_public_parameters':params,'new_consequence':extra,
 'method':'Independent Python static byte/header/profile/audit reconstruction plus manual SAME-witness and API analysis. Complete packet independently read from its immutable Git blob.',
 'review_program':pin(Path(__file__).read_text()),
 'review_program_corrections':['The first static run compared a metadata descriptor containing an extra path field with a three-field pin. The checker now verifies the three identity fields and exact path separately.','The proof-span splitter consumes the separator LF before the axiom print; its result is the saved proof including its existing terminal LF, without an additional LF. The exact comparison was corrected. No source/audit bytes changed.'],
 'compiler_processes':0,'checker_processes':0,
 'author_constructor_executions':0,'generated_controller_executions':0,'old_native_executions':0,
 'assignment_searches':0,'inverse_orbit_queries':0,'ref_mutations':0,'canonical_acceptance_claim':False}
out=json.dumps(report,ensure_ascii=False,indent=2)+'\n'
(B/'support_source_review.json').write_text(out)
print(json.dumps({'checks':len(checks),'findings':len(findings),'report':pin(out),'program':report['review_program']},indent=2))
