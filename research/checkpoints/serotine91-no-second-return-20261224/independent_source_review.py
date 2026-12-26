from pathlib import Path
import hashlib, json, re, ast
ROOT=Path('/workspace/scratch/ab208c869d0b')
BASE=ROOT/'research_cache/after_four_no_second_return'
OUT=Path(__file__).resolve().parent
checks=[]
def pin(raw):
 b=raw.encode() if isinstance(raw,str) else raw
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def ck(name,value):
 checks.append({'name':name,'passed':bool(value)})
 assert value,name
def decl(s,n):return s.split('theorem '+n+'\n',1)[1].split(' := by\n',1)[0]
def definition(s,n):
 start=s.index('def '+n+' '); end=re.search(r'\n(?:def |private theorem |theorem |/--)',s[start+4:])
 return s[start:start+4+end.start()].rstrip() if end else s[start:].rstrip()
raw=(BASE/'SOURCE_PACKET.json').read_text();p=json.loads(raw);f=p['files']
ck('immutable packet complete identity',pin(raw)=={'bytes':539857,'sha256':'fc602b6227d4b3313a8e7613c2e823f36e3c628689db3c6630e3a3f100969cf3','git_blob':'69df1ad532bf1ac95f2b1c358ce0c9f0d245380e'})
ck('nineteen exact file names',len(f)==19 and set(f)==set(p['pins']))
for n,s in f.items():
 ck('frozen identity '+n,pin(s)==p['pins'][n])
 ck('local exact raw '+n,(BASE/n).read_text()==s)
s=f['ElevenSixFourteenQSixteenFiveNineNoSecondReturn.lean.txt'];a=f['ImportedAudit.lean.txt'];m=json.loads(f['ENDPOINTS.json']);c=json.loads(f['CONSTRUCTION.json'])
name='actual196_q_sixteen_five_nine_no_second_return';mod=p['module'];ep=mod+'.'+name
parent=f['context/ActualUniversalSecondCenter.lean.txt'];pm=json.loads(f['context/ActualUniversalSecondCenter.ENDPOINTS.json'])
pd=decl(parent,'actual196_q_sixteen_five_nine_universal_second_center_gap');args,pg=pd.split(' :\n',1)
args2,g=decl(s,name).split(' :\n',1)
pa,peg=pm['type_examples'][0].removeprefix('example\n').split(' := by\n',1)[0].split(' :\n',1)
ex=m['type_examples'][0];ea,eg=ex.removeprefix('example\n').split(' := by\n',1)[0].split(' :\n',1)
ck('same original caller and expanded premises',args==args2==pa==ea==c['original_public_arguments'])
ck('exact complete old public type',f['PARENT_PUBLIC_TYPE.lean.txt']==pd+'\n')
ck('parent source pin',pin(parent)['sha256']=='51b6212d1381a6e0964371158ba5ee303769a1aa7ef379ff7fbc78a854cfb913')
ck('parent full expanded audit pin',pin(f['context/ActualUniversalSecondCenter.ImportedAudit.lean.txt'])['sha256']=='b89f079a344c61268c46712d9f09a49a127a3ddf21d22986d301c223e006af30')
old=pg.rsplit('\n    ) ∧ (\n',1)[1].removesuffix('\n    )');oldex=peg.rsplit('\n    ) ∧ (\n',1)[1].removesuffix('\n    )')
np='        (Q (x+1)=9 → ∀ nextPhase, ¬ NineRunState (columnSum a A) (columnSum e E) u A E L (x+2) nextPhase)'
added=old.rstrip()+' ∧\n'+np
ck('only bounded selected assertion appended',added==c['added_conclusion']==f['ADDED_CONCLUSION.lean.txt'].removesuffix('\n'))
ck('entire literal parent first conjunct',g=='    (\n'+pg+'\n    ) ∧ (\n'+added+'\n    )')
u=f['context/UniformNineRun.lean.txt'];state=definition(u,'NineRunState');body=state.split(' : Prop :=\n',1)[1]
ck('exact reviewed state source',pin(u)['sha256']=='b7061b76884f419d0beb6193a55475b2ebc5e37d596f033ceb4a78586c15f921')
se='let a := columnSum a A\n          let e := columnSum e E\n          let i := x+2\n          let k := nextPhase\n'+body
sr=json.loads(f['STATE_EXPANSION.json'])
ck('state expansion uses exact definition and bound rows',sr['original_definition']==state and sr['expanded_application']==se)
eadd=oldex.rstrip()+' ∧\n'+np.replace('NineRunState (columnSum a A) (columnSum e E) u A E L (x+2) nextPhase','('+se+')')
ck('full expanded target independently rebuilt',eg=='    (\n'+peg+'\n    ) ∧ (\n'+eadd+'\n    )' and eadd==c['expanded_added_conclusion'])
ck('complete single example application',ex=='example\n'+args+' :\n'+eg+' := by\n  exact '+ep+' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n' and len(m['type_examples'])==1)
ck('native audit renderer',a==m['audit_header']+'\n'.join(m['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in m['endpoints']))
ck('canonical audit renderer',a==m['audit_header']+ex.rstrip()+'\n\n#print axioms '+ep+'\n')
ck('all inherited profile names expanded',not re.search(r'\b(?:AfterFourNine\w+|NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile|OrdinaryNinePorts|OrdinaryNineStepProfile)\b',ex))
ck('source audit metadata exact',m['source']==pin(s)==p['source'] and m['audit']==pin(a)==p['audit'])
ck('one endpoint batched enum',m['endpoints']==[ep] and m['audit_layout']=='batched')
ck('sole retained parent import',re.findall(r'^import (.+)$',s,re.M)==m['imports']==['P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineUniversalSecondCenterGap'])
ck('audit imports target only',re.findall(r'^import (.+)$',a,re.M)==[mod])
ck('pure construction sections reconstruct exact source',''.join(c['source_sections'])==s)
proof=f['PUBLIC_PROOF.lean.txt'];h=f['PROJECTION_HELPERS.lean.txt']
ck('source helper and public body fragments exact',c['source_sections'][1]==h and c['source_sections'][4]==proof)
ck('two private and one public theorem',re.findall(r'^(?:private )?theorem (\w+)',s,re.M)==['eight_outgoing_r_low_one','no_nine_state_from_retained_continuation',name])
ck('same canonical supplied rows selected once',proof.count('hparent.2 h16 hU10 hQ11 f a e F A E hf ha he')==1)
selected='hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,\n    hEA,hLE,hroomA,hroomE,hroomL,hQPorts,hQProfile,hAfter,hNo,hNext,hSecondGap'
ck('all prior witness fields returned in original order','obtain ⟨'+selected+'⟩' in proof and 'refine ⟨'+selected+',?_⟩' in proof)
ck('retained continuation under same Q condition','hNext hQNextNine' in proof and 'hAfter.2.1.1 hCont nextPhase hCandidateState' in proof)
ck('same rows and exact z equals x plus one','(columnSum a A) (columnSum e E) u A E L (x+1) (alternatingPhase 4 r)' in proof)
ck('no replacement witness choice',not re.search(r'\b(?:choose|Classical\.choose|Classical\.choice)\b',proof))
ck('strict gap width34 retained','(Q (x+1)=9 → x+2<A/2 ∧ 34≤L)' in old)
ck('phase is universally concluded not assumed','nextPhase' not in args and '∀ nextPhase' in np)
cp=ROOT/'research_cache/after_first_four_next/ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation.lean.txt';ct=cp.read_text()
ck('exact previously reviewed continuation',pin(ct)['sha256']=='e7d30959ce87cfb38ee48d30a737dcb4191c4039dfa7cec6699f75976df558c1')
defs={n:definition(ct,n) for n in ['AfterFourNineContinuation','AfterFourNineEightOutgoing','AfterFourNineFourIncoming','AfterFourNineSevenIncoming']}
for word,num in [('Four',4),('Seven',7),('Eight',8)]:
 ck(word+' continuation actual pair','(u z='+str(num)+' → AfterFourNine'+word+'Outgoing u L (z+1) ∧' in defs['AfterFourNineContinuation'])
ck('Four incoming second field Eback zero',')) ∧\n  carry e (E-w)=0 ∧\n' in defs['AfterFourNineFourIncoming'])
ck('Seven incoming second field Eback zero','e w+2=u w ∧ carry e (E-w)=0 ∧ carry e (w+1)=0' in defs['AfterFourNineSevenIncoming'])
fields=[x.strip() for x in body.split('∧')]
ck('state has thirteen ordered fields',len(fields)==13)
ck('state sixth field actual Eback one',fields[5]=='carry e (E-i) = 1')
ck('state twelfth field actual Rlow zero',fields[11]=='carry (nextColumns (nextColumns u L) L) (i+1) = 0')
rows=[line[line.index('u w='):].removesuffix(' ∨').rstrip(')') for line in defs['AfterFourNineEightOutgoing'].splitlines() if '∧ T w=' in line]
ck('only six supplied Eight rows',len(rows)==6)
for j,row in enumerate(rows):
 ff=row.split(' ∧ ')
 ck('Eight row '+str(j+1)+' ten fields and actual Rlow one',len(ff)==10 and ff[-1]=='carry R (w+1)=1')
ck('all six exact row alternatives eliminated','rcases hRows.2 with h | h | h | h | h | h' in h and '⟨_hu,_ht,_hr,_hq,_hub,_htb,_hrb,_hul,_htl,hRL⟩' in h)
ck('actual state destructuring order','⟨_hk,_ha,_hAL,_he,_hEL,hEB,_hEBNext,_hUL,_hUB,_hTL,_hTB,hRL,_hRB⟩' in h)
ck('Four Seven exact second projections','(hContinuation.1 hFour).2.2.1' in h and '(hContinuation.2.1 hSeven).2.2.1' in h)
ck('Eight same outgoing profile used','eight_outgoing_r_low_one u L (z+1) (hContinuation.2.2 hEight).1' in h)
ck('only contradictory actual zero one cuts',h.count('hZero.symm.trans hEB')==2 and h.count('hOne.symm.trans hRL')==1)
ot=(ROOT/'research_cache/after_first_four/final/ElevenSixFourteenAfterFirstFour.lean.txt').read_text();od=definition(ot,'AfterFourOutgoingProfile')
ck('exact previously reviewed after-four source',pin(ot)['sha256']=='5f6c2678bee2d50483bb71b7298109587eb9bc8e8619097fa3c6144d8550142c')
ck('after-four first field actual cover','(u z=4 ∨ u z=7 ∨ u z=8) ∧ carry u (z+1)=0 ∧' in od)
for label,text in [('source',s),('audit',a)]:
 clean=re.sub(r'/\-.*?\-/','',text,flags=re.S)
 ck(label+' no untrusted proof mechanisms',not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|elab|run_tac|run_elab)\b',clean))
 ck(label+' no weakened checking options',not re.search(r'set_option\s+(?:linter|debug|warningAsError|typeContext\.check)',clean))
 ck(label+' balanced parentheses',clean.count('(')==clean.count(')'))
ck('no scalar enumeration',not re.search(r'\b(?:omega|interval_cases|fin_cases)\b',h))
ck('author generator parsed without execution',isinstance(ast.parse(f['build_source.py']),ast.Module))
findings=[
 'The complete actual universal-second-center endpoint is the literal first conjunct; its thirteen caller arguments are unchanged.',
 'The same canonical supplied f/a/e rows and F/A/E widths are retained; no replacement history or witness is chosen.',
 'The exact selected x/r and all prior interval, outgoing, incoming, room, continuation, strict-gap and width facts are returned in order.',
 'The new assertion is conditional on Q(x+1)=9 and excludes all NineRunState phases only at x+2; it makes no blanket later-position assertion.',
 'AfterFourOutgoingProfile supplies the exact current cover U(x+1) in {4,7,8} as its first field without an extra premise.',
 'The Four continuation makes the same E reflected carry at E-(z+1) zero, contradicting its value one in any NineRunState at z+1.',
 'The Seven continuation uses its identical second incoming field to obtain the same E reflected-carry contradiction.',
 'All six retained Eight outgoing tuples have ten correlated fields with actual R-low(w+1)=1 last; only supplied rows are projected.',
 'With w=z+1, the Eight consequence contradicts the exact R-low((z+1)+1)=0 required by NineRunState at z+1.',
 'The thirteen-field state ordering places E-back-current sixth and R-low-next twelfth, exactly matching the helper destructuring.',
 'At z=x+1 the next Nat successor is definitionally x+2; local row aliases preserve all actual functions and cut indices.',
 'Each contradiction is in an actual mandatory carry, so it excludes every phase without an independently selected bit.',
 'The entire expanded old type and new state expansion are retained and both full1 audit renderers reconstruct the frozen bytes.',
 'This report is static source/API verification only; it changes no source and claims no native acceptance, new census or global orbit contradiction.'
]
activity={'canonical_native_executions':0,'diagnostic_compiler_processes':0,'checker_executions':0,'old_native_executions':0,'ref_mutations':0,'assignment_searches':0,'inverse_orbit_queries':0,'canonical_acceptance_claim':False}
report={'schema':'p196-support-no-second-return-independent-review-v2','status':'PASS_STATIC_SOURCE_API_FULL1','reviewer':'support_witness_lean',
 'recovery_note':'An earlier in-memory review was recorded as 102 checks plus 14 findings before runtime replacement. Its raw draft and create receipts were not recovered. This is a fresh reproducible static verification of the same immutable source, not a claim of byte-identical recovery.',
 'source_owner':'40ed822353ec21ba7cc742290e7902e9a16ea2df','source_directory':'research/checkpoints/serotine91-no-second-return-20261224',
 'packet':pin(raw),'source':pin(s),'audit':pin(a),'metadata':pin(f['ENDPOINTS.json']),
 'check_count':len(checks),'checks':checks,'mathematical_finding_count':len(findings),'mathematical_findings':findings,'source_changes_requested':False,
 'original_public_arguments':args,'retained_parent_type_pin':pin(pd),'complete_expanded_example':ex,'public_proof':proof,'projection_helpers':h,'state_definition':state,'continuation_definitions':defs,'current_cover_definition':od,
 'context_pins':{'parent':pin(parent),'UniformNineRun':pin(u),'Continuation':pin(ct),'AfterFour':pin(ot)},
 'owner_readbacks':'Three independent immutable owner source/audit/metadata reads matched the frozen packet strings; separate receipt retains this observation.',**activity}
rr=json.dumps(report,ensure_ascii=False,indent=2)+'\n';(OUT/'support_source_review.json').write_text(rr)
result={'status':report['status'],'checks':len(checks),'findings':len(findings),'review':pin(rr),'program':pin(Path(__file__).read_bytes())}
(OUT/'STATIC_RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
