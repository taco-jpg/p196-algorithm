from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase13_low_one_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';base='source/P196/W20ScalarT240/';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
author=R/'frontier_pending/phase13_low_one/packet';at=(author/'api/COMPLETE_API.json').read_text();api=json.loads(at)
ck('frozen Frontier complete API',pin(at)['git_blob']=='b14088ba044a4df78e2cc539e1c9fe60b149a6cf')
txt('author/COMPLETE_API.json',at);txt('author/HANDOFF.json',(author/'HANDOFF.json').read_text())
subjects={
 'Terminal13LowOneAlgebra':('7987959bd503006e883c7b2742e7e407bf662ffc','checkpoint277/native/low13_one_algebra_first'),
 'Terminal13LowOneExcluded':('65edcc3c8b7c291c04c6c672a97730d8e691c046',None),
 'Terminal21ElevenFourthAlgebra':('6ac4d4b02292a16691efa13352a45edd05ea65ff','checkpoint276/native/phase21_eleven_fourth_algebra_first'),
 'Terminal21ElevenFourthActual':('192536de4af47c88d7f6b7e3fd516f9af4e7da87','checkpoint276/native/phase21_eleven_fourth_actual_first')}
whole={w['module']:w for w in api['whole_sources']};own=list(api['own']);called=[r for r in api['called'] if r['module'].split('.')[-1] not in subjects]
for name in ['Terminal21ElevenFourthAlgebra','Terminal21ElevenFourthActual']:
 mod=pre+name;w=whole[mod];own.extend(parse(w['source_text'],mod,w['path'])[1])
extra=[
 ('Terminal21TripleFutureActual','root_pending/checkpoint267/'+base+'Terminal21TripleFutureActual.lean',['ActualTripleProfile','caps_phase21_triple_profile']),
 ('Terminal21TripleFutureAlgebra','root_pending/checkpoint267/'+base+'Terminal21TripleFutureAlgebra.lean',['Entry','RowsProfile']),
 ('Terminal25TripleFutureActual','semantic_pending/phase25_forward/'+base+'Terminal25TripleFutureActual.lean',['caps_phase25_third_cover','caps_phase25_third_cut29_profile']),
 ('Terminal25TripleFutureAlgebra','semantic_pending/phase25_forward/'+base+'Terminal25TripleFutureAlgebra.lean',['Entry'])]
for name,path,wanted in extra:
 mod=pre+name;s=(R/path).read_text();rel='reference/'+mod.replace('.','/')+'.lean.txt';whole[mod]={'module':mod,'path':rel,'pin':pin(s),'source_text':s,'status':'ACCEPTED_REFERENCE'};called.extend(parse(s,mod,rel,wanted)[1])
for mod,w in whole.items():
 ck(mod+' relative preserved path',not Path(w['path']).is_absolute() and '..' not in Path(w['path']).parts)
 ck(mod+' whole source identity',pin(w['source_text'])==w['pin']);txt(w['path'],w['source_text'])
for r in own+called:
 s=whole[r['module']]['source_text'];sp=r['span'];n=r['module']+':'+r['name']
 ck(n+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
texts={m.split('.')[-1]:w['source_text'] for m,w in whole.items()};records={}
for r in own+called:records[(r['module'].split('.')[-1],r['name'])]=r
for n,(sha,_) in subjects.items():ck(n+' exact frozen source',pin(texts[n])['git_blob']==sha)
ck('Spec.norm equation-style signature complete',records[('Spec','norm')]['type']=='def norm : List Nat → Nat → List Nat × Nat')
def r(n,k):return records[(n,k)]
f='Terminal13LowOneExcluded';p='Terminal13LowOneAlgebra';g='Terminal21ElevenFourthActual';a='Terminal21ElevenFourthAlgebra'
body=r(f,'caps_phase14_low_one_tail_excluded')['body'];late=r(f,'caps_phase17_107639_high_excluded')['body'];gt=r(g,'caps_phase21_eleven_fourth_profile')['body']
ck('first Profile arm supplies actual h15cut5 and h17cut4','c=1 ∧ e=1 ∧ q14=[17,12,12,16,3]' in r(f,'profile_one')['type'])
ck('final original caller exposes only width6 low11 fifth1',all(x in r(f,'caps_phase13_low_one_excluded')['type'] for x in ['(hw : 6≤width)','[1,7,5*k11.val]','(hone : (rows.getD (base+13) []).getD 4 0=1)']) and 'highCarryAt' not in r(f,'caps_phase13_low_one_excluded')['type'])
ck('final cuts projected from same accepted Profile','vv.trans hone' in r(f,'caps_phase13_low_one_excluded')['body'] and '(ca.symm.trans cv) (ea.symm.trans ev)' in r(f,'caps_phase13_low_one_excluded')['body'])
for phase,dst in [(14,6),(15,6),(16,5)]:ck('middle exact crop '+str(phase),f'{phase} (by decide) 6 (by decide) hw {dst} (by decide)' in body)
ck('middle source sixth belongs to same phase14','let z := (rows.getD (base+14) []).getD 5 0' in body and 'ports14.2.2.1 z' in body)
ck('middle actual phase17 cut5 remains separate','let d0 := highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5' in body)
ck('pure sixth gates use exact two recurrence indices',all(x in r(p,'Gate')['body'] for x in ['((middle15 z a).getD 5 0+b.val)/10=1','((middle17 z a b c).getD 4 0+d.val)/10=1','z.val=9 ∧ a.val=1']))
ck('actual gate15 derived from true bcut','rw [←bcut] at rec15' in body and 'rec15.symm.trans h15' in body)
ck('actual gate17 derived from independent dcut','rw [←dcut] at rec17' in body and 'rec17.symm.trans h17' in body)
ck('trap exact B14 prefix and shared bit','rw [forced.1] at q14six' in body and 'acut.symm.trans forced.2' in body)
ck('trap B14 lower carry uses actual left boundary','low14_six _ (leftLow_le_one _ _)' in body)
ck('trap previous high digit is index5 on same B14','highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) 5=0' in body and 'rw [value14,high14] at h' in body)
ck('trap actual A13 B14 C15 rows and cut6',all(x in body for x in ['ShiftedColumnTrap.shifted_no_trap width (base+14)','(rows.getD (base+13) []) (rows.getD (base+14) []) (rows.getD (base+15) [])','6 (by decide) hw low14 high14','(by simpa only [mod14] using high15) digit14']))
ck('nonmoving supplier uses same C index i','highCarryAt C (scalarCarry ((t+1)%240)) i=1' in r('ShiftedColumnTrap','shifted_no_trap')['type'])
ck('nonmoving scalar endpoint proof retained','endB.trans exitB.symm' in r('ShiftedColumnTrap','shifted_no_trap')['body'])
ck('remaining actual bzero keeps independent c and D','rw [Zeq,aeq,beq] at q17 gate17' in body and '(middle_zero_trace c).2.2' in body and 'dcut.symm.trans dv' in body)
for phase,dst in [(17,5),(18,5),(19,5),(20,4)]:ck('late exact crop '+str(phase),f'{phase} (by decide) 5 (by decide) hw {dst} (by decide)' in late)
ck('late true high17bit fixed from caller','have av : a.val=1 := acut.trans h17' in late)
ck('late row21 actual fourth at least five retained','[9,5,11,5+2*b.val+c.val]' in late and 'rw [fourth] at cover' in late)
ck('late uses generic accepted cover same base','Terminal21ElevenFourth.caps_phase21_eleven_fourth_cover\n    width rows hc base hb' in late)
ck('generic21 eleven caller no extra inward premise','(hw : 4≤width)' in r(g,'caps_phase21_eleven_fourth_profile')['type'] and '[9,5,11]' in r(g,'caps_phase21_eleven_fourth_profile')['type'] and 'highCarryAt' not in r(g,'caps_phase21_eleven_fourth_profile')['type'])
ck('generic21 derives cut3zero from global Entry','rcases entry21 with p | p | p | p | p | p' in gt)
ck('generic21 separate short/full phase22 suffixes','shortBit,_shortCut,shortEdge' in gt and '22 (by decide) 3 (by decide)' in gt and '22 (by decide) 4 (by decide)' in gt)
ck('generic21 exact actual zero gates selected','exact ⟨p.2.1,p.2.2.2⟩' in gt and 'rec23.symm.trans cuts.1' in gt and 'rec24.symm.trans cuts.2' in gt)
ck('generic21 supplies actual future25 cover internally','Terminal25TripleFuture.caps_phase25_third_cover width rows hc base hb' in gt)
ck('generic21 retains actual29 correlation','Terminal25TripleFuture.caps_phase25_third_cut29_profile width rows hc base hb' in gt)
ck('generic21 full rows preserve free remaining bits','b≤1 ∧ c≤1 ∧ d≤1' in r(a,'Profile')['body'] and 'q23=[16,11,4,3] ∧ q24=[14,3,9,6+c] ∧ q25=[8,12,15+c]' in r(a,'Profile')['body'])
for n in subjects:ck(n+' no untrusted escape',not re.search(r'\b(?:native_decide|sorry|admit|unsafe)\b|^\s*axiom\s',texts[n],re.M))
prints={n:re.findall(r'^#print axioms (\S+)$',texts[n],re.M) for n in subjects};native=[]
for n,(_,folder) in subjects.items():
 if folder is None:continue
 nd=R/'root_pending'/folder;rt=(nd/'RECEIPT.json').read_text();rec=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text()
 ck(n+' accepted sole original',rec['status']=='PASS' and rec['exit_code']==0 and rec['original_invocations']==1)
 ck(n+' exact original source',rec['source_git_blob']==pin(texts[n])['git_blob'] and (nd/'SOURCE.lean.txt').read_text()==texts[n])
 ck(n+' exact original logs',rec['stdout_sha256']==pin(out)['sha256'] and rec['stderr_sha256']==pin(err)['sha256'])
 observed=len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",out,re.M));ck(n+' full clean selector count',observed==len(prints[n]) and 'sorryAx' not in out)
 raw=pin(Path(rec['object']).read_bytes());ck(n+' exact raw',raw['bytes']==rec['object_bytes'] and raw['sha256']==rec['object_sha256'])
 rp=txt('native/'+n+'/RECEIPT.json',rt);op=txt('native/'+n+'/STDOUT.txt',out)
 native.append({'module':pre+n,'source':pin(texts[n]),'receipt':rp,'stdout':op,'raw':raw,'observed_clean_audits':observed,'historical_driver_axiom_prints':rec['axiom_prints'],'qualification':'Historical receipt unchanged; observed count includes empty-axiom format.'})
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'current_prints':sum(map(len,prints.values())),'accepted_native_modules':len(native),'observed_clean_audits':sum(v['observed_clean_audits'] for v in native)}
complete=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':list(whole.values()),'prints':prints,'counts':counts,'author_api':pin(at),'coverage':'Frozen Frontier complete API reused and independently span/type/body checked; complete Root21 own declarations and their direct global21/25 contracts added. No new transitive native inventory.'})
findings=[
 'The final low13-one endpoint has only original caps/base, width>=6, original low11 triple and actual Q13fifth1. The accepted same-row Profile selects its unique v1 branch, supplying actual H15cut5one,H17cut4one and Q14[17,12,12,16,3]; no carry gate is added to the final caller.',
 'The middle actual transport captures independent H14/H15/H16 cut6 and H17cut5. It derives both finite gates from the corresponding actual adjacent suffix recurrences. The pure sixth-necessity conclusion therefore fixes the genuine Q14 sixth9 and H14cut6one.',
 'The b=H15cut6one case applies accepted ShiftedColumnTrap to exact A13/B14/C15 edges at t=base14,i6. Both edges are nonadvancing, C retains index6, B14 low6zero is computed with its actual left boundary, B14 high6one is retained, and previous high digit index5 iszero. The scalar endpoint is the same B14 edge endpoint. It uses i<=width, so width6 is covered without an extra strict-width assumption.',
 'The surviving bzero branch keeps c=H16cut6 independent, fixes Q17[10,7,6,3,9], and its actual cut4 gate forces H17cut5one. Actual17..20 transport then gives Q21[9,5,11,5+2b+c], with separate new phase18/19/20 inlets. Its fourth is at least5, contradicting accepted generic21 fourth0or4 at the same caps/base.',
 'The generic Root21 eleven provider derives actual H21cut3zero from the accepted global Entry. A short phase22 edge gives Q23third4, selecting actual H23cut3zero and H24cut3zero. The short depth3 bit is separate from the four depth4 bits used in the complete21..24 transport.',
 'All Root21 finite gates and the phase25 third cover are discharged from original actual rows. The full Profile retains b/c/d, Q23fourth3,Q24fourth6+c,Q25third15+c and the separate actual25-to29 Entry. The public fourth and target covers add no hidden carry or future-row hypothesis.',
 'The complete Spec.norm equation-style type/body split is verified, not split at its internal let. Root6ac/192 and Frontier798 have genuine source/log/raw PASS bindings with all10 clean selectors. Frontier65ed is source-reviewed only in this snapshot; no native result is inferred. No source mutation, finite query, or compiler replay occurred.'
]
review=save('REVIEW.json',{'status':'INDEPENDENT_SOURCE_SPEC_CALLER_PEER_CLOSED','subjects':{n:pin(texts[n]) for n in subjects},'checks':{'passed':len(checks),'failed':0},'counts':counts,'findings':findings,'native_evidence':native,'actual65ed_native':'NOT_CLAIMED_BY_THIS_SNAPSHOT','author_api':pin(at),'native_owner':'Root','reviewer_native_calls':0,'query_calls':0})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'INDEPENDENT_SOURCE_SPEC_CALLER_PEER_CLOSED','subjects':{n:pin(texts[n]) for n in subjects},'index':index,'api':complete,'review':review,'comparison':comparison,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','reviewer_native_calls':0,'query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'api':complete,'review':review,'checks':len(checks),'counts':counts}))
