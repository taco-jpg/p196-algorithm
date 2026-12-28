from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/root_low13_fifth_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
ref=R/'semantic_pending/root_low_fifth_peer/packet/reference/P196/W20ScalarT240'
items=[
 ('Terminal13LowFifthActual',R/'root_pending/checkpoint273/source/P196/W20ScalarT240/Terminal13LowFifthActual.lean',None,'bda84d64cd03d9e469a49e417d0c238fc33fa0f3'),
 ('Terminal13LowFifthClosed',R/'root_pending/checkpoint273/source/P196/W20ScalarT240/Terminal13LowFifthClosed.lean',None,'277fe9d0f066db14d5cd29c067ed3b31a43d81cf'),
 ('Terminal13LowFifthAlgebra',R/'frontier_pending/phase13_low_fifth/source/P196/W20ScalarT240/Terminal13LowFifthAlgebra.lean',['row14','row15','row16','row17','Profile','FifthCover','certificate','profile_cover'],'d6de027eb32ba86cd03216f5329b0398e389a45a'),
 ('Terminal11ZeroFiveFifthClosed',R/'root_pending/checkpoint272/source/P196/W20ScalarT240/Terminal11ZeroFiveFifthClosed.lean',['caps_phase13_low11_eight_future'],'666d95b060388c09786fdfe0cc786366a076fc40'),
 ('Terminal17LowFourthActual',R/'root_pending/checkpoint273/source/P196/W20ScalarT240/Terminal17LowFourthActual.lean',['caps_phase17_low_fourth_cover'],'e0f5ee5419f289cff21ae63db2f1e22a4f583706'),
 ('Terminal17LowFourthAlgebra',R/'semantic_pending/phase17_low_fourth_codegen_repair/source/P196/W20ScalarT240/Terminal17LowFourthAlgebra.lean',['FourthCover'],'9e86fb03c3976a4150349fad67a384d2f5ed3dc7'),
 ('Terminal15LowFifthDeadEnd',R/'frontier_pending/phase15_low_fifth_dead/source/P196/W20ScalarT240/Terminal15LowFifthDeadEnd.lean',['caps_phase16_three_nine_low_cuts_excluded','caps_phase15_81161114_excluded'],'ea0f3b989463d57f930a236793831f398350a3b9'),
 ('MovingColumnDeadEnds',R/'root_pending/checkpoint264/source/P196/W20ScalarT240/MovingColumnDeadEnds.lean',['moving_no_low_dead_end'],'1916a7f10d400c18816cf4be71c6e6ab73ffc8b4'),
 ('Spec',ref/'Spec.lean.txt',['capsB','edgeB','scalarCarry'],'de7351243e4138128234e625253cd72c0a45e6e8'),
 ('ColumnNormalization',ref/'ColumnNormalization.lean.txt',['highCarryAt','highCarryAt_eq','edge_ports'],'cfdebe634cd209b4b2d14224c280c69b395cac4c'),
 ('ActualPrefixForward',ref/'ActualPrefixForward.lean.txt',['caps_forward_prefix'],'833866648ac7576893da7d2960736e2f97e4bd41')]
own=[];called=[];whole=[]
for n,p,wanted,sha in items:
 s=p.read_text();m=pre+n;ck(n+' exact source',pin(s)['git_blob']==sha);rel=('source/' if wanted is None else 'reference/')+m.replace('.','/')+'.lean.txt';txt(rel,s);whole.append({'module':m,'path':rel,'pin':pin(s),'source_text':s,'role':'primary' if wanted is None else 'reference'});rs=parse(s,m,rel,wanted)[1]
 ck(n+' complete selected records',wanted is None or {r['name'] for r in rs}==set(wanted))
 if wanted is None:own+=rs
 else:called+=rs
 for r in rs:
  sp=r['span'];label=m+':'+r['name'];ck(label+' character span',s[sp['char_start']:sp['char_end']]==r['full']);ck(label+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(label+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(label+' '+f,pin(r[f])==r[f+'_pin'])
actual=whole[0]['source_text'];closed=whole[1]['source_text'];dead=next(q['source_text'] for q in whole if q['module']==pre+'Terminal15LowFifthDeadEnd')
for r in own:
 if r['visibility']=='private' or not r['name'].startswith('caps_'):continue
 ck(r['name']+' original caps/base/width caller',all(x in r['type'] for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','(hw : 5≤width)','(hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])']))
 ck(r['name']+' no hidden Selection premise','Selection' not in r['type'])
ck('accepted low11 future supplies matching k','Terminal11ZeroFiveFifthClosed.caps_phase13_low11_eight_future width rows hc base hb hw k11 hentry' in actual)
for phase,letter in [(13,'a'),(14,'b'),(15,'c'),(16,'d')]:
 ck(str(phase)+' exact independent cut5',f'have {letter}cut : {letter}.val=highCarryAt (rows.getD (base+{phase}) []) (scalarCarry (base+{phase})) 5' in actual)
 ck(str(phase)+' same actual forward row',f'{phase} (by decide) 5 (by decide) hw' in actual)
ck('moving16 crops5 to4','16 (by decide) 5 (by decide) hw 4 (by decide)' in actual)
ck('actual phase17 cut4 retained','have ecut : E.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4 := rfl' in actual)
ck('phase13 actual quotient gate','rec13.symm.trans ka.symm' in actual)
ck('phase15 actual quotient gate','rec15.symm.trans h15' in actual)
ck('same actual phase17 cover uses k/triple/carry','width rows hc base hb (by omega) k q17triple h17' in actual)
ck('three finite certificate premises discharged internally','certificate k V a b c d E gate13 gate15 cover17' in actual)
ck('complete actual suffix tuple exported','⟨k,V,a,b,c,d,E,ka,rfl,acut,bcut,ccut,dcut,ecut,q13,?_⟩' in actual)
ck('dead-end call retains original same caps and actual zero cuts','Terminal15LowFifthDeadEnd.caps_phase15_81161114_excluded width rows hc base hb hw' in closed and 'q15 q16 (ca.symm.trans c0) (da.symm.trans d0) (ea.symm.trans e0)' in closed)
ck('binary actual phase17 carry split only','rcases (by omega : e.val=0 ∨ e.val=1) with e0 | e1' in closed)
ck('final physical cut projected with correct orientation','exact ea.symm.trans e1' in closed)
ck('high branch selected by original H13cut4','have k1 : k.val=1 := ka.trans h13one' in closed)
ck('physical dead-end actual A/B/C edges','moving_no_low_dead_end width (base+16)' in dead and 'edgeA edge16 clockA advanceA modes.2.2.1 modes.2.2.2' in dead)
ck('physical dead-end moving cut5/Ccut4','5 (by decide) hw lowA highA lowB5 hB highC previous' in dead and '(scalarCarry ((base+16+1)%240)) (5-1)=0' in dead)
ck('physical previous reverse digit9','highDigitAt_eq (rows.getD (base+16) []) (scalarCarry (base+16)) 4 bi4' in dead and 'rw [hBfifth,hB]' in dead)
ck('physical low A resets at source15 fifth14','lowA5' in dead and 'have lowA4' in dead and 'have nextA5' in dead)
ck('physical low B resets at source16 fourth3 then fifth9','have lowB4' in dead and 'rw [hBfifth,lowB4]' in dead)
history=R/'root_pending/checkpoint273/native/low13_fifth_closed_first';before=(history/'SOURCE.lean.txt').read_text();ck('exact rejected predecessor',pin(before)['git_blob']=='da5013dfc9d74de3e06c77dc30813975be46114e');bo={r['name']:r for r in parse(before,pre+'Terminal13LowFifthClosed','before')[1]};co={r['name']:r for r in own if r['module']==pre+'Terminal13LowFifthClosed'};changed=[]
for n,r in bo.items():
 ck(n+' exact public statement',r['type']==co[n]['type'])
 if r['full']!=co[n]['full']:changed.append(n)
ck('only one proof body changed',changed==['caps_phase17_low_eight_twelve_one']);name=changed[0];ck('whole forward inverse',before.replace(bo[name]['full'],co[name]['full'],1)==closed);ck('whole reverse inverse',closed.replace(co[name]['full'],bo[name]['full'],1)==before)
inv=save('EXACT_INVERSE.json',{'before':pin(before),'current':pin(closed),'name':name,'before_block':bo[name]['full'],'current_block':co[name]['full'],'before_source':before,'current_source':closed,'public_types_unchanged':True,'other_full_blocks_unchanged':True})
for fn in ['SOURCE.lean.txt','RECEIPT.json','STDOUT.txt','STDERR.txt']:txt('history/rejected_da501/'+fn,(history/fn).read_text())
original=json.loads((history/'RECEIPT.json').read_text());ck('rejected original retained',original['exit_code']==1 and original['source_git_blob']==pin(before)['git_blob'] and 'error: unknown tactic' in (history/'STDOUT.txt').read_text())
native=[]
for name,sha,audits in [('low13_fifth_actual_first','bda84d64cd03d9e469a49e417d0c238fc33fa0f3',2),('low13_fifth_closed_fin_split_first','277fe9d0f066db14d5cd29c067ed3b31a43d81cf',4)]:
 p=R/'root_pending/checkpoint273/native'/name;d=json.loads((p/'RECEIPT.json').read_text());stdout=(p/'STDOUT.txt').read_text();ck(name+' exact one successful original',d['status']=='PASS' and d['exit_code']==0 and d['original_invocations']==1 and d['source_git_blob']==sha);ck(name+' clean exact audits',d['axiom_prints']==audits and stdout.count('depends on axioms:')==audits and 'sorryAx' not in stdout);raw=pin(Path(d['object']).read_bytes());ck(name+' exact accepted raw',raw['bytes']==d['object_bytes'] and raw['sha256']==d['object_sha256']);rp=txt('native/'+name+'/RECEIPT.json',(p/'RECEIPT.json').read_text());txt('native/'+name+'/STDOUT.txt',stdout);txt('native/'+name+'/STDERR.txt',(p/'STDERR.txt').read_text());native.append({'source':sha,'receipt':rp,'object':raw,'audits':audits,'elapsed_seconds':d['elapsed_seconds'],'native_owner':'Root'})
prints=[{'module':q['module'],'command':'#print axioms '+n} for q in whole[:2] for n in re.findall(r'^#print axioms (\S+)$',q['source_text'],re.M)];counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_ROOT_LOW13_FIFTH_CURRENT_DIRECT_API_V1','own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts,'qualification':'Complete Root Actual/Closed declarations and direct custom supplier contracts. Accepted parent proofs are reused, not independently reproved. Low17 algebra is reviewer-authored and separately qualified.'})
review=save('REVIEW.json',{'status':'INDEPENDENT_ROOT_SOURCE_SPECIFICATION_CALLER_PEER_CLOSED','subjects':[q['pin'] for q in whole[:2]],'counts':counts,'checks':{'passed':len(checks),'failed':0},'findings':['Actual13 starts from original SAME caps/base,width>=5 and low11 triple; its k equals actual H13cut4 and already equals the linked H17cut3 through accepted666d.','The four physical suffixes at13..16 cut5 remain distinct; moving16 crops5 to4 and e is the actual phase17 cut4. The three finite premises are all internally discharged.','High-twelve selects only the two literal Profile arms with Q15=[8,11,6,11,14],Q16=[17,2,14,3,9],H15cut5=H16cut5=0. The physical contradiction assumes only the remaining actual H17cut4=0 case.','The accepted moving16 low-dead-end call uses identical source15/source16/source17, index5 and C index4; actual scalar endpoints are unchanged. Source15 fifth14 forces lowA5=1; source16 fourth3/fifth9 forces lowB5=0 and reverse digit9.','The explicit Fin2 split replaces only the unavailable by_contra tactic. No public statement, additional selection gate, width premise, actual row or carry was changed.'],'native':native,'rejected_predecessor':pin(before),'inverse':inv,'limitations':'This necessary profile and high-twelve carry restriction do not by themselves exclude the complete low11 branch.','reviewer_native_calls':0,'query_calls':0,'source_edits':0})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};idx=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'INDEPENDENT_ROOT_ACTUAL_CLOSED_PEER_COMPLETE','subjects':[q['pin'] for q in whole[:2]],'index':idx,'api':api,'review':review,'inverse':inv,'comparison':comp,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_qualification':'Both exact current Root originals accepted;2+4 clean audits. Rejected da501 retained.','reviewer_native_calls':0,'query_calls':0});print(json.dumps({'handoff':handoff,'index':idx,'api':api,'review':review,'inverse':inv,'checks':len(checks),'counts':counts}))
