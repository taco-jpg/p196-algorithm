from pathlib import Path
import json,re,sys,difflib
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/cp275_boundary_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';base='source/P196/W20ScalarT240/';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
items=[
 ('Terminal11LowWidthExtension','runtime_pending/low11_width_extension/'+base+'Terminal11LowWidthExtension.lean',None),
 ('Terminal24SelectedFourthAlgebra','root_pending/checkpoint275/'+base+'Terminal24SelectedFourthAlgebra.lean',None),
 ('Terminal24SelectedFourthActual','root_pending/checkpoint275/'+base+'Terminal24SelectedFourthActual.lean',None),
 ('Terminal11LowWidthBoundary','runtime_pending/low11_width_boundary/type_successor/'+base+'Terminal11LowWidthBoundary.lean',['caps_low11_width_six']),
 ('Terminal11LowSixthAlgebra','root_pending/checkpoint274/'+base+'Terminal11LowSixthAlgebra.lean',['prefix12','HighTailProfile','HighProfile']),
 ('Terminal11LowSixthActual','root_pending/checkpoint274/'+base+'Terminal11LowSixthActual.lean',['caps_low11_sixth_high_profile']),
 ('Terminal13LowFifthRefined','root_pending/checkpoint274/'+base+'Terminal13LowFifthRefined.lean',['NineCover','caps_phase13_nine_cover']),
 ('Tail','semantic_pending/runtime_low11_width_peer/packet/reference/P196/W20ScalarT240/Tail.lean.txt',['tailDigit','caps_scalar_tail']),
 ('Terminal21SelectedFutureAlgebra','semantic_pending/phase21_selected_future/'+base+'Terminal21SelectedFutureAlgebra.lean',['FutureProfile','profile_cut23','profile_cut24']),
 ('Terminal21SelectedFutureActual','root_pending/checkpoint274/'+base+'Terminal21SelectedFutureActual.lean',['ActualSelectedFuture','caps_low11_high13_future']),
 ('Terminal25TripleFutureAlgebra','semantic_pending/phase25_forward/'+base+'Terminal25TripleFutureAlgebra.lean',['Entry','entry_third_cover']),
 ('Terminal25TripleFutureActual','semantic_pending/phase25_forward/'+base+'Terminal25TripleFutureActual.lean',['caps_phase25_third_cut29_profile']),
 ('ActualPrefixForward','semantic_pending/root_cp274_actual_peer/packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt',['caps_forward_prefix']),
 ('ColumnNormalization','semantic_pending/root_cp274_actual_peer/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt','highCarryAt_eq','edge_ports']),
 ('Terminal76BoundaryAlgebra','semantic_pending/phase17_low_fourth_codegen_repair/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step']),
 ('Spec','semantic_pending/root_cp274_actual_peer/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['scalar','capsB'])]
own=[];called=[];whole=[];texts={}
for name,path,wanted in items:
 mod=pre+name;s=(R/path).read_text();rel=('source/' if wanted is None else 'reference/')+mod.replace('.','/')+'.lean.txt';txt(rel,s);texts[mod]=s;whole.append({'module':mod,'path':rel,'pin':pin(s),'source_text':s,'role':'primary' if wanted is None else 'reference'})
 records=parse(s,mod,rel,wanted)[1];(own if wanted is None else called).extend(records)
 for r in records:
  sp=r['span'];n=r['source_scoped_id'];ck(n+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])

current=texts[pre+'Terminal24SelectedFourthAlgebra'];before=(R/'semantic_pending/phase21_selected_future/source/P196/W20ScalarT240/Terminal24SelectedFourthAlgebra.lean').read_text()
ck('old92e exact',pin(before)['git_blob']=='92e0ccc2a13b61610683445f50b3d557edc46918');ck('current343 exact',pin(current)['git_blob']=='343f2bc5f2a437eb2277adf5406bcca16f13b9ba')
br={r['name']:r for r in parse(before,pre+'Terminal24SelectedFourthAlgebra','before')[1]};cr={r['name']:r for r in own if r['module']==pre+'Terminal24SelectedFourthAlgebra'}
ck('nine declaration names preserved',set(br)==set(cr) and len(cr)==9)
for n,r in br.items():
 ck(n+' unchanged type',r['type']==cr[n]['type'])
 if n!='scalar_link':ck(n+' unchanged full block',r['full']==cr[n]['full'])
oldline='    subst d\n';newline='    rw [d0] at row cut ⊢\n'
ck('exact single proof-line replacement',before.count(oldline)==1 and before.replace(oldline,newline)==current)
edits=[{'before_span':[a,b],'after_span':[c,d],'before':before[a:b],'after':current[c:d]} for op,a,b,c,d in difflib.SequenceMatcher(None,before,current,autojunk=False).get_opcodes() if op!='equal']
forward=before
for e in reversed(edits):a,b=e['before_span'];forward=forward[:a]+e['after']+forward[b:]
back=current
for e in reversed(edits):a,b=e['after_span'];back=back[:a]+e['before']+back[b:]
ck('forward inverse exact',forward==current);ck('backward inverse exact',back==before)
inverse=save('EXACT_INVERSE.json',{'before':pin(before),'current':pin(current),'before_source':before,'current_source':current,'edits':edits,'public_type_changes':0,'changed_declarations':['scalar_link'],'qualification':'A measured subst choice selected the cut equation. The exact successor explicitly rewrites d0 in row, cut and target; no arithmetic statement or assumption changed.'})
txt('history/REJECTED_92E_SOURCE.lean.txt',before)
ext=texts[pre+'Terminal11LowWidthExtension'];act=texts[pre+'Terminal24SelectedFourthActual'];orown={r['module']+':'+r['name']:r for r in own}
ck('Runtime extension exact6c40',pin(ext)['git_blob']=='6c40c0661e8f2ad3e7b05787fc528ee12e72c0c9')
ck('Root physical24 exact934',pin(act)['git_blob']=='934a55494df4e4b814ef26af79a7391bc32e967e')
ck('width extension five existential binders and six conjuncts','⟨j,z,a,b,c,_q11,_zz,_aa,_ba,_ca,p⟩' in ext)
ck('all three actual tail profile arms retained','rcases p.2 with low | middle | high' in ext and 'j.val 9 low.1' in ext and 'j.val 9 middle.1' in ext and 'j.val 18 high.1' in ext)
ck('exact original width6 scalar boundary','caps_scalar_tail 6 rows hc (base+12)' in ext)
ck('typed sixth cell before take rewrite','have cell : ((rows.getD (base+12) []).take 6).getD 5 0=' in ext)
ck('fifth-length prefix12 definition',texts[pre+'Terminal11LowSixthAlgebra'].count('[3,14,1+9*k,(if j<2 then 5 else 14),(if j=0 ∨ j=2 then 3 else 12)]')==1)
ck('appended sixth reduces definitionally','change (rows.getD (base+12) []).getD 5 0=v at cell' in ext)
ck('source width7 derived from accepted low11 boundary','rcases six_or_seven width hw with rfl | hseven' in ext)
ck('nine-cover uses identical actual base and caller','(Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k hentry)' in ext)
ck('actual24 three separate ports','let c23 := highCarryAt' in act and 'let d24 := highCarryAt' in act and '(scalarCarry (base+24)) 4 := aa' in act)
ck('actual24 original fourth copied','let v := (rows.getD (base+24) []).getD 3 0' in act)
ck('actual24 original width derived','Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry' in act)
ck('actual24 moving crop4 to3','24 (by decide) 4 (by decide) (by omega) 3 (by decide)' in act)
ck('actual24 beta-reduced value type','have value : ((rows.getD (base+25) []).take 3).getD 2 0=' in act)
ck('actual24 exact adjacent recurrence','(scalarCarry (base+24)) 3 (by rw [ports24.1]; omega)' in act and 'have cut : (V.val+a.val)/10=D.val := rec24.symm' in act)
ck('phase25 Entry is internally discharged','Terminal25TripleFuture.caps_phase25_third_cut29_profile width rows hc base hb' in act)
ck('physical link one actual call','exact selected_phase24_link _ _ C D _ _ _ _ future V a _ _ _ _ cut entry edge24' in act)
for mod,n in [(pre+'Terminal11LowWidthExtension','caps_low11_high13_width_seven'),(pre+'Terminal11LowWidthExtension','caps_low11_phase13_nine_cover'),(pre+'Terminal24SelectedFourthActual','caps_low11_high13_phase24_link')]:
 ck(n+' no public width premise','(hw :' not in orown[mod+':'+n]['type'])

native=[]
for name,folder,count,failed in [
 ('Terminal11LowWidthExtension','low11_width_extension_first',3,False),
 ('Terminal24SelectedFourthAlgebra','phase24_selected_fourth_explicit_zero_first',7,False),
 ('Terminal24SelectedFourthActual','phase24_selected_fourth_actual_first',1,False),
 ('Terminal24SelectedFourthAlgebra','phase24_selected_fourth_algebra_first',7,True)]:
 nd=R/'root_pending/checkpoint275/native'/folder;rt=(nd/'RECEIPT.json').read_text();rec=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text();source=(nd/'SOURCE.lean.txt').read_text();expected=before if failed else texts[pre+name]
 ck(folder+' exact original source',source==expected and rec['source_git_blob']==pin(source)['git_blob'] and rec['original_invocations']==1)
 ck(folder+' exact stdout',pin(out)['sha256']==rec['stdout_sha256']);ck(folder+' exact stderr',pin(err)['sha256']==rec['stderr_sha256'])
 observed=len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",out,re.M));ck(folder+' printed selector count',observed==count)
 if failed:
  ck(folder+' rejected original retained',rec['exit_code']==1 and rec['object_sha256'] is None and 'sorryAx' in out and "'change' tactic failed" in out)
 else:
  ck(folder+' accepted original',rec['status']=='PASS' and rec['exit_code']==0 and 'sorryAx' not in out)
  raw=pin(Path(rec['object']).read_bytes());ck(folder+' exact raw',raw['bytes']==rec['object_bytes'] and raw['sha256']==rec['object_sha256'])
 rp=txt('native/'+folder+'/RECEIPT.json',rt);op=txt('native/'+folder+'/STDOUT.txt',out);txt('native/'+folder+'/STDERR.txt',err)
 native.append({'module':pre+name,'source':pin(source),'receipt':rp,'stdout':op,'status':'REJECTED_ORIGINAL' if failed else 'ACCEPTED_ORIGINAL','elapsed_seconds':rec['elapsed_seconds'],'observed_prints':observed,'historical_receipt_axiom_prints':rec['axiom_prints'],'object':None if failed else raw})
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'current_prints':11}
api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'counts':counts,'native_observations':native,'scope_qualification':'Independent caller review covers the two new Actual modules. The phase24 pure module is the reviewer\'s prior authored mathematics; its new Root proof-only repair is reviewed as an exact delta, not credited as independent reproof.'})
review=save('REVIEW.json',{'status':'BOUNDED_ACTUAL_CALLER_AND_PROOF_DELTA_PEER_CLOSED','sources':{n:pin(texts[pre+n]) for n in ['Terminal11LowWidthExtension','Terminal24SelectedFourthAlgebra','Terminal24SelectedFourthActual']},'counts':counts,'checks':{'passed':len(checks),'failed':0},'findings':['Runtime width6 uses exactly five existential binders followed by the six conjuncts of caps_low11_sixth_high_profile. Every HighTailProfile arm supplies the same actual Q12 six-prefix, with sixth9 or18.','prefix12 is definitionally a five-element list for every k/j; appending[v] makes getD5 exactlyv even when its internal if expressions are unreduced. The typed cell equality avoids the earlier beta-redex rewrite issue.','The width6 scalar tails are8/14/2 at base0/80/160. Neither9 nor18 matches; width>=7 follows from accepted width>=6 without changing caps or rows. The third public endpoint merely supplies that proven width to accepted NineCover.','Phase24 actual retains separate H23cut3, H24cut3 and H24cut4. It copies the exact actual fourth coefficient, uses one real moving24 edge4to3, and discharges the adjacent high-carry equation on that identical word.','The actual Q25 Entry is supplied internally for the same original caps/base. There is no caller Selection, carry gate, assumed periodicity, or width premise.','The phase24 scalar_link successor changes exactly one line, preserving all9 declaration types,8 other full blocks,imports/options and7 audits. The first92e change-tactic failure is retained; current343 is accepted.'],'native_observations':native,'source_edits':0,'reviewer_native_calls':0,'query_calls':0,'scope_qualification':'The current Actuals are independently reviewed. The original phase24 algebra was authored in this lane; only its Root-authored proof delta is newly peer-reviewed here.'})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0})
txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'BOUNDED_ACTUAL_CALLER_AND_PROOF_DELTA_PEER_CLOSED','index':index,'api':api,'review':review,'inverse':inverse,'comparison':comparison,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'reviewer_native_calls':0,'query_calls':0,'source_edits':0});print(json.dumps({'handoff':handoff,'index':index,'api':api,'review':review,'inverse':inverse,'checks':len(checks),'counts':counts}))
