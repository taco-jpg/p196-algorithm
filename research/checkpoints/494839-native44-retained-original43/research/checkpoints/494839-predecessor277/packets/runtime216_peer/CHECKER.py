from pathlib import Path
import json,re,sys,difflib
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/runtime_high13_twelve_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';base='source/P196/W20ScalarT240/';checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
actname='Terminal13TwelveSixthActual';algname='Terminal13TwelveSixthAlgebra'
actpath=R/'runtime_pending/high13_fifth12/actual_local_step_repair'/base/(actname+'.lean')
algpath=R/'runtime_pending/high13_fifth12/source02/P196/W20ScalarT240/Terminal13TwelveSixthAlgebra.lean'
oldactpath=R/'runtime_pending/high13_fifth12/source02/P196/W20ScalarT240/Terminal13TwelveSixthActual.lean'
oldalgpath=R/'runtime_pending/high13_fifth12/source/P196/W20ScalarT240/Terminal13TwelveSixthAlgebra.lean'
additions=['fifth17_lower','small_fifth_values','middle_fifth_values','small_sixth_late_zero','middle_sixth_late_one']
basecalls=['sixth14','sixth15','sixth16','fifth17','step_thirteen_six','step_fourteen_six','step_fifteen_six','step_sixteen_six','sixth_selection','sixth_value_cover','step_thirteen_seven','seventh_cell_restriction']
own=[];called=[];whole=[];texts={}
items=[
 (actname,str(actpath),None,'primary'),
 (algname,str(algpath),additions,'additive_primary'),
 ('Terminal13LowFifthEight','root_pending/checkpoint276/'+base+'Terminal13LowFifthEight.lean',['caps_low11_high13_twelve'],'reference'),
 ('Terminal13LowFifthActual','root_pending/checkpoint273/'+base+'Terminal13LowFifthActual.lean',['caps_phase13_low_fifth_profile'],'reference'),
 ('Terminal13LowFifthAlgebra','frontier_pending/phase13_low_fifth/'+base+'Terminal13LowFifthAlgebra.lean',['Profile'],'reference'),
 ('Terminal11LowWidthExtension','runtime_pending/low11_width_extension/'+base+'Terminal11LowWidthExtension.lean',['caps_low11_high13_width_seven'],'reference'),
 ('ActualPrefixForward','semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt',['caps_forward_prefix'],'reference'),
 ('ColumnNormalization','semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt','highCarryAt_eq','edge_ports'],'reference'),
 ('Spec','semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/Spec.lean.txt',['capsB','edgeB','scalarCarry'],'reference'),
 ('Terminal76BoundaryAlgebra','semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step'],'reference')]
for name,path,wanted,role in items:
 mod=pre+name;s=(R/path).read_text();rel=('source/' if role!='reference' else 'reference/')+mod.replace('.','/')+'.lean.txt';txt(rel,s);texts[name]=s
 whole.append({'module':mod,'role':role,'path':rel,'pin':pin(s),'source_text':s})
 records=parse(s,mod,rel,wanted)[1];(called if role=='reference' else own).extend(records)
 if name==algname:called.extend(parse(s,mod,rel,basecalls)[1])
for r in own+called:
 s=texts[r['module'].split('.')[-1]];sp=r['span'];n=r['source_scoped_id']
 ck(n+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' type body partition',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
act=texts[actname];alg=texts[algname];oldact=oldactpath.read_text();oldalg=oldalgpath.read_text()
ck('frozen actual successor',pin(act)['git_blob']=='216115024545736dd98513ed1b823f9962f521fe')
ck('retained actual predecessor',pin(oldact)['git_blob']=='2467d39309a5ca297ef9c08939f731fcaacf72b5')
ck('frozen additive algebra',pin(alg)['git_blob']=='31a3ff391698d86161dc3220b3bb3311f883c8c9')
ck('retained Frontier peer baseline',pin(oldalg)['git_blob']=='2298174288f016bf868045b86d63276440ab5d47')
am={r['name']:r for r in parse(act,pre+actname,'current')[1]};om={r['name']:r for r in parse(oldact,pre+actname,'prior')[1]}
gm={r['name']:r for r in parse(alg,pre+algname,'current')[1]};ogm={r['name']:r for r in parse(oldalg,pre+algname,'prior')[1]}
ck('same actual declaration names',am.keys()==om.keys())
for n in am:
 ck(n+' exact original type',am[n]['type']==om[n]['type'])
 if n!='caps_high13_sixth_seventh_profile':ck(n+' unchanged complete block',am[n]['full']==om[n]['full'])
for n in ogm:ck(n+' complete old algebra block unchanged',gm[n]['full']==ogm[n]['full'])
ck('only five additive algebra declarations',set(gm)-set(ogm)==set(additions))
for label,a,b in [('actual',act,oldact),('algebra',alg,oldalg)]:
 ck(label+' imports and options unchanged',re.findall(r'^(?:import|set_option).*$',a,re.M)==re.findall(r'^(?:import|set_option).*$',b,re.M))
ck('actual six selectors unchanged',re.findall(r'^#print axioms .*$',act,re.M)==re.findall(r'^#print axioms .*$',oldact,re.M))
replacements=[
 ('    simpa only [q13six,step_thirteen_six X.val a.val gate13] using e13',
  '    have step13 : step 13 [8,6,6,8,12,x] a.val=\n        [17,12,12,17,5,sixth14 x a.val] :=\n      step_thirteen_six x a.val gate13\n    simpa only [q13six,step13] using e13'),
 ('    simpa only [q13seven,step_thirteen_seven X.val Y.val a.val e.val\n      selected.1 (Nat.le_of_lt_succ X.isLt) gate13 link] using e13seven',
  '    have step13seven : step 13 [8,6,6,8,12,x,y] e.val=\n        [17,12,12,17,5,sixth14 x a.val,(y+1)%10+(y+e.val)%10] :=\n      step_thirteen_seven x y a.val e.val\n        selected.1 (Nat.le_of_lt_succ X.isLt) gate13 link\n    simpa only [q13seven,step13seven] using e13seven')]
rebuilt=oldact
for before,after in replacements:
 ck('single replacement '+str(pin(before)['git_blob']),rebuilt.count(before)==1);rebuilt=rebuilt.replace(before,after)
ck('whole exact two-region repair',rebuilt==act)
inverse=save('ACTUAL_INVERSE.json',{'from':pin(act),'to':pin(oldact),'regions':[{'current':a,'prior':b,'current_pin':pin(a),'prior_pin':pin(b)} for b,a in replacements],'whole_current':act,'whole_prior':oldact})
txt('history/Actual2467.lean.txt',oldact);txt('history/Algebra229817.lean.txt',oldalg)
save('ALGEBRA_ADDITION.json',{'prior':pin(oldalg),'current':pin(alg),'added':additions,'unchanged_old_declarations':list(ogm),'whole_prior':oldalg,'whole_current':alg,'baseline_peer':'779aa19a2c0dfa493603c3a9ee6559f2e66ab977','baseline_peer_checks':201})
main=am['caps_high13_sixth_seventh_profile']['body'];profile=am['ActualProfile']['body']
for name,expected in [('Terminal13LowFifthEight','e7f44aedd2799e3f0bc48d9ac9d7be4116710482'),('Terminal13LowFifthActual','bda84d64cd03d9e469a49e417d0c238fc33fa0f3'),('Terminal13LowFifthAlgebra','d6de027eb32ba86cd03216f5329b0398e389a45a'),('Terminal11LowWidthExtension','6c40c0661e8f2ad3e7b05787fc528ee12e72c0c9')]:ck(name+' exact caller supplier',pin(texts[name])['git_blob']==expected)
ck('same original caps and low11 high13 caller','(hc : capsB width rows=true)' in am['caps_high13_sixth_seventh_profile']['type'] and '(hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])' in am['caps_high13_sixth_seventh_profile']['type'] and '(scalarCarry (base+13)) 4=1)' in am['caps_high13_sixth_seventh_profile']['type'])
ck('width seven discharged by accepted same caller','Terminal11LowWidthExtension.caps_low11_high13_width_seven\n    width rows hc base hb k11 hentry h13one' in main)
ck('fifth12 and its cut5 are derived internally','Terminal13LowFifthEight.caps_low11_high13_twelve\n    width rows hc base hb k11 hentry h13one' in main)
ck('phase15 cut5 obtained from exact accepted fifth12 Profile','profile_twelve_cut k.val v.val a.val b.val c.val d.val e.val' in am['caps_high13_cut15']['body'] and 'cc.symm.trans' in am['caps_high13_cut15']['body'])
ck('phase15 profile selects only actual v12','have vp : v.val=12 := vv.trans cell' in am['caps_high13_cut15']['body'])
ck('phase13 source sixth and seventh are distinct cells','let x := (rows.getD (base+13) []).getD 5 0' in main and 'let y := (rows.getD (base+13) []).getD 6 0' in main)
ck('both source cells bounded from identical actual edge',main.count('ports13.2.2.1')==2 and 'List.mem_of_mem_take' in main)
for key,phase,depth in [('a',13,6),('b',14,6),('c',15,6),('d',16,6),('e',13,7),('f',17,5)]:
 ck(key+' exact actual cut field',f'{key}cut : {key}=highCarryAt (rows.getD (base+{phase}) []) (scalarCarry (base+{phase})) {depth}' in profile)
for phase,src,dst in [(13,6,6),(14,6,6),(15,6,6),(16,6,5),(13,7,7)]:
 ck(str((phase,src,dst))+' exact primitive crop',f'{phase} (by decide) {src} (by decide) hw{src} {dst} (by decide)' in main)
ck('actual cut13 gate joins exact scalar endpoint','have gate13 : (X.val+a.val)/10=1 := rec13.symm.trans twelve.2' in main)
ck('actual cut15 gate joins actual sixth and distinct c','rw [cell15,←ccut] at rec15' in main and 'have gate15 : (sixth15 X.val a.val b.val+c.val)/10=1 := rec15.symm.trans cut15' in main)
ck('phase13 seventh link uses true adjacent suffixes','have link : a.val=(Y.val+e.val)/10 := acut.trans rec7' in main)
ck('phase17 next cut remains separate','let f0 := highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5' in main and 'ports17.2.2.2.2.1 5' in main)
ck('phase17 fifth joins actual cut4 and cut5','rw [cell17,←fcut] at latecut' in main and 'late_cut := latecut' in main)
ck('explicit local sixth equality',replacements[0][1] in main)
ck('explicit local seventh equality',replacements[1][1] in main)
for n in ['caps_high13_sixth_seventh_profile','caps_high13_phase17_fifth_lower','caps_high13_sixth_cover','caps_high13_seventh_bounds','caps_high13_small_source_late_zero','caps_high13_middle_source_late_one']:
 ck(n+' no extra width premise','(hw' not in am[n]['type'])
 ck(n+' same caps/base','(hc : capsB width rows=true)' in am[n]['type'] and '(hb : base=0 ∨ base=80 ∨ base=160)' in am[n]['type'])
ck('small-source premise is explicit','(small :' in am['caps_high13_small_source_late_zero']['type'])
ck('middle-source premise is explicit','(middle :' in am['caps_high13_middle_source_late_one']['type'])
ck('lower bound is unconditional arithmetic','(x a b c d : Nat) : 8≤fifth17 x a b c d' in gm['fifth17_lower']['type'] and 'unfold fifth17' in gm['fifth17_lower']['body'])
ck('small closed certificate retains independent b and d','∀ b d : Fin 2' in gm['small_fifth_values']['type'] and 'fifth17 11 1 b.val 1 d.val=8' in gm['small_fifth_values']['type'] and 'fifth17 16 0 b.val 1 d.val=8' in gm['small_fifth_values']['type'])
ck('middle certificate retains all five independent bits','∀ a b c d f : Fin 2' in gm['middle_fifth_values']['type'] and 'fifth17 13 a.val b.val c.val d.val+f.val' in gm['middle_fifth_values']['type'] and 'fifth17 17 a.val b.val c.val d.val+f.val' in gm['middle_fifth_values']['type'])
ck('small corollary discharges exact gates','sixth_selection x a b c hx ha hb hc gate13 gate15' in gm['small_sixth_late_zero']['body'])
ck('middle corollary preserves x13-or17 premise','(middle : x=13 ∨ x=17)' in gm['middle_sixth_late_one']['type'])
ck('no proof escape',not re.search(r'\b(?:native_decide|sorry|admit|unsafe)\b|^\s*axiom\s',act+'\n'+alg,re.M))
ck('no finite classifier in actual body','decide +kernel' not in act)
baseline=R/'frontier_pending/high13_twelve_sixth_peer229/packet/HANDOFF.json';baseline_s=baseline.read_text()
ck('exact independent baseline handoff',pin(baseline_s)['git_blob']=='779aa19a2c0dfa493603c3a9ee6559f2e66ab977')
txt('baseline/FRONTIER_HANDOFF.json',baseline_s)
native=[]
for label,folder,source,count,pass_expected in [
 ('Algebra31a3','high13_twelve_sixth_algebra_first',alg,12,True),
 ('Actual2467','high13_twelve_sixth_actual_first',oldact,6,False),
 ('Actual216115','high13_twelve_sixth_actual_local_step_first',act,6,True)]:
 nd=R/'root_pending/checkpoint276/native'/folder;rt=(nd/'RECEIPT.json').read_text();rec=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text()
 ck(label+' exact retained source',rec['source_git_blob']==pin(source)['git_blob'] and (nd/'SOURCE.lean.txt').read_text()==source)
 ck(label+' single original',rec['original_invocations']==1)
 ck(label+' original logs exact',pin(out)['sha256']==rec['stdout_sha256'] and pin(err)['sha256']==rec['stderr_sha256'])
 ck(label+' full audit count',len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",out,re.M))==count)
 raw=None
 if pass_expected:
  ck(label+' accepted original',rec['status']=='PASS' and rec['exit_code']==0 and 'sorryAx' not in out)
  raw=pin(Path(rec['object']).read_bytes());ck(label+' exact raw',raw['bytes']==rec['object_bytes'] and raw['sha256']==rec['object_sha256'])
 else:
  ck(label+' rejected original',rec['status']!='PASS' and rec['exit_code']==1 and rec['object_bytes'] is None and 'sorryAx' in out)
  ck(label+' only two measured alias diagnostics',out.count('error:')==2 and ':138:4: error:' in out and ':186:4: error:' in out)
 rp=txt('native/'+label+'/RECEIPT.json',rt);op=txt('native/'+label+'/STDOUT.txt',out)
 native.append({'label':label,'source':pin(source),'receipt':rp,'stdout':op,'raw':raw,'status':rec['status'],'elapsed_seconds':rec['elapsed_seconds']})
prints={n:re.findall(r'^#print axioms (\S+)$',texts[n],re.M) for n in [actname,algname]}
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'current_prints':sum(map(len,prints.values())),'actual_declarations':len(am),'new_pure_declarations':len(additions),'unchanged_pure_baseline_declarations':len(ogm)}
api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts,'scope':'Complete current Actual plus five additive pure declarations; complete direct project proof/definition contracts. The sixteen unchanged original pure declarations retain the separate Frontier201 baseline peer. This is not a new transitive native inventory.'})
findings=[
 'The original low11/high13 caller supplies width7 internally from accepted6c40 and Q13fifth12/H13cut5one from e7f44. The exact bda84 Profile fixes H15cut5one at v12; no cut5 gate is added to the public caller.',
 'Every actual forward retains the same caps, base, row list, and scalar endpoint: phases13/14/15 crop6to6, phase16 crop6to5, and the separate phase13 seventh extraction crops7to7. Source cells x/y are the same row13 indices5/6, bounded by its actual edge.',
 'Six distinct inlets remain explicit: H13/H14/H15/H16 cut6, H13cut7, and H17cut5. Gate13, gate15, a=(y+e)/10, and H17cut4=(fifth17+f)/10 all come from exact adjacent carry recurrences. No unrelated bits or bases are identified.',
 'The measured2467 failure is confined to two simplifier matches on Fin aliases. Successor216115 introduces the same step equalities at local x/y before simplification. All sixteen declaration types, fifteen other full blocks, imports/options, and six selectors remain exact; the whole two-region inverse reconstructs2467.',
 'The five additive pure declarations are mathematically consistent: fifth17 is8 plus nonnegative terms; source11/a1/c1 and16/a0/c1 give sixth16zero and fifth17eight for both independent b/d values; source13 produces fifth17 in13..16 and source17 in11..14, so both middle branches have cut4one for any binary f. The stated broader11..16 bound is valid. No finite evaluation was rerun.',
 'Actual lower/cover/seventh-bound/small-zero/middle-one corollaries use the same ActualProfile. The two conditional source cases remain visible in their theorem statements. No additional selection, width, future-head, or hidden carry premise is introduced.',
 'Algebra31a3 and current Actual216115 have genuine Root original PASS outcomes with twelve and six clean audits respectively. Actual2467 remains rejected with its exact two diagnostics and no original object. All current source/log/raw identities match; no compilation or original replay was performed by this reviewer.'
]
review=save('REVIEW.json',{'status':'INDEPENDENT_BOUNDED_SOURCE_MATH_CALLER_REPAIR_REVIEW_CLOSED','subjects':[pin(alg),pin(act)],'counts':counts,'checks':{'passed':len(checks),'failed':0},'findings':findings,'native_evidence':native,'baseline_credit':{'frontier_handoff':pin(baseline_s),'checks':201,'scope':'sixteen unchanged pure declarations'},'inverse':inverse,'native_owner':'Root','reviewer_native_calls':0,'query_calls':0})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'INDEPENDENT_SOURCE_MATH_CALLER_PEER_CLOSED','subjects':[pin(alg),pin(act)],'index':index,'api':api,'review':review,'inverse':inverse,'comparison':comparison,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','reviewer_native_calls':0,'query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'api':api,'review':review,'inverse':inverse,'checks':len(checks),'counts':counts}))
