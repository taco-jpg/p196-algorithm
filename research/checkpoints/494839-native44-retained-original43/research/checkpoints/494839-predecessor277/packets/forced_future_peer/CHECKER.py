from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/root_high13_forced_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';base='source/P196/W20ScalarT240/';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
subjects={
 'Terminal17ElevenLowInlet':('root_pending/checkpoint276/'+base+'Terminal17ElevenLowInlet.lean','a40a229284b42bb1443055b8a7a59d6c8fa3c013','phase17_eleven_low_inlet_first'),
 'Terminal21ThirteenHighAlgebra':('root_pending/checkpoint276/'+base+'Terminal21ThirteenHighAlgebra.lean','b4d082ae548210111ce9525076718a392826f73f','phase21_thirteen_high_algebra_first'),
 'Terminal21ThirteenHighActual':('root_pending/checkpoint276/'+base+'Terminal21ThirteenHighActual.lean','f62a5325147416f60e4833d5853419d922aeae3d','phase21_thirteen_high_actual_first'),
 'Terminal13HighForcedFuture':('root_pending/checkpoint276/'+base+'Terminal13HighForcedFuture.lean','973c8d461271222e9783479834dd58a49417b957','high13_forced_future_first'),
 'Terminal13HighEarlySixth':('runtime_pending/high13_early_sixth/'+base+'Terminal13HighEarlySixth.lean','ba093dcc482921be01c8f090a31ae4313347a3ca',None)}
refs=[
 ('Terminal21TripleFutureActual','root_pending/checkpoint267/'+base+'Terminal21TripleFutureActual.lean',['ActualTripleProfile','caps_phase21_triple_profile']),
 ('Terminal21TripleFutureAlgebra','root_pending/checkpoint267/'+base+'Terminal21TripleFutureAlgebra.lean',['Entry','RowsProfile']),
 ('Terminal25TripleFutureActual','semantic_pending/phase25_forward/'+base+'Terminal25TripleFutureActual.lean',['caps_phase25_third_cover']),
 ('Terminal13HighTwelveFuture','semantic_pending/phase13_high_twelve_future/'+base+'Terminal13HighTwelveFuture.lean',['TwelveSelectedProfile','TwelveFutureProfile','caps_low11_high13_selected_twelve','caps_low11_high13_three_futures']),
 ('Terminal13TwelveSixthActual','runtime_pending/high13_fifth12/actual_local_step_repair/'+base+'Terminal13TwelveSixthActual.lean',['ActualProfile','caps_high13_sixth_seventh_profile','caps_high13_sixth_cover','caps_high13_small_source_late_zero']),
 ('Terminal13TwelveSixthAlgebra','runtime_pending/high13_fifth12/source02/P196/W20ScalarT240/Terminal13TwelveSixthAlgebra.lean',['fifth17','fifth17_lower']),
 ('Terminal11LowWidthBoundary','runtime_pending/low11_width_boundary/type_successor/'+base+'Terminal11LowWidthBoundary.lean',['caps_low11_width_six']),
 ('ActualPrefixForward','semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt',['caps_forward_prefix']),
 ('ColumnNormalization','semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt','highCarryAt_eq','edge_ports']),
 ('Spec','semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/Spec.lean.txt',['capsB','edgeB','scalarCarry']),
 ('Terminal76BoundaryAlgebra','semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step'])]
own=[];called=[];whole=[];texts={};decls={}
for name,path,wanted,role in [(n,t[0],None,'subject') for n,t in subjects.items()]+[(n,p,w,'reference') for n,p,w in refs]:
 mod=pre+name;s=(R/path).read_text();texts[name]=s;rel=('source/' if role=='subject' else 'reference/')+mod.replace('.','/')+'.lean.txt';txt(rel,s)
 whole.append({'module':mod,'role':role,'path':rel,'pin':pin(s),'source_text':s});rs=parse(s,mod,rel,wanted)[1];decls[name]={r['name']:r for r in rs};(own if role=='subject' else called).extend(rs)
 for r in rs:
  sp=r['span'];n=r['source_scoped_id'];ck(n+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
for name,(_,expected,_) in subjects.items():ck(name+' exact frozen source',pin(texts[name])['git_blob']==expected)
for name,expected in [('Terminal13HighTwelveFuture','f7627787e861bf89092ccfd30cf06af5aa3b291e'),('Terminal13TwelveSixthActual','216115024545736dd98513ed1b823f9962f521fe'),('Terminal13TwelveSixthAlgebra','31a3ff391698d86161dc3220b3bb3311f883c8c9'),('Terminal21TripleFutureActual','11e3c7f134ef8b045121ea6009caec57131fdf3c')]:ck(name+' exact supplier source',pin(texts[name])['git_blob']==expected)
low=decls['Terminal17ElevenLowInlet'];high=decls['Terminal21ThirteenHighActual'];pure=decls['Terminal21ThirteenHighAlgebra'];forced=decls['Terminal13HighForcedFuture'];early=decls['Terminal13HighEarlySixth']
ck('low17 finite gates exact','8≤v.val → (v.val+a.val)/10=0' in low['blocked_trace']['type'] and '(row21 v a b c d).take 3=[9,5,12]' in low['blocked_trace']['type'])
lt=low['caps_phase17_eleven_low_inlet_excluded']['type'];lb=low['caps_phase17_eleven_low_inlet_excluded']['body']
ck('low17 caller gates visible',all(s in lt for s in ['(hw : 5≤width)','[10,7,8,11,v]','(hv : 8≤v)','(scalarCarry (base+17)) 4=0)']))
for phase,dst in [(17,5),(18,5),(19,5),(20,4)]:ck('low17 exact crop '+str(phase),f'{phase} (by decide) 5 (by decide) hw {dst} (by decide)' in lb)
ck('low17 actual coefficient bound','ports17.2.2.1 v' in lb)
ck('low17 actual adjacent cut gate','rw [value17,←acut] at rec17' in lb and 'rec17.symm.trans hzero' in lb)
ck('low17 impossible third12 via original global Entry','Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb' in lb and 'rw [value21] at entry' in lb)
ht=high['caps_phase21_thirteen_high_excluded']['type'];hb=high['caps_phase21_thirteen_high_excluded']['body']
ck('high21 generic visible caller',all(s in ht for s in ['(hw : 4≤width)','.take 3=[9,5,13]','(scalarCarry (base+21)) 3=1)']) and 'k11' not in ht)
ck('high21 same-caps global profile','Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb' in hb)
ck('short depth3 bit remains separate from full depth4 bit','shortBit,_shortCut,shortEdge' in hb and '22 (by decide) 3 (by decide) (by omega) 3 (by decide)' in hb and '22 (by decide) 4 (by decide) hw 4 (by decide)' in hb)
ck('actual q23 third9 selects both zero cuts','rcases triple.2.2.2.1 with p | p | p' in hb and 'exact ⟨p.2.1,p.2.2.2⟩' in hb)
for phase,dst in [(21,4),(22,4),(23,4),(24,3)]:ck('high21 exact crop '+str(phase),f'{phase} (by decide) 4 (by decide) hw {dst} (by decide)' in hb)
ck('high21 exact cut21 gate','rec21.symm.trans cut21' in hb)
ck('high21 exact cut23 gate','rw [value23,←ccut] at rec23' in hb and 'rec23.symm.trans cuts.1' in hb)
ck('high21 exact cut24 gate','rw [value24,←dcut] at rec24' in hb and 'rec24.symm.trans cuts.2' in hb)
ck('actual phase25 cover internally supplied','Terminal25TripleFuture.caps_phase25_third_cover width rows hc base hb' in hb and 'rw [value25] at gate25' in hb)
ck('pure high21 exact three gates',all(s in pure['blocked_trace']['type'] for s in ['(v.val+a.val)/10=1','((row23 v a b).getD 3 0+c.val)/10=0','((row24 v a b c).getD 3 0+d.val)/10=0']))
for name in ['caps_low11_high13_cut17_one','caps_low11_high13_cut21_zero','caps_low11_high13_forced_future']:
 t=forced[name]['type'];ck(name+' original caller without width',all(s in t for s in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','[1,7,5*k11.val]','(scalarCarry (base+13)) 4=1)']) and '(hw' not in t)
ck('cut17 one from exact actual lower fifth',all(s in forced['caps_low11_high13_cut17_one']['body'] for s in ['caps_high13_sixth_seventh_profile width rows hc base hb k11 hentry h13one','p.q17five (fifth17_lower x.val a.val b.val c.val d.val) zero']))
ck('cut21 zero excludes actual high bit after selecting q21third13','Terminal13HighTwelveFuture.caps_low11_high13_selected_twelve' in forced['caps_low11_high13_cut21_zero']['body'] and 'Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded' in forced['caps_low11_high13_cut21_zero']['body'])
ck('ForcedFuture leaves actual H24cut3 free','cut24' not in forced['ForcedFuture']['body'])
ck('ForcedFuture exact actual carries',all(s in forced['ForcedFuture']['body'] for s in ['(scalarCarry (base+17)) 4=1','(scalarCarry (base+19)) 4=0','(scalarCarry (base+21)) 3=0','(scalarCarry (base+23)) 3=1']))
ck('ForcedFuture all eight prefixes retained',all(s in forced['ForcedFuture']['body'] for s in ['[1,15,17,3]','[6,7,14,11]','[12,15,9,3]','[9,5,13]','[18,11,6]','[16,11,8]','[14,3,18]','[8,12]']))
ck('sixth11 exact same-cut contradiction','zero_one_contra _ zero.2 one' in early['caps_low11_high13_sixth_ne_eleven']['body'])
ck('sixth16 actual cut6 extracted without identifying bits','p.acut.symm.trans azero' in early['caps_low11_high13_sixteen_cut_one']['body'])
ck('seventh lower bound uses true adjacent link','aone.symm.trans p.seventh_link' in early['caps_low11_high13_sixteen_seventh_lower']['body'] and '(Nat.le_of_lt_succ e.isLt)' in early['caps_low11_high13_sixteen_seventh_lower']['body'])
for n,r in early.items():
 if n.startswith('caps_'):ck(n+' original caller without width','(hw' not in r['type'] and '(hc : capsB width rows=true)' in r['type'] and '[1,7,5*k11.val]' in r['type'])
for n in subjects:ck(n+' no untrusted escape',not re.search(r'\b(?:native_decide|sorry|admit|unsafe)\b|^\s*axiom\s',texts[n],re.M))
native=[];prints={n:re.findall(r'^#print axioms (\S+)$',texts[n],re.M) for n in subjects}
for n,(_,_,folder) in subjects.items():
 if folder is None:continue
 nd=R/'root_pending/checkpoint276/native'/folder;rt=(nd/'RECEIPT.json').read_text();rec=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text()
 ck(n+' accepted sole original',rec['status']=='PASS' and rec['exit_code']==0 and rec['original_invocations']==1)
 ck(n+' exact original source',rec['source_git_blob']==pin(texts[n])['git_blob'] and (nd/'SOURCE.lean.txt').read_text()==texts[n])
 ck(n+' exact original logs',rec['stdout_sha256']==pin(out)['sha256'] and rec['stderr_sha256']==pin(err)['sha256'])
 observed=len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",out,re.M));ck(n+' complete clean selectors',observed==len(prints[n]) and 'sorryAx' not in out)
 raw=pin(Path(rec['object']).read_bytes());ck(n+' exact original object',raw['bytes']==rec['object_bytes'] and raw['sha256']==rec['object_sha256'])
 rp=txt('native/'+n+'/RECEIPT.json',rt);op=txt('native/'+n+'/STDOUT.txt',out)
 native.append({'module':pre+n,'source':pin(texts[n]),'receipt':rp,'stdout':op,'raw':raw,'status':'ACCEPTED_ORIGINAL','observed_clean_audits':observed,'historical_driver_axiom_prints':rec['axiom_prints'],'driver_note':'Historical receipt retained unchanged; observed count includes empty-axiom format.'})
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'current_prints':sum(map(len,prints.values())),'accepted_root_modules':len(native),'accepted_root_prints':sum(n['observed_clean_audits'] for n in native),'runtime_early_source_prints':len(prints['Terminal13HighEarlySixth'])}
api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts,'coverage':'Complete five-subject source and complete direct project proof/definition call contracts. No new transitive native inventory. Semantic-authored supplier f762 and phase25 cover are contract-bound as references, not credited as independent supplier proofs.'})
findings=[
 'The generic phase17 exclusion visibly assumes width5, actual Q17[10,7,8,11,v], v>=8 and actual H17cut4zero. It derives v<=18 from the identical actual edge, captures H17cut5, derives its quotient gate, and transports distinct omitted bits through17..20 with the genuine moving20 crop5to4. The resulting actual Q21third12 contradicts the accepted global Entry; no low11 hypothesis is silently imported.',
 'The generic phase21 high-inlet exclusion visibly assumes width4, actual Q21[9,5,13] and H21cut3one. The global triple profile and a separate depth3 phase22 edge give Q23third9, selecting actual H23cut3zero and H24cut3zero. The short H22cut3 witness is never equated with the later full H22cut4 witness.',
 'Its four full edges21..24 retain separate actual cut4 bits and moving24 crop4to3. All three arithmetic gates come from actual adjacent suffix recurrences. The phase25 third cover is discharged from original caps at the same base, not added to the public caller. The finite certificate preserves all four independent bits and exactly the three quotient premises.',
 'The forced high13 composition keeps only original caps/base/low11/H13cut4one. Runtime ActualProfile supplies its genuine Q17 prefix and nonnegative fifth17 lower8; binary actual H17cut4zero is excluded by the generic phase17 theorem. The accepted selected profile then fixes Q21third13. Its actual high inlet is excluded by the generic phase21 theorem, fixing H21cut3zero.',
 'The final structure therefore selects exactly the middle accepted future: H17cut4one,H19cut4zero,H21cut3zero,H23cut3one; Q18[1,15,17,3],Q19[6,7,14,11],Q20[12,15,9,3],Q21[9,5,13],Q22[18,11,6],Q23[16,11,8],Q24[14,3,18],Q25[8,12]. It intentionally leaves H24cut3 unrestricted. No different-base words are identified.',
 'Runtime early-sixth ba093 is a thin same-caller consumer. Source sixth11 conflicts with the same actual H17cut4one. Source sixth16 forces its actual H13cut6one; the separate H13cut7 binary witness and original adjacent suffix link then give source seventh>=9. Its cover drops only11 from the existing seven-value cover. No new finite gate or additional width premise appears.',
 'All four Root subjects have exact genuine PASS source/log/raw bindings; empty-axiom prints are counted alongside standard prints while historical receipt counters remain unchanged. Runtime ba093 is reviewed as source-only in this snapshot. No source edit, compiler invocation, finite query or accepted replay was performed.'
]
review=save('REVIEW.json',{'status':'INDEPENDENT_BOUNDED_SOURCE_SPEC_CALLER_PEER_CLOSED','subjects':{n:pin(texts[n]) for n in subjects},'counts':counts,'checks':{'passed':len(checks),'failed':0},'findings':findings,'native_evidence':native,'runtime_early_native':'NO_OUTCOME_CLAIMED_BY_THIS_SOURCE_SNAPSHOT','supplier_credit':{'runtime_current_peer':'0539d0d9787fd51c01079cc292db1ad56df976fb','semantic_authored_supplier_math':'not independently recredited'},'reviewer_native_calls':0,'query_calls':0,'native_owner':'Root'})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'INDEPENDENT_BOUNDED_SOURCE_SPEC_CALLER_PEER_CLOSED','subjects':{n:pin(texts[n]) for n in subjects},'index':index,'api':api,'review':review,'comparison':comparison,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','reviewer_native_calls':0,'query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'api':api,'review':review,'checks':len(checks),'counts':counts}))
