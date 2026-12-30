from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/root_high13_thirteen_late_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';base='source/P196/W20ScalarT240/';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
items=[
 ('Terminal13HighThirteenLateActual','root_pending/checkpoint276/'+base+'Terminal13HighThirteenLateActual.lean',None),
 ('Terminal13LowFifthEight','root_pending/checkpoint276/'+base+'Terminal13LowFifthEight.lean',None),
 ('Terminal13HighThirteenEarlyActual','semantic_pending/phase13_high_thirteen_transport/'+base+'Terminal13HighThirteenEarlyActual.lean',['caps_low11_thirteen_phase17_prefix']),
 ('Terminal11LowWidthBoundary','runtime_pending/low11_width_boundary/type_successor/'+base+'Terminal11LowWidthBoundary.lean',['caps_low11_width_six']),
 ('Terminal11LowWidthExtension','runtime_pending/low11_width_extension/'+base+'Terminal11LowWidthExtension.lean',['caps_low11_phase13_nine_cover']),
 ('Terminal11LowSixthActual','root_pending/checkpoint274/'+base+'Terminal11LowSixthActual.lean',['caps_phase13_one_fifth_refined']),
 ('Terminal13LowFifthRefined','root_pending/checkpoint274/'+base+'Terminal13LowFifthRefined.lean',['NineCover']),
 ('Terminal13LowSixZeroExcluded','frontier_pending/phase13_zero_six_zero/'+base+'Terminal13LowSixZeroExcluded.lean',['LowFifthCover']),
 ('Terminal13HighThirteenTransportAlgebra','semantic_pending/phase13_high_thirteen_transport/'+base+'Terminal13HighThirteenTransportAlgebra.lean',['row18','row19','row20','row21','seventeen_eighteen_third','LateProfile','late_certificate','final22','final23','final24','final_rows','final_no_zero_cut24']),
 ('Terminal21TripleFutureActual','root_pending/checkpoint267/'+base+'Terminal21TripleFutureActual.lean',['ActualTripleProfile','caps_phase21_triple_profile']),
 ('Terminal21TripleFutureAlgebra','root_pending/checkpoint267/'+base+'Terminal21TripleFutureAlgebra.lean',['Entry','RowsProfile']),
 ('ActualPrefixForward','semantic_pending/root_cp274_actual_peer/packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt',['caps_forward_prefix']),
 ('ColumnNormalization','semantic_pending/root_cp274_actual_peer/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt','highCarryAt_eq','edge_ports']),
 ('Terminal76BoundaryAlgebra','semantic_pending/phase17_low_fourth_codegen_repair/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step']),
 ('Spec','semantic_pending/root_cp274_actual_peer/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['scalarCarry','capsB'])]
own=[];called=[];whole=[];texts={}
for name,path,wanted in items:
 mod=pre+name;s=(R/path).read_text();rel=('source/' if wanted is None else 'reference/')+mod.replace('.','/')+'.lean.txt';txt(rel,s);texts[mod]=s;whole.append({'module':mod,'path':rel,'pin':pin(s),'source_text':s,'role':'primary' if wanted is None else 'reference'})
 records=parse(s,mod,rel,wanted)[1];(own if wanted is None else called).extend(records)
 for r in records:
  sp=r['span'];n=r['source_scoped_id'];ck(n+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
s=texts[pre+'Terminal13HighThirteenLateActual'];rs={r['name']:r for r in own}
ck('Root exact sealed af5e source',pin(s)['git_blob']=='af5e9236a914bafdb30e0d84822842991d427da5')
ck('exact accepted PURE supplier',pin(texts[pre+'Terminal13HighThirteenTransportAlgebra'])['git_blob']=='8d6fe8cd2060521e44dad25f7b5e2d19fc31b3c2')
ck('exact accepted global triple supplier',pin(texts[pre+'Terminal21TripleFutureActual'])['git_blob']=='11e3c7f134ef8b045121ea6009caec57131fdf3c')
ck('two direct imports only',re.findall(r'^import (\S+)$',s,re.M)==[pre+'Terminal13HighThirteenTransportAlgebra',pre+'Terminal21TripleFutureActual'])
q21=rs['caps_phase21_eighteen_nine_zero_excluded'];q17=rs['caps_phase17_10781218_excluded']
for name,r in [('q21',q21),('q17',q17)]:
 ck(name+' same original caps/base','(hc : capsB width rows=true)' in r['type'] and '(hb : base=0 ∨ base=80 ∨ base=160)' in r['type'])
 ck(name+' no low11/high13 premise','base+11' not in r['type'] and 'base+13' not in r['type'])
ck('generic21 exact width4 prefix4 and actual cut4zero','(hw : 4≤width)' in q21['type'] and '(h21 : (rows.getD (base+21) []).take 4=[9,5,18,9])' in q21['type'] and '(scalarCarry (base+21)) 4=0' in q21['type'])
ck('generic17 exact width5 prefix5 only','(hw : 5≤width)' in q17['type'] and '(h17 : (rows.getD (base+17) []).take 5=[10,7,8,12,18])' in q17['type'] and 'highCarryAt' not in q17['type'])
ck('typed crop value equality','have v : (q.take n).getD i 0=p.getD i 0 :=' in rs['take_value']['body'])
ck('actual21 cut4 bound to same initial edge','have azero : a.val=0 := acut.trans hzero' in q21['body'])
for phase in [21,22,23]:ck('actual'+str(phase)+' exact four-cell edge',str(phase)+' (by decide) 4 (by decide) hw 4 (by decide)' in q21['body'])
ck('q23 third9 uses phase23 actual prefix','take_value _ _ 4 2 (by decide) q23' in q21['body'] and '(final_rows b c).2.1' in q21['body'])
ck('global q23 branches4/8/9 selected on identical actual cell','rcases triple.2.2.2.1 with p | p | p' in q21['body'] and 'getD 2 0=4 at v' in q21['body'] and 'getD 2 0=8 at v' in q21['body'] and 'exact p.2.2.2' in q21['body'])
ck('same scalarCarry24 at both final depths',q21['body'].count('(scalarCarry (base+24))')==3)
ck('true independent H24cut4 bounded from actual ports','let e : Fin 2 := ⟨highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 4' in q21['body'])
ck('final actual recurrence at index3','3 (by rw [ports24.1]; omega)' in q21['body'] and 'rec24.symm.trans zero24' in q21['body'])
ck('final contradiction exact supplier call','exact final_no_zero_cut24 b c e cut24' in q21['body'])
for phase,out in [(17,5),(18,5),(19,5),(20,4)]:ck('actual'+str(phase)+' exact five-prefix crop',str(phase)+' (by decide) 5 (by decide) hw '+str(out)+' (by decide)' in q17['body'])
ck('actual third18 before any carry gate','(seventeen_eighteen_third a b c d)' in q17['body'] and 'have v21 : (rows.getD (base+21) []).getD 2 0=18' in q17['body'])
ck('global Entry applied to actual third18','have ent := triple.2.1' in q17['body'] and 'rw [v21] at ent' in q17['body'])
ck('true independent H21cut4 bounded from actual ports','let e : Fin 2 := ⟨highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4' in q17['body'])
ck('actual cut21 depth3 recurrence discharged','have gate21 : ((row21 a b c d).getD 3 0+e.val)/10=0' in q17['body'] and 'rec21.symm.trans zero21' in q17['body'])
ck('full late row plus true fourth cut supplied','q21.trans late.2.2.2.2.2.2' in q17['body'] and '(by omega) exact21 late.2.2.1' in q17['body'])
ck('no new local query or finite decision proof',not re.search(r'\b(?:native_decide|sorry|admit|unsafe)\b|^\s*axiom\s',s,re.M))
prints=re.findall(r'^#print axioms (\S+)$',s,re.M);ck('two exact audits',prints==['caps_phase21_eighteen_nine_zero_excluded','caps_phase17_10781218_excluded'])
composition=texts[pre+'Terminal13LowFifthEight'];cr={r['name']:r for r in own if r['module']==pre+'Terminal13LowFifthEight'}
ck('exact final composition e7f44',pin(composition)['git_blob']=='e7f44aedd2799e3f0bc48d9ac9d7be4116710482')
ck('Stage A reference remains exact accepted42e5',pin(texts[pre+'Terminal13HighThirteenEarlyActual'])['git_blob']=='42e5d5670a440c4bb2bec1ab09d2fdc348e78233')
for name in ['caps_low11_phase13_thirteen_excluded','caps_low11_high13_twelve','caps_low11_phase13_eight_cover']:
 ck(name+' same original low11 caller','(hc : capsB width rows=true)' in cr[name]['type'] and '(hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])' in cr[name]['type'])
 ck(name+' no added width premise','(hw :' not in cr[name]['type'])
ck('full13 exclusion combines only the matching Stage A/B endpoint','caps_phase17_10781218_excluded width rows hc base hb' in cr['caps_low11_phase13_thirteen_excluded']['body'] and '(caps_low11_thirteen_phase17_prefix width rows hc base hb k11 hentry hthirteen)' in cr['caps_low11_phase13_thirteen_excluded']['body'])
ck('width for the joined prefix is derived internally','Terminal11LowWidthBoundary.caps_low11_width_six' in cr['caps_low11_phase13_thirteen_excluded']['body'])
ck('high13 twelve branch uses exact accepted two-prefix refinement','Terminal11LowSixth.caps_phase13_one_fifth_refined' in cr['caps_low11_high13_twelve']['body'])
ck('rejected thirteen prefix fifth taken from same row','have v : ((rows.getD (base+13) []).take 5).getD 4 0=13' in cr['caps_low11_high13_twelve']['body'])
ck('eight cover preserves all former zero13 cases','(k=0 ∧ Terminal13LowSixZero.LowFifthCover v a)' in cr['EightCover']['body'])
ck('eight cover high case exact12 and carry1','(k=1 ∧ v=12 ∧ a=1)' in cr['EightCover']['body'])
ck('eight cover projects original same-caps NineCover','Terminal11LowWidthExtension.caps_low11_phase13_nine_cover' in cr['caps_low11_phase13_eight_cover']['body'])
composition_prints=re.findall(r'^#print axioms (\S+)$',composition,re.M);ck('three final composition audits',len(composition_prints)==3)
nd=R/'root_pending/checkpoint276/native/high13_thirteen_late_actual_first';rt=(nd/'RECEIPT.json').read_text();rec=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text();raw=pin(Path(rec['object']).read_bytes())
ck('first original exact source and PASS',rec['status']=='PASS' and rec['exit_code']==0 and rec['original_invocations']==1 and rec['source_git_blob']==pin(s)['git_blob'] and (nd/'SOURCE.lean.txt').read_text()==s)
ck('two exact native audits clean',len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",out,re.M))==2 and 'sorryAx' not in out)
ck('exact original stdout',pin(out)['sha256']==rec['stdout_sha256']);ck('exact original stderr',pin(err)['sha256']==rec['stderr_sha256']);ck('exact original raw',raw['bytes']==rec['object_bytes'] and raw['sha256']==rec['object_sha256'])
rp=txt('native/RECEIPT.json',rt);op=txt('native/STDOUT.txt',out)
cd=R/'root_pending/checkpoint276/native/phase13_eight_cover_first';crt=(cd/'RECEIPT.json').read_text();crec=json.loads(crt);cout=(cd/'STDOUT.txt').read_text();cerr=(cd/'STDERR.txt').read_text();craw=pin(Path(crec['object']).read_bytes())
ck('final original source and PASS',crec['status']=='PASS' and crec['exit_code']==0 and crec['original_invocations']==1 and crec['source_git_blob']==pin(composition)['git_blob'] and (cd/'SOURCE.lean.txt').read_text()==composition)
ck('three final original clean audits',len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",cout,re.M))==3 and 'sorryAx' not in cout)
ck('final original stdout',pin(cout)['sha256']==crec['stdout_sha256']);ck('final original stderr',pin(cerr)['sha256']==crec['stderr_sha256']);ck('final original raw',craw['bytes']==crec['object_bytes'] and craw['sha256']==crec['object_sha256'])
crp=txt('composition_native/RECEIPT.json',crt);cop=txt('composition_native/STDOUT.txt',cout)
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)+len(composition_prints)}
api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints+composition_prints,'counts':counts,'scope':'Independent actual caller review covers Root late Actual and final Eight composition. The PURE8d6f and Early42e5 suppliers are separately authored in this lane; their exact sources are reused, not represented as independent reproofs.'})
review=save('REVIEW.json',{'status':'INDEPENDENT_ACTUAL_SOURCE_SPEC_CALLER_PEER_CLOSED','source':pin(s),'composition':pin(composition),'counts':counts,'checks':{'passed':len(checks),'failed':0},'findings':['The generic21 theorem assumes only original caps/base, width>=4, actual Q21prefix[9,5,18,9], and its true cut4zero. It performs the same21/22/23 four-cell edges, keeping H22cut4 and H23cut4 independent.','The resulting actual Q23 third9 selects the third branch of accepted global RowsProfile on that identical coefficient, deriving H24cut3zero. The final actual H24cut4 remains a fresh bounded bit; highCarryAt_eq at index3 supplies exactly the final PURE contradiction gate.','The generic17 theorem assumes only original caps/base, width>=5, and actual Q17prefix[10,7,8,12,18]. Four genuine17..20 edges retain five cells until moving20 crops to four.','The unconditional PURE third18 identity first identifies actual Q21third18. Global Entry then derives true H21cut3zero; it is not assumed by the caller. The adjacent recurrence uses actual H21cut4 and the exact same Q21 fourth.','LateProfile supplies both the full Q21four-prefix and H21cut4zero to the generic21 endpoint. Scalar endpoints use scalarCarry(base+phase) consistently, and no low11/high13 premise, Selection, unknown-row identification, or extra suffix restriction occurs.','The final composition derives width6 from the original low11 caller, then feeds the matching Stage A Q17five-prefix into the generic17 exclusion. It adds no public width or carry assumption.','The high13 theorem selects the accepted Q13 fifth12/cut5one branch after excluding13. The resulting EightCover preserves the complete previous zero13 LowFifthCover and removes only the high13 thirteen arm.'],'native_observations':[{'receipt':rp,'stdout':op,'raw':raw,'elapsed_seconds':rec['elapsed_seconds'],'status':'ROOT_FIRST_ORIGINAL_PASS','observed_clean_audits':2},{'receipt':crp,'stdout':cop,'raw':craw,'elapsed_seconds':crec['elapsed_seconds'],'status':'ROOT_FIRST_ORIGINAL_PASS','observed_clean_audits':3}],'scope_qualification':'Root\'s two Actual adapters and final composition are independently reviewed. Our8d6f PURE and42e5 Early sources remain separate author credit.','source_edits':0,'reviewer_native_calls':0,'query_calls':0})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0})
txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'INDEPENDENT_ACTUAL_SOURCE_SPEC_CALLER_PEER_CLOSED','source':pin(s),'index':index,'api':api,'review':review,'comparison':comparison,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'reviewer_native_calls':0,'query_calls':0,'source_edits':0});print(json.dumps({'handoff':handoff,'index':index,'api':api,'review':review,'checks':len(checks),'counts':counts}))
