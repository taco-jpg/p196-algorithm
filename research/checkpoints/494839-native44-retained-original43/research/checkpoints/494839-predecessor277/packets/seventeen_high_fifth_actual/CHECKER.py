from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase17_eleven_high_fifth';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';base='source/P196/W20ScalarT240/';module=pre+'Terminal17ElevenHighFifthActual';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,v):return txt(n,json.dumps(v,ensure_ascii=False,indent=2)+'\n')
items=[
 ('Terminal17ElevenHighFifthActual',str(D/base/'Terminal17ElevenHighFifthActual.lean'),None),
 ('Terminal17ElevenHighFifthAlgebra','root_pending/checkpoint277/'+base+'Terminal17ElevenHighFifthAlgebra.lean',['Profile','Gate','certificate','profile_fifth_cover']),
 ('Terminal17ElevenLowInlet','root_pending/checkpoint276/'+base+'Terminal17ElevenLowInlet.lean',['row18','row19','row20','row21']),
 ('Terminal21ThirteenLowFourthActual','root_pending/checkpoint277/'+base+'Terminal21ThirteenLowFourthActual.lean',['caps_phase21_thirteen_low_fourth_cover']),
 ('Terminal21ThirteenLowFourthAlgebra','root_pending/checkpoint277/'+base+'Terminal21ThirteenLowFourthAlgebra.lean',['FourthCover']),
 ('Terminal13HighForcedFuture','root_pending/checkpoint276/'+base+'Terminal13HighForcedFuture.lean',['ForcedFuture','caps_low11_high13_forced_future']),
 ('Terminal13TwelveSixthActual','runtime_pending/high13_fifth12/actual_local_step_repair/'+base+'Terminal13TwelveSixthActual.lean',['ActualProfile','caps_high13_sixth_seventh_profile']),
 ('Terminal13TwelveSixthAlgebra','runtime_pending/high13_fifth12/source02/P196/W20ScalarT240/Terminal13TwelveSixthAlgebra.lean',['fifth17']),
 ('Terminal13TwelveConditionalInverse','runtime_pending/high13_conditional/'+base+'Terminal13TwelveConditionalInverse.lean',['FiveValues']),
 ('Terminal11LowWidthBoundary','runtime_pending/low11_width_boundary/type_successor/'+base+'Terminal11LowWidthBoundary.lean',['caps_low11_width_six']),
 ('ActualPrefixForward','semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt',['forwardPrefix','caps_forward_prefix']),
 ('ColumnNormalization','semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt','highCarryAt_eq','edge_ports']),
 ('Spec','semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/Spec.lean.txt',['capsB','edgeB','scalarCarry']),
 ('Terminal76BoundaryAlgebra','semantic_pending/phase13_high_thirteen_transport/actual_packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step'])]
own=[];called=[];whole=[];texts={}
for name,path,wanted in items:
 s=(R/path).read_text();mod=pre+name;rel=('source/' if wanted is None else 'reference/')+mod.replace('.','/')+'.lean.txt';txt(rel,s);texts[mod]=s;whole.append({'module':mod,'path':rel,'pin':pin(s),'source_text':s});records=parse(s,mod,rel,wanted)[1];(own if wanted is None else called).extend(records)
 for r in records:
  sp=r['span'];n=r['source_scoped_id'];ck(n+' character span',s[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
s=texts[module];rr={r['name']:r for r in own};body=rr['caps_low11_high13_fifth_profile']['body']
ck('frozen own source',pin(s)['git_blob']=='0c0918694471305732e77ac57da3a90b68de022e')
for name,sha in [('Terminal17ElevenHighFifthAlgebra','ee03ed8db83f0d5d21a5bc6c7fda00e3e65419af'),('Terminal13HighForcedFuture','973c8d461271222e9783479834dd58a49417b957'),('Terminal13TwelveSixthActual','216115024545736dd98513ed1b823f9962f521fe'),('Terminal13TwelveConditionalInverse','80f085d1315dcf2e72047b9f0ebfe73e32526cee')]:ck(name+' accepted source',pin(texts[pre+name])['git_blob']==sha)
for name in ['caps_low11_high13_fifth_profile','caps_low11_high13_fifth_cover']:
 t=rr[name]['type'];ck(name+' exact original caller',all(x in t for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','[1,7,5*k11.val]','(scalarCarry (base+13)) 4=1)']));ck(name+' no public width or late premise','(hw :' not in t and '(late :' not in t)
for phase,depth in [(17,5),(18,5),(19,5),(20,5),(21,4)]:ck('actual suffix '+str(phase),f'(scalarCarry (base+{phase})) {depth})' in rr['ActualProfile']['body'])
for phase,target in [(17,5),(18,5),(19,5),(20,4)]:ck('exact actual crop '+str(phase),f'{phase} (by decide) 5 (by decide) hw5 {target} (by decide)' in body)
ck('source full prefix reused from same accepted profile','have q17 : (rows.getD (base+17) []).take 5=[10,7,8,11,v] := p.q17five' in body)
ck('source value bounded by same actual edge','ports17.2.2.1 v (List.mem_of_mem_take (by rw [q17]; simp))' in body)
ck('actual cut17 supplies gate17','rec17.symm.trans future.cut17' in body)
ck('actual cut19 supplies gate19','rec19.symm.trans future.cut19' in body)
ck('cut19 recurrence uses fifth cell and fifth suffix','rw [value19,←ccut] at rec19' in body)
ck('phase21 fourth gate is internally supplied','width rows hc base hb hw4 future.q21 future.cut21' in body and 'rw [value21,←ecut] at cover21' in body)
ck('finite certificate called exactly once','certificate V a b c d e gate17 gate19 cover21' in body)
ck('all five actual aliases retained','simpa only [value17,q18,q19,q20,q21,acut,bcut,ccut,dcut,ecut] using checked' in body)
ck('no new enumeration or proof escape','decide +kernel' not in s and not re.search(r'\b(?:native_decide|sorry|admit|unsafe)\b|^\s*axiom\s',s,re.M))
direct=[]
for name,folder,n in [('Terminal17ElevenHighFifthAlgebra','checkpoint277/native/phase17_eleven_high_fifth_algebra_first',2),('Terminal21ThirteenLowFourthActual','checkpoint277/native/phase21_thirteen_low_actual_first',3),('Terminal13HighForcedFuture','checkpoint276/native/high13_forced_future_first',3),('Terminal13TwelveSixthActual','checkpoint276/native/high13_twelve_sixth_actual_local_step_first',6)]:
 nd=R/'root_pending'/folder;rt=(nd/'RECEIPT.json').read_text();q=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text();st=texts[pre+name]
 ck(name+' accepted original',q['status']=='PASS' and q['exit_code']==0 and q['original_invocations']==1 and q['source_git_blob']==pin(st)['git_blob'] and (nd/'SOURCE.lean.txt').read_text()==st)
 ck(name+' exact logs',q['stdout_sha256']==pin(out)['sha256'] and q['stderr_sha256']==pin(err)['sha256']);ck(name+' all clean audits',len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",out,re.M))==n and 'sorryAx' not in out)
 raw=pin(Path(q['object']).read_bytes());ck(name+' exact raw',raw['bytes']==q['object_bytes'] and raw['sha256']==q['object_sha256']);direct.append({'module':pre+name,'source':pin(st),'object':raw,'path':q['object'],'receipt':txt('accepted/'+name+'/RECEIPT.json',rt),'stdout':txt('accepted/'+name+'/STDOUT.txt',out),'observed_clean_audits':n,'historical_driver_audits':q['axiom_prints']})
imports=re.findall(r'^import (\S+)$',s,re.M);ck('every direct import accepted',imports==[q['module'] for q in direct]);prints=re.findall(r'^#print axioms (\S+)$',s,re.M);ck('two exact actual audits',len(prints)==2)
boundary=save('NATIVE_BOUNDARY.json',{'status':'SOURCE_NOT_INVOKED_DIRECT_IMPORTS_ACCEPTED','subject':{'module':module,'source':pin(s),'path':str(D/base/'Terminal17ElevenHighFifthActual.lean')},'direct_imports':direct,'prints':[{'command':'#print axioms '+p,'qualified_name':'W20ScalarT240.Terminal17ElevenHighFifth.'+p} for p in prints],'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'scope':'One new source and four accepted direct imports. Existing Root235 transitive cones reused; no new complete transitive inventory claimed.','native_owner':'Root','author_native_calls':0,'query_calls':0})
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)};api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts})
review=save('REVIEW.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','source':pin(s),'checks':{'passed':len(checks),'failed':0},'findings':['The caller is exactly original caps/base/low11/high13. Width>=6 is derived internally and no late-cover premise is exposed.','The full actual Q17 prefix is obtained from accepted216 ActualProfile. All four primitive edges use the same row list and base, with crop depths5/5/5/4. Actual source bounds supply Fin19, not a free numerical hypothesis.','The five separate suffixes are H17/18/19/20 cut5 and H21 cut4. Adjacent recurrences bind the genuine H17cut4one and H19cut4zero from accepted973 to both certificate gates.','Accepted0d868 supplies the phase21 FourthCover internally using the same forced Q21 triple and cut3zero. No phase21 predicate is added to the public caller.','The accepted ee03 certificate retains every correlated full row arm. The second endpoint only projects its five-value cover. No new classifier, compiler call or query is performed.'],'native_boundary':boundary,'counts':counts,'author_native_calls':0,'query_calls':0})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','source':pin(s),'api':api,'index':index,'review':review,'comparison':comparison,'native_boundary':boundary,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0});print(json.dumps({'source':pin(s),'handoff':handoff,'index':index,'api':api,'boundary':boundary,'checks':len(checks),'counts':counts}))
