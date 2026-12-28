from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');O=R/'semantic_pending/phase17_eleven_three';D=O/'append_repair';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
oldpath=O/'source/P196/W20ScalarT240/Terminal17ElevenThreeActual.lean';newpath=D/'source/P196/W20ScalarT240/Terminal17ElevenThreeActual.lean';old=oldpath.read_text();new=newpath.read_text();module='P196.W20ScalarT240.Terminal17ElevenThreeActual'
before='      _ = [12,15,9,3,13,z] := by rw [q20]\n';after='      _ = [12,15,9,3,13,z] := by rw [q20]; rfl\n'
ck('one preventive append change',old.count(before)==1 and new==old.replace(before,after));ck('whole inverse',new.replace(after,before)==old)
save('history/Terminal17ElevenThreeActual.lean.txt',old);save('source/Terminal17ElevenThreeActual.lean.txt',new)
od=parse(old,module,'history/Terminal17ElevenThreeActual.lean.txt',None)[1];nd=parse(new,module,'source/Terminal17ElevenThreeActual.lean.txt',None)[1];changed=[]
ck('same declarations',[x['name'] for x in od]==[x['name'] for x in nd])
for a,b in zip(od,nd):
 ck(a['name']+' type',a['type']==b['type'])
 if a['full']!=b['full']:changed.append(a['name'])
 else:ck(a['name']+' whole',a['full']==b['full'])
 for f in ['full','type','body']:ck(b['name']+' '+f,pin(b[f])==b[f+'_pin'])
 sp=b['span'];ck(b['name']+' exact span',new[sp['char_start']:sp['char_end']]==b['full'] and new.encode()[sp['byte_start']:sp['byte_end']].decode()==b['full']);ck(b['name']+' partition',b['type']+b['separator']+b['body']==b['full'])
ck('only append body changed',changed==['caps_phase20_thirteen_phase21_three_zero_excluded'])
for pat in [r'^import .*$',r'^set_option .*$',r'^#print axioms .*$']:ck('same '+pat,re.findall(pat,old,re.M)==re.findall(pat,new,re.M))
api=json.loads((O/'packet/COMPLETE_API.json').read_text());api['own']=[r for r in api['own'] if r['module']!=module]+nd;api['whole_sources']=[dict(w,source=pin(new),source_text=new,original_path=str(newpath),path='source/Terminal17ElevenThreeActual.lean.txt') if w['module']==module else w for w in api['whole_sources']]
api['history']={'original_index':'bc50a673e40d6b564135b3b988364ae2c6b35b8c','original_api':pin((O/'packet/COMPLETE_API.json').read_text()),'original_actual':pin(old),'original_actual_status':'NOT_INVOKED'}
ap=save('COMPLETE_API.json',api);pure=api['whole_sources'][0];save('source/Terminal17ElevenThreeAlgebra.lean.txt',pure['source_text'])
inverse=save('EXACT_INVERSE.json',{'predecessor':{'pin':pin(old),'path':str(oldpath),'text':old},'successor':{'pin':pin(new),'path':str(newpath),'text':new},'replacement':{'before':before,'after':after,'count':1},'types_unchanged':len(nd),'other_whole_blocks_unchanged':len(nd)-1})
basis=R/'root_pending/checkpoint281/native/phase21_seven_eight_actual_first';out=(basis/'STDOUT.txt').read_text();rt=(basis/'RECEIPT.json').read_text();receipt=json.loads(rt)
ck('measured sibling append diagnostic',receipt['source_git_blob']=='02dcdddb12ff6eab59dc7bc2d873936ed2bbb9f4' and receipt['exit_code']==1 and '[9, 5, 13, 7] ++ [8]' in out)
diagnostic={'scope':'Measured sibling portability issue only; neither ElevenThree source has been invoked.','receipt':save('basis/RECEIPT.json',rt),'stdout':save('basis/STDOUT.txt',out)}
boundary=json.loads((O/'packet/NATIVE_BOUNDARY.json').read_text());boundary['subjects'][1]=dict(boundary['subjects'][1],source=pin(new),path=str(newpath),status='NOT_INVOKED');boundary['history']={'predecessor_actual':pin(old),'predecessor_actual_status':'NOT_INVOKED','preventive_basis':diagnostic};nb=save('NATIVE_BOUNDARY.json',boundary)
review=save('REVIEW.json',{'status':'PREVENTIVE_EXACT_APPEND_NORMALIZATION_SOURCE_CLOSED','source':pin(new),'pure':pure['source'],'historical_review':pin((O/'packet/REVIEW.json').read_text()),'findings':['The source mathematics, one-edge actual inverse, moving20 dual tuple, and original-caller cut-one endpoint retain the earlier complete source/API review.','The only preventive change adds rfl after rewriting Q20.take5 in a definitional list append. It responds to the measured identical append failure in sibling Actual02dc; neither ElevenThree predecessor nor successor has been invoked.','All12 Actual declaration types,11 other whole blocks, imports/options/limits and three Actual audits remain exact. Puref6c74 is unchanged and uninvoked.','Root owns both first native invocations; no accepted source, numerical diagnostic, or classifier is replayed.'],'checks':{'passed':len(checks),'failed':0},'native_calls':0,'diagnostic_calls':0})
save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});save('GENERATOR.py',(D/'generate.py').read_text());save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'TWO_NEW_SOURCES_INTERFACE_CLOSED_NOT_INVOKED','pure':pure['source'],'actual':pin(new),'actual_path':str(newpath),'api':ap,'inverse':inverse,'native_boundary':nb,'review':review,'index':index,'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'native_owner':'Root','author_native_calls':0})
print(json.dumps({'pure':pure['source'],'actual':pin(new),'handoff':handoff,'index':index,'api':ap,'inverse':inverse,'boundary':nb,'checks':len(checks),'files':len(files)+2}))
