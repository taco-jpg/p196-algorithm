from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase21_seven_eight/append_repair';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
O=R/'semantic_pending/phase21_seven_eight';oldpath=O/'source/P196/W20ScalarT240/Terminal21SevenEightActual.lean';newpath=D/'source/P196/W20ScalarT240/Terminal21SevenEightActual.lean'
old=oldpath.read_text();new=newpath.read_text();module='P196.W20ScalarT240.Terminal21SevenEightActual'
before='      _ = [9,5,13,7,8] := by rw [q21four,value21]\n';after='      _ = [9,5,13,7,8] := by rw [q21four,value21]; rfl\n'
ck('exact one-line forward change',old.count(before)==1 and new==old.replace(before,after));ck('exact whole inverse',new.replace(after,before)==old)
save('history/Terminal21SevenEightActual.lean.txt',old);save('source/Terminal21SevenEightActual.lean.txt',new)
od=parse(old,module,'history/Terminal21SevenEightActual.lean.txt',None)[1];nd=parse(new,module,'source/Terminal21SevenEightActual.lean.txt',None)[1];changed=[]
ck('same declaration names',[r['name'] for r in od]==[r['name'] for r in nd])
for a,b in zip(od,nd):
 ck(a['name']+' exact type',a['type']==b['type'])
 if a['full']!=b['full']:changed.append(a['name'])
 else:ck(a['name']+' unchanged whole block',a['full']==b['full'])
 for f in ['full','type','body']:ck(b['name']+' '+f,pin(b[f])==b[f+'_pin'])
 sp=b['span'];ck(b['name']+' exact span',new[sp['char_start']:sp['char_end']]==b['full'] and new.encode()[sp['byte_start']:sp['byte_end']].decode()==b['full']);ck(b['name']+' partition',b['type']+b['separator']+b['body']==b['full'])
ck('only measured corollary body changes',changed==['caps_low11_high13_eleven_phase21_eight_cut_zero'])
for pat in [r'^import .*$',r'^set_option .*$',r'^#print axioms .*$']:ck('unchanged '+pat,re.findall(pat,old,re.M)==re.findall(pat,new,re.M))
api=json.loads((O/'packet/COMPLETE_API.json').read_text());api['own']=[r for r in api['own'] if r['module']!=module]+nd
api['whole_sources']=[dict(w,source=pin(new),source_text=new,original_path=str(newpath),path='source/Terminal21SevenEightActual.lean.txt') if w['module']==module else w for w in api['whole_sources']]
api['history']={'original_source':pin(old),'original_api':pin((O/'packet/COMPLETE_API.json').read_text()),'original_index':'e8e3f31eb4a702a6ae53686681e6838b67d81db7'};ap=save('COMPLETE_API.json',api)
inverse=save('EXACT_INVERSE.json',{'predecessor':{'path':str(oldpath),'pin':pin(old),'text':old},'successor':{'path':str(newpath),'pin':pin(new),'text':new},'replacement':{'before':before,'after':after,'count':1},'types_unchanged':len(nd),'other_blocks_unchanged':len(nd)-1})
evidence=[]
for name in ['phase21_seven_eight_algebra_first','phase21_seven_eight_actual_first']:
 d=R/'root_pending/checkpoint281/native'/name;rt=(d/'RECEIPT.json').read_text();r=json.loads(rt);out=(d/'STDOUT.txt').read_text();err=(d/'STDERR.txt').read_text();src=(d/'SOURCE.lean.txt').read_text()
 ck(name+' exact source',pin(src)['git_blob']==r['source_git_blob']);ck(name+' exact stdout',pin(out)['sha256']==r['stdout_sha256'])
 for f,t in [('RECEIPT.json',rt),('STDOUT.txt',out),('STDERR.txt',err)]:save('native/'+name+'/'+f,t)
 if 'algebra' in name:
  ck('pure accepted original',r['status']=='PASS' and r['exit_code']==0 and r['source_git_blob']=='3c1879148447ceb2096fce02e42751b95105ebde');ck('three EMPTY pure audits',out.count('does not depend on any axioms')==3 and 'sorryAx' not in out)
  raw=pin(Path(r['object']).read_bytes());ck('exact accepted raw',raw['bytes']==r['object_bytes'] and raw['sha256']==r['object_sha256']);accepted={'module':r['module'],'source':pin(src),'raw':raw,'raw_path':r['object'],'receipt':pin(rt),'stdout':pin(out),'actual_print_count':3,'original_driver_print_count':r['axiom_prints']}
 else:ck('original Actual failure retained',r['exit_code']==1 and r['source_git_blob']==pin(old)['git_blob'] and '201:26: error: unsolved goals' in out and 'sorryAx' in out)
 evidence.append({'directory':str(d),'receipt':pin(rt),'stdout':pin(out),'stderr':pin(err),'source':pin(src),'status':r['status']})
base=json.loads((O/'packet/NATIVE_BOUNDARY.json').read_text());subject=dict(base['subjects'][1],source=pin(new),path=str(newpath),status='NOT_INVOKED')
boundary=save('NATIVE_BOUNDARY.json',{'status':'ONE_CHANGED_ACTUAL_ALL_PARENTS_ACCEPTED','subjects':[subject],'accepted_direct_imports':base['accepted_direct_imports']+[accepted],'objects_root':base['objects_root'],'full_transitive_count_claimed':False,'native_owner':'Root','author_native_calls':0,'accepted_recompilations':0,'history':evidence})
review=save('REVIEW.json',{'status':'OBSERVED_SINGLE_APPEND_NORMALIZATION_REPAIR_SOURCE_CLOSED','source':pin(new),'predecessor':pin(old),'findings':['The original failed only on [9,5,13,7]++[8]=[9,5,13,7,8]. The successor adds rfl after the existing two rewrites at this exact site.','All14 Actual types,13 other full blocks, imports/options/limits and three audits remain exact. Both generic obstruction proofs are unchanged.','The first two original Actual audits are clean; the final audit contains sorryAx, so the whole original Actual remains rejected. Pure has three EMPTY audits although its original driver counts zero; the receipt is unchanged.','Root alone owns the first changed-source invocation. No accepted import replay or finite diagnostic occurred.'],'checks':{'passed':len(checks),'failed':0},'native_calls':0,'diagnostic_calls':0})
save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});save('GENERATOR.py',(D/'generate.py').read_text());save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'SOURCE_INTERFACE_CLOSED_CHANGED_ACTUAL_NOT_INVOKED','source':pin(new),'path':str(newpath),'api':ap,'inverse':inverse,'native_boundary':boundary,'review':review,'index':index,'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'native_owner':'Root','author_native_calls':0})
print(json.dumps({'source':pin(new),'handoff':handoff,'index':index,'api':ap,'inverse':inverse,'boundary':boundary,'checks':len(checks),'files':len(files)+2}))
