from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase17_eleven_early_sixth/instance_repair'
P=D/'packet'
P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
checks=[]
def ck(name,b):
 checks.append({'name':name,'pass':bool(b)})
 assert b,name
def save(name,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n'
 p=P/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
module='P196.W20ScalarT240.Terminal17ElevenEarlySixthAlgebra'
oldpath=R/'semantic_pending/phase17_eleven_early_sixth/source/P196/W20ScalarT240/Terminal17ElevenEarlySixthAlgebra.lean'
newpath=D/'source/P196/W20ScalarT240/Terminal17ElevenEarlySixthAlgebra.lean'
old,new=oldpath.read_text(),newpath.read_text()
oldregion='    sixth16 x.val a.val b.val c.val=3 := by\n  decide +kernel\n'
newregion='    sixth16 x.val a.val b.val c.val=3 := by\n  set_option synthInstance.maxSize 4096 in\n    decide +kernel\n'
ck('original identity',pin(old)['git_blob']=='5d318113a20b1f96d7bfb923ded8589403c50b66')
ck('one exact replacement',old.count(oldregion)==1 and new.count(newregion)==1 and old.replace(oldregion,newregion)==new)
ck('whole inverse',new.replace(newregion,oldregion)==old)
_,a=parse(old,module,str(oldpath));_,b=parse(new,module,str(newpath))
ck('same named declarations',[x['name'] for x in a]==[x['name'] for x in b])
for x,y in zip(a,b):
 ck(x['name']+':type exact',x['type']==y['type'])
 if x['name']!='early_selection':ck(x['name']+':whole block exact',x['full']==y['full'])
 ck(y['name']+':current span',new[y['span']['char_start']:y['span']['char_end']]==y['full'])
 ck(y['name']+':current reconstruction',y['type']+y['separator']+y['body']==y['full'])
for pattern,label in [(r'^import .+$','imports'),(r'^set_option .+$','global options'),(r'^#print axioms .+$','audit selectors')]:
 ck(label+' exact',re.findall(pattern,old,re.M)==re.findall(pattern,new,re.M))
ck('scoped instance synthesis only',new.count('  set_option synthInstance.maxSize 4096 in')==1)
ck('unchanged kernel proof mechanism',old.count('decide +kernel')==new.count('decide +kernel')==7)
ck('no proof bypass',not re.search(r'\bsorry\b|\badmit\b|^axiom\b|native_decide',new,re.M))
parent=R/'semantic_pending/phase17_eleven_early_sixth/packet'
api=json.loads((parent/'COMPLETE_API.json').read_text())
subject=api['subjects'][0]
subject.update({'path':str(newpath),'source':pin(new),'source_text':new,'declarations':b,'native_status':'NOT_INVOKED','native_owner':'Root'})
api['own_declarations']=b+[x for x in api['own_declarations'] if x['source']['git_blob']!=pin(old)['git_blob']]
api['qualification']='Exact one-body instance-synthesis successor. Whole predicates/types/imports/global limits and all other proof blocks are unchanged. The predecessor failed and is not accepted.'
api_pin=save('COMPLETE_API.json',api)
inverse=save('WHOLE_INVERSE.json',{'old_source':pin(old),'new_source':pin(new),'old_region':oldregion,'new_region':newregion,'replacement_count':1,'old_path':str(oldpath),'new_path':str(newpath),'all_types_exact':True,'other_blocks_exact':True})
save('source/Terminal17ElevenEarlySixthAlgebra.lean.txt',new)
save('history/Terminal17ElevenEarlySixthAlgebra.5d318.lean.txt',old)
native=R/'root_pending/checkpoint284/native/eleven_early_algebra_first'
rt=(native/'RECEIPT.json').read_text();out=(native/'STDOUT.txt').read_text();err=(native/'STDERR.txt').read_text();receipt=json.loads(rt)
ck('original diagnostic identity',receipt['source_git_blob']==pin(old)['git_blob'] and receipt['stdout_sha256']==pin(out)['sha256'] and receipt['stderr_sha256']==pin(err)['sha256'])
ck('original rejected no object',receipt['exit_code']==1 and receipt['object_bytes'] is None and 'sorryAx' in out and 'failed to synthesize' in out)
for n,t in [('RECEIPT.json',rt),('STDOUT.txt',out),('STDERR.txt',err)]:save('history/'+n,t)
boundary=json.loads((parent/'NATIVE_BOUNDARY.json').read_text())
boundary['new_sources'][0].update({'source':pin(new),'path':str(newpath),'native_status':'NOT_INVOKED'})
boundary['parent_index']='319934a27dcb7dee581396c409c9e841eac9fdb6'
boundary['retained_failed_predecessor']={'source':pin(old),'receipt':pin(rt),'stdout':pin(out),'object_admitted':False,'accepted_partial_module':False}
boundary['repair']='Only early_selection adds theorem-scoped synthInstance.maxSize4096 before the unchanged decide+kernel. Global heartbeat/recursion limits unchanged.'
boundary_pin=save('NATIVE_BOUNDARY.json',boundary)
for s in boundary['new_sources'][1:]:ck(s['module']+':unchanged unentered actual',pin(Path(s['path']).read_bytes())==s['source'])
report=save('REPORT.json',{'status':'ONE_BODY_MEASURED_INSTANCE_REPAIR_SOURCE_ONLY','source':pin(new),'old_source':pin(old),'api':api_pin,'inverse':inverse,'native_boundary':boundary_pin,'failed_original':pin(rt),'checks':{'passed':len(checks),'failed':0},'conclusion':'Source-only repair; no new mathematical assumptions, predicates, statements or proof mechanism. First native belongs only to Root. Both Actual subjects remain unentered.','author_native_calls':0,'author_queries':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text())
save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_ONE_BODY_REPAIR_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'MEASURED_INSTANCE_REPAIR_READY_FOR_ROOT_FIRST_NATIVE','source':pin(new),'source_path':str(newpath),'report':report,'api':api_pin,'inverse':inverse,'native_boundary':boundary_pin,'index':index,'parent_index':'319934a27dcb7dee581396c409c9e841eac9fdb6','checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'author_native_calls':0,'author_queries':0})
print(json.dumps({'source':pin(new),'handoff':handoff,'index':index,'api':api_pin,'inverse':inverse,'checks':len(checks),'files':len(files)+2}))
