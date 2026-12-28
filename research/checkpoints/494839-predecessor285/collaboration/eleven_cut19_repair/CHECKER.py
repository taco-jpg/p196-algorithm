from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase17_eleven_cut19_one/syntax_repair'
P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
checks=[]
def ck(n,b):
 checks.append({'name':n,'pass':bool(b)});assert b,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n'
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
prior=D.parent/'packet'
old_path=D.parent/'source/P196/W20ScalarT240/Terminal21NineSmallActual.lean'
new_path=D/'source/P196/W20ScalarT240/Terminal21NineSmallActual.lean'
old=old_path.read_text();new=new_path.read_text()
ck('old exact',pin(old)['git_blob']=='5439774fa96920e408a686a69749cefc5f732d38')
ck('new exact',pin(new)['git_blob']=='c7df17e0b280e6d82e3bdc9acc2996f70cafa048')
a='    | succ n => exact congrArg (fun p : List Nat => z::p)\n        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))'
b='    | succ n =>\n      exact congrArg (fun p : List Nat => z::p)\n        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))'
ck('one exact region',old.count(a)==1 and new.count(b)==1)
ck('forward inverse',old.replace(a,b)==new)
ck('reverse inverse',new.replace(b,a)==old)
mod='P196.W20ScalarT240.Terminal21NineSmallActual'
_,ors=parse(old,mod,str(old_path));_,nrs=parse(new,mod,str(new_path))
ck('declaration names',[r['name'] for r in ors]==[r['name'] for r in nrs])
for o,n in zip(ors,nrs):
 ck(n['name']+':type exact',o['type']==n['type'])
 ck(n['name']+':reconstruction',n['type']+n['separator']+n['body']==n['full'])
 ck(n['name']+':span',new[n['span']['char_start']:n['span']['char_end']]==n['full'])
 if n['name']!='take_succ_getD':ck(n['name']+':other block exact',o['full']==n['full'])
for kind,pat in [('imports',r'^import (.+)$'),('options',r'^set_option (.+)$'),('audits',r'^#print axioms (.+)$')]:
 ck(kind+' exact',re.findall(pat,old,re.M)==re.findall(pat,new,re.M))
ck('no bypass',not re.search(r'\bsorry\b|\badmit\b|native_decide|^axiom\b',new,re.M))
inv=save('INVERSE.json',{'schema':'P196_EXACT_ONE_REGION_INVERSE_V1','old':pin(old),'new':pin(new),
 'old_path':str(old_path),'new_path':str(new_path),'old_region':a,'new_region':b,
 'old_char_offset':old.index(a),'new_char_offset':new.index(b),
 'qualification':'Only the successor-branch line break and indentation change; both congrArg arguments remain literal.'})
save('source/Terminal21NineSmallActual.lean.txt',new)
save('historical/Terminal21NineSmallActual.lean.txt',old)
original=R/'root_pending/checkpoint285/native/eleven_cut19_actual_first'
frt=(original/'RECEIPT.json').read_text();fr=json.loads(frt)
ck('failed source exact',fr['source_git_blob']==pin(old)['git_blob'])
ck('failure retained',fr['exit_code']==1 and fr['status']!='PASS')
fout=(original/'STDOUT.txt').read_text();ferr=(original/'STDERR.txt').read_text()
ck('measured parser error',"unexpected token '('" in fout and 'congrArg fun p => z :: p' in fout)
ck('four rejected audits',fout.count('sorryAx')==4)
for name,text in [('RECEIPT.json',frt),('STDOUT.txt',fout),('STDERR.txt',ferr)]:save('failed_original/'+name,text)
accepted=[]
for name,relative,expected,audits in [
 ('Terminal21NineSmallAlgebra','eleven_cut19_algebra_first','98b19a40702e082708586fabcb74db7ee9644f16',4),
 ('Terminal17ElevenCommonFutureActual','eleven_common_future_actual_first','3484098338f0d9f7ec9a4f9f4ea8ba0396b92aee',2)]:
 nd=R/'root_pending/checkpoint285/native'/relative
 rt=(nd/'RECEIPT.json').read_text();r=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text()
 ck(name+':accepted source',r['source_git_blob']==expected)
 ck(name+':sole PASS',r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1)
 ck(name+':clean output',err=='' and not re.search(r'sorryAx|Lean\.ofReduceBool|error:',out))
 count=len(re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M))
 ck(name+':actual audits',count==audits)
 raw=Path(r['object']).read_bytes();ck(name+':raw identity',len(raw)==r['object_bytes'] and pin(raw)['sha256']==r['object_sha256'])
 for f,s in [('RECEIPT.json',rt),('STDOUT.txt',out),('STDERR.txt',err)]:save('accepted/'+name+'/'+f,s)
 accepted.append({'module':'P196.W20ScalarT240.'+name,'source_git_blob':expected,'receipt':pin(rt),
  'receipt_path':str(nd/'RECEIPT.json'),'raw':pin(raw),'object_path':r['object'],'mode':'RESTORE_ONLY'})
api=json.loads((prior/'COMPLETE_API.json').read_text())
for subject in api['subjects']:
 if subject['module']==mod:
  subject.update({'path':str(new_path),'source':pin(new),'source_text':new,'declarations':nrs,'native_status':'NOT_INVOKED'})
 else:subject['native_status']='ROOT_FIRST_NATIVE_PASS_RESTORE_ONLY'
api['own_declarations']=[r for s in api['subjects'] for r in s['declarations']]
api['repair']={'predecessor_api':pin((prior/'COMPLETE_API.json').read_text()),'inverse':inv,
 'qualification':'Every called declaration and whole supplier is preserved from the initial complete packet.'}
ap=save('COMPLETE_API.json',api)
contract=save('CONTRACT.json',{'status':'PROOF_LAYOUT_REPAIR_SOURCE_ONLY','inverse':inv,
 'predecessor_handoff':'ad4e89aafec18ee5af4fa6e03f8063dc04320674','predecessor_index':'8ecec5530fe84265fe72beb057531d88270e718c',
 'failed_original':{'source':pin(old),'receipt':pin(frt),'path':str(original)},
 'preserved_declaration_types':len(nrs),'preserved_other_full_blocks':len(nrs)-1,'preserved_audits':4,
 'proof_change':'Place the successor branch body after its arrow, with both congrArg arguments in one tactic expression.',
 'same_math':'All four contracts and all actual carry, width, row and scalar bindings remain exact.',
 'author_native_calls':0,'author_queries':0})
boundary=save('NATIVE_BOUNDARY.json',{'status':'READY_FOR_ROOT_CHANGED_SOURCE_INTAKE','native_owner':'Root',
 'new_sources':[{'module':mod,'path':str(new_path),'source':pin(new),
  'imports':re.findall(r'^import (.+)$',new,re.M),'audits':re.findall(r'^#print axioms (.+)$',new,re.M),'native_status':'NOT_INVOKED'}],
 'new_source_count':1,'expected_total_audits':4,'accepted_direct_imports':accepted,
 'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'transitive_count':None,
 'qualification':'Reuse accepted98b19 and348409; preserve rejected543977; no unchanged replay.',
 'author_native_calls':0})
save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks})
save('CHECKER.py',Path(__file__).read_text())
save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_SOURCE_PACKET_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'CUT19_ACTUAL_LAYOUT_REPAIR_COMPLETE','source':pin(new),'path':str(new_path),
 'api':ap,'inverse':inv,'contract':contract,'native_boundary':boundary,'index':index,
 'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'audits':4,'author_native_calls':0,'author_queries':0})
print(json.dumps({'source':pin(new),'handoff':handoff,'index':index,'api':ap,'inverse':inv,'native_boundary':boundary,'checks':len(checks),'files':len(files)+2}))
