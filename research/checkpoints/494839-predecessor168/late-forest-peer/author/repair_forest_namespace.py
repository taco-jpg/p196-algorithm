from pathlib import Path
import hashlib,json,shutil
R=Path('/workspace/scratch/494839441414/semantic_third79_certificate_preparation')
P=R/'forest_consumer';O=R/'forest_consumer_corrected'
assert not O.exists()
O.mkdir()
def pin(x):
    if isinstance(x,str):x=x.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest(),'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest()}
def save(name,obj):
    t=json.dumps(obj,ensure_ascii=False,indent=2)+'\n';p=O/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(t);return pin(t)
shutil.copytree(P,O/'history/31b')
sp='source/P196/W20ScalarT240/Terminal53Stronger79ForestConsumer.lean.txt'
old=(P/sp).read_text()
a='have hf := partial_edge_forward s src target inward he'
b='have hf := ActualPrefixForward.partial_edge_forward s src target inward he'
assert old.count(a)==1
new=old.replace(a,b)
assert new.replace(b,a)==old
p=O/sp;p.parent.mkdir(parents=True);p.write_text(new)
api=json.loads((P/'COMPLETE_API.json').read_text())
checks=[]
for r in api['own']:
    oldfull=r['full'];newfull=oldfull.replace(a,b)
    assert new.count(newfull)==1
    pos=new.index(newfull)
    r['source']=pin(new);r['start_byte']=len(new[:pos].encode());r['end_byte']=r['start_byte']+len(newfull.encode())
    r['full']=newfull;r['body']=r['body'].replace(a,b)
    for k in ['full','type','body']:r[k+'_pin']=pin(r[k])
    checks.append({'name':r['name'],'public_type_unchanged':True,'full':r['full_pin'],'type':r['type_pin'],'body':r['body_pin'],'exact_current_interval':new.encode()[r['start_byte']:r['end_byte']].decode()==newfull})
assert all(x['exact_current_interval'] for x in checks)
api['source_repair']={'prior_source':pin(old),'prior_api':pin((P/'COMPLETE_API.json').read_bytes()),'one_qualified_reference_only':True}
ap=save('COMPLETE_API.json',api)
inv=save('NAMESPACE_REPAIR.json',{'schema':'p196-whole-source-single-reference-inverse-v1','before':pin(old),'after':pin(new),'operations':[{'before':a,'after':b,'occurrences':1}],'inverse_equals_complete_original':True,'all_public_types_unchanged':True,'imports_unchanged':True,'prints_unchanged':True,'reason':'Independent source reviewer located partial_edge_forward only in namespace W20ScalarT240.ActualPrefixForward; the previous source did not open that namespace.','query_calls':0,'Lean_invocations':0})
comp=save('COMPARISON.json',{'schema':'p196-late-forest-namespace-repair-comparison-v1','source_before':pin(old),'source_after':pin(new),'source_inverse':inv,'own':checks,'called_records_unchanged':len(api['called']),'public_statements_unchanged':3,'imports_unchanged':True,'prints_unchanged':True,'query_calls':0,'native_calls':0})
manifest=save('MANIFEST.json',{'schema':'p196-late-forest-consumer-manifest-v1','status':'AUTHOR_CORRECTED_PENDING_INDEPENDENT_PEER','source':pin(new),'physical_module':'P196.W20ScalarT240.Terminal53Stronger79ForestConsumer','namespace':'W20ScalarT240.Terminal53Stronger79','declarations':3,'prints':3,'api':ap,'comparison':comp,'repair':inv,'subject_status':'NOT_INVOKED','history':'Complete original31b packet, including INDEX/HANDOFF/PUBLICATION, retained together under history/31b.'})
shutil.copyfile(__file__,O/'repair_forest_namespace.py')
files=[{'path':str(p.relative_to(O)),**pin(p.read_bytes())} for p in sorted(O.rglob('*')) if p.is_file()]
index=save('INDEX.json',{'files':files})
handoff=save('HANDOFF.json',{'source':pin(new),'api':ap,'comparison':comp,'repair':inv,'manifest':manifest,'index':index,'subject_status':'NOT_INVOKED','query_calls':0,'native_calls':0})
print(json.dumps({'source':pin(new),'api':ap,'comparison':comp,'repair':inv,'manifest':manifest,'index':index,'handoff':handoff},indent=2))
