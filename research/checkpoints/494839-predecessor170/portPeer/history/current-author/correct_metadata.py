"""Ten API separator fields only; complete predecessor packet retained."""
from pathlib import Path
import json,hashlib,copy,shutil
R=Path('/workspace/scratch/494839441414');B=R/'semantic_incoming_port_alternatives';W=Path(__file__).parent
def pin(t):
 b=t.encode() if isinstance(t,str) else t
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,d):
 p=W/n;p.parent.mkdir(parents=True,exist_ok=True);t=json.dumps(d,ensure_ascii=False,indent=2)+'\n';p.write_text(t);return pin(t)
old_bytes=(B/'COMPLETE_API.json').read_bytes();old=json.loads(old_bytes);new=copy.deepcopy(old);ops=[]
for i,r in enumerate(new['own']):
 if r['kind']=='theorem':
  assert r['separator']==' := by\n' and r['body'].startswith('by\n')
  ops.append({'path':['own',i,'separator'],'before':r['separator'],'after':' := '});r['separator']=' := '
 assert r['type']+r['separator']+r['body']==r['full']
assert len(ops)==10
recovered=copy.deepcopy(new)
for op in ops:recovered['own'][op['path'][1]]['separator']=op['before']
assert recovered==old
assert json.dumps(recovered,ensure_ascii=False,indent=2)+'\n'==old_bytes.decode()
for p in B.rglob('*'):
 if p.is_file():
  dst=W/'history/original'/p.relative_to(B);dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dst)
for p in (B/'source').glob('*.lean.txt'):
 dst=W/'source'/p.name;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dst)
api=save('COMPLETE_API.json',new)
inverse=save('WHOLE_API_INVERSE.json',{'schema':'p196-incoming-port-api-separator-whole-inverse-v1','before':pin(old_bytes),'after':api,'operations':ops,'whole_old_text_recovered':True,'unchanged':'All source/full/type/body bytes, four definition separators, all eight called APIs and qualifications.','subject_invocations':0})
old_manifest=json.loads((B/'MANIFEST.json').read_text());manifest=copy.deepcopy(old_manifest);manifest['api']=api
manifest['metadata_predecessor']={'manifest':pin((B/'MANIFEST.json').read_bytes()),'index':pin((B/'INDEX.json').read_bytes()),'handoff':pin((B/'HANDOFF.json').read_bytes()),'publication':pin((B/'PUBLICATION.json').read_bytes())}
manifest['metadata_correction']={'scope':'Ten theorem separator fields only','inverse':inverse,'source_bytes_unchanged':True}
mp=save('MANIFEST.json',manifest)
comparison=save('METADATA_COMPARISON.json',{'status':'PASS','theorem_separators_changed':10,'definition_separators_unchanged':4,'complete_declaration_reconstructions':14,'whole_inverse_equal':True,'all_original_packet_files_preserved':True,'source_bytes_unchanged':all((W/'source'/p.name).read_bytes()==p.read_bytes()for p in (B/'source').glob('*.lean.txt')),'mathematical_review_repeated':False,'subject_invocations':0})
files=[{'path':str(p.relative_to(W)),**pin(p.read_bytes())}for p in sorted(W.rglob('*'))if p.is_file()and p.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']]
# Retain those predecessor descriptors explicitly despite their basename.
for name in ['INDEX.json','HANDOFF.json','PUBLICATION.json']:
 p=W/'history/original'/name;files.append({'path':str(p.relative_to(W)),**pin(p.read_bytes())})
files.sort(key=lambda r:r['path'])
index=save('INDEX.json',{'schema':'p196-incoming-port-api-separator-successor-index-v1','files':files})
handoff=save('HANDOFF.json',{'status':'METADATA_ONLY_SUCCESSOR_SOURCE_BYTES_UNCHANGED','manifest':mp,'index':index,'api':api,'inverse':inverse,'comparison':comparison,'sources':old_manifest['subjects'],'qualification':'Independent mathematical source peer continues on unchanged bc449/f8bec. No Lean, recurrence, enumeration, query or native invocation.'})
print(json.dumps({'manifest':mp,'index':index,'handoff':handoff,'api':api,'inverse':inverse,'files':len(files)},indent=2))
