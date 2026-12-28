from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
manifest=json.loads((root/'SERIALIZED_LEDGER_BODY_MANIFEST.json').read_text())
def fp(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
files={}
for name,want in manifest['files'].items():
 b=(root/name).read_bytes();assert fp(b)==want,name;files[name]=b.decode()
r=(root/manifest['runner_file']).read_bytes();assert fp(r)==manifest['runner']
assert fp((root/manifest['input_file']).read_bytes())==manifest['input_binding']
out={'directory':manifest['original_directory'],'extra_files':files,'runner':r.decode(),'all_runner_operations':json.loads((root/manifest['all_runner_operations_file']).read_text())['operations'],'unchanged_inputs':manifest['input_binding']}
p=root/'LEDGER_JOIN_INPUT.json';assert not p.exists();p.write_text(json.dumps(out,ensure_ascii=False)+'\n')
print(json.dumps({'status':'COMPLETE_SERIALIZED_LEDGER_DATA_INPUT','files':len(files),'native_runs':0}))
