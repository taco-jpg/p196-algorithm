import base64,hashlib,json,os,pathlib,sys,urllib.request
root=pathlib.Path(sys.argv[1]);out=pathlib.Path(sys.argv[2]);p='docs/audit/maintenance_intake_binding.json';raw=(root/p).read_bytes();b=json.loads(raw);assert b['status']=='passed' and b['current_scope']['active_lean_modules']==6793
sha=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
req=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs',data=json.dumps({'encoding':'base64','content':base64.b64encode(raw).decode()}).encode(),headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json','Content-Type':'application/json'},method='POST')
with urllib.request.urlopen(req,timeout=120) as r:v=json.load(r)
assert v['sha']==sha
read_request=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/'+sha,headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json'})
with urllib.request.urlopen(read_request,timeout=120) as response:readback=json.load(response)
assert readback['sha']==sha and base64.b64decode(readback['content'])==raw
result={'status':'source-binding-passed','repository_audit_pending':True,'path':p,'git_blob':sha,'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'current_scope':b['current_scope'],'source_commit':b['current_upstream_commit'],'baseline_commit':b['organization_parent_commit'],'added_module_count':2,'added_endpoint_registrations':8,'new_compilation_claimed':False}
(out/'maintenance-intake-source-binding.json').write_text(json.dumps(result,indent=2)+'\n')
print('P196_MAINTENANCE_INTAKE_BINDING_JSON_BEGIN');print(json.dumps(result,sort_keys=True));print('P196_MAINTENANCE_INTAKE_BINDING_JSON_END')
