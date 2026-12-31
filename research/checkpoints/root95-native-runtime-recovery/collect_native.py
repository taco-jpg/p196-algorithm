import pathlib,json,zlib,base64,hashlib,sys,re
root=pathlib.Path(__file__).resolve().parent
key=sys.argv[1]
run=root/'runs'/key
result_path=run/('RESULT_AXIOM_PARSER_CORRECTED.json' if (run/'RESULT_AXIOM_PARSER_CORRECTED.json').exists() else 'RESULT.json')
result=json.loads(result_path.read_text())
assert result['status']=='PASS'
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()}
def carrier(b,kind,extra=None):
 d={'codec':'zlib-base64','kind':kind,'raw':pin(b),'data':base64.b64encode(zlib.compress(b,9)).decode()}
 if extra:d.update(extra)
 return json.dumps(d,indent=2)+'\n'
files={}
for name in ['compile.log','audit.log','kernel_replay.log',result_path.name]:
 files['run/'+name]=(run/name).read_text()
deps=(run/'ACCEPTED_DEPENDENCIES.json').read_bytes()
files['run/ACCEPTED_DEPENDENCIES.json.zlib.json']=carrier(deps,'accepted-dependency-identities')
obj=pathlib.Path(result['object_path']).read_bytes()
assert pin(obj)==result['object']
files['objects/compiled.olean.zlib.json']=carrier(obj,'lean-olean',{'module':result['module'],'source':result['source']})
module=result['module']
sp=root.joinpath(*module.split('.')).with_suffix('.lean')
assert pin(sp.read_bytes())==result['source']
register_path=root/'inputs/NEW_VERIFIED_PROVIDERS.json'
registry=json.loads(register_path.read_text()) if register_path.exists() else {'providers':{}}
registry['providers'][module]={'source':result['source'],'object':result['object'],'imports':re.findall(r'^import\s+(\S+)',sp.read_text(),re.M),'local_source':str(sp),'local_object':result['object_path'],'authority':{'kind':'LOCAL_NEW_LEAN419_COMPILE_AUDIT_KERNEL_PASS','result_file':str(result_path),'result_pin':pin(result_path.read_bytes()),'canonical_registry_admission':False}}
tmp=register_path.with_suffix('.tmp');tmp.write_text(json.dumps(registry,indent=2)+'\n');tmp.replace(register_path)
packet={'result':result,'files':files}
payload=root/'payloads'/(key+'.json');payload.parent.mkdir(exist_ok=True)
payload.write_text(json.dumps(packet,ensure_ascii=False))
print(json.dumps({'path':str(payload),'chars':len(payload.read_text()),'result':result['status'],'files':len(files),'module':module}))
