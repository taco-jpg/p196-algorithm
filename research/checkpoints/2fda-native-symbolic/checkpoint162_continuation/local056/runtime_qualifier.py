from pathlib import Path
import hashlib,json,os,subprocess
R=Path('/tmp/p196-2fda-cp162-hosted')
B=Path('/tmp/p196-2fda-local056/p196-2fda-native162')
D=Path('/workspace/shared/p196-d13-recovery618/runtime/lean4')
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
mp=R/'original-runtime-manifest.json';mb=mp.read_bytes()
assert pin(mb)=={'blob':'fe59cc889495bd7c2e6adbab6080b03d8fcdf431','sha256':'7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9','bytes':1755326}
m=json.loads(mb)
out={'schema':'p196.cp162.local056.existing-runtime-payload-qualification.v1','status':'CHECKING','original_manifest':pin(mb),'compiler_version_calls':0,'checker_calls':0,'proof_calls':0,'donor_writes':0,'host_library_substitution':False,'checked':[],'omitted':[]}
B.joinpath('evidence').mkdir(parents=True,exist_ok=True)
report=B/'evidence/current-runtime-payload-qualification.json'
def save():report.write_text(json.dumps(out,indent=2)+'\n')
save()
for row in m['files']:
 prefix='runtime/toolchain/'
 if not row['path'].startswith(prefix):continue
 rel=row['path'][len(prefix):]
 selected=row['type']=='file' and (rel=='bin/lean' or rel.endswith('.olean') or '.so' in Path(rel).name)
 if not selected:
  out['omitted'].append({'path':row['path'],'type':row['type'],'reason':'Outside selected executable, complete standard-olean and shared-library payload closure; no whole-tree restoration claim.'})
  continue
 p=D/rel
 assert p.is_file(),str(p)
 assert p.stat().st_size==row['bytes'],str(p)
 actual=digest(p);assert actual==row['sha256'],(str(p),actual,row['sha256'])
 out['checked'].append({'original':row,'path':str(p),'resolved_path':str(p.resolve()),'physical_alias':p.is_symlink(),'sha256_verified':actual})
compiler=D/'bin/lean';checker=Path('/tmp/p196-d13-checker628/lean4checker')
assert digest(compiler)==m['lean_sha256'] and compiler.stat().st_size==8880
assert digest(checker)==m['checker_sha256'] and checker.stat().st_size==154840392
env=dict(os.environ)
for k in ('GH_TOKEN','GITHUB_TOKEN','LEAN_SYSROOT','LD_LIBRARY_PATH'):env.pop(k,None)
v=subprocess.run([str(compiler),'--version'],env=env,text=True,capture_output=True,timeout=30)
out['compiler_version_calls']=1
assert v.returncode==0 and 'version 4.19.0' in v.stdout
out.update(status='PASSED_SELECTED_RUNTIME_PAYLOADS',compiler_version=v.stdout.strip(),selected_file_count=len(out['checked']),selected_bytes=sum(x['original']['bytes'] for x in out['checked']),qualification='Exact original payload bytes are checked at existing read-only donor paths. Static archives, source/header files, original host-library provenance and physical topology are not execution inputs and no complete original-tree restoration is claimed.')
save()
runtime={'schema':'p196.cp162.local056.qualified-existing-runtime.v1','status':'PASSED','compiler':{'path':str(compiler),'sha256':m['lean_sha256'],'bytes':8880},'checker':{'path':str(checker),'sha256':m['checker_sha256'],'bytes':154840392},'toolchain':m['toolchain'],'checker_revision':m['checker_commit'],'original_manifest':pin(mb),'current_payload_qualification':pin(report.read_bytes()),'tool_builds':0,'provider_compilations':0,'provider_replays':0,'host_library_substitution':False,'compiler_version':v.stdout.strip()}
(B/'evidence/runtime.json').write_text(json.dumps(runtime,indent=2)+'\n')
print(json.dumps({'status':out['status'],'selected_files':out['selected_file_count'],'selected_bytes':out['selected_bytes'],'qualification':pin(report.read_bytes()),'runtime':pin((B/'evidence/runtime.json').read_bytes()),'compiler_version':v.stdout.strip()}))
