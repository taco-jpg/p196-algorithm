"""Export all frozen controls and the complete failed attempt; no proof execution."""
from pathlib import Path
import base64,hashlib,io,json,zipfile
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root103-six-fourteen-fifteen-fourth-native-v1')
E=Path('/workspace/library-files/p196-root103-61415-fourth-failed-v1-export-5c8c105226cc')
E.mkdir(exist_ok=False)
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def write(name,v):
 p=E/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2)+'\n');return pin(p)
manifest=json.loads((W/'controls/manifest.json').read_bytes())
assert dig((W/'controls/manifest.json').read_bytes())['sha256']=='621f287dc62c8c5799a44b7bb62177462135aaf3b994d751d241158d88ebbeff'
for f in manifest['files']:
 p=W/f['relative_path'];assert p.is_file() and not p.is_symlink()
 assert dig(p.read_bytes())=={k:f[k] for k in ('bytes','sha256','git_blob')}
attempt=W/'stage/attempts/BSixFourteenFifteenFourth/attempt01'
o=json.loads((attempt/'outcome.json').read_bytes());a=json.loads((attempt/'strict-build.json').read_bytes())
assert o['status']=='FAILED_PRESERVED' and o['actions']==[a] and a['exit_code']==1 and not a['wall_timeout']
assert dig((attempt/'strict-build.log').read_bytes())['sha256']==a['log_sha256']=='9d36d42fc62dbe098813bb7b753a823d708f2382c228d86f93ac46764b5413be'
assert not (W/'stage/accepted.json').exists() and not (W/'stage/completion.json').exists()
assert not (W/'stage/lib/P196/Direct196Overflow/BSixFourteenFifteenFourth.olean').exists()
files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and not str(p.relative_to(W)).startswith('stage/lib/'))
rows=[dict(path=str(p.relative_to(W)),**dig(p.read_bytes())) for p in files]
names={r['path'] for r in rows};assert {f['relative_path'] for f in manifest['files']}<=names
assert {str(p.relative_to(W)) for p in attempt.iterdir() if p.is_file()}<=names
buf=io.BytesIO()
with zipfile.ZipFile(buf,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for p,row in zip(files,rows):
  i=zipfile.ZipInfo(row['path'],(2000,1,1,0,0,0));i.compress_type=zipfile.ZIP_DEFLATED;i.external_attr=0o100644<<16;z.writestr(i,p.read_bytes())
raw=buf.getvalue();(E/'failed_v1_controls_and_evidence.zip').write_bytes(raw)
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 assert z.testzip() is None and z.namelist()==[r['path'] for r in rows]
 for r in rows:assert dig(z.read(r['path']))=={k:r[k] for k in ('bytes','sha256','git_blob')}
index=dict(schema='p196.61415fourth.failed-v1-control-evidence-index.v1',status='COMPLETE_FROZEN_CONTROLS_AND_ACTUAL_FAILURE',original_root=str(W),original_manifest=pin(W/'controls/manifest.json'),original_map=pin(W/'path_map.json'),outcome=pin(attempt/'outcome.json'),strict_record=pin(attempt/'strict-build.json'),strict_log=pin(attempt/'strict-build.log'),files=rows,file_count=len(rows),file_bytes=sum(r['bytes'] for r in rows),zip=pin(E/'failed_v1_controls_and_evidence.zip'),zip_crc_and_each_member_identity_verified=True,actual_failed_actions=1,unattempted_actions=['official-same-object-replay','imported-axiom-audit','full-type-audit'],target_object_present=False,acceptance_registry_present=False,provider_object_bytes_included=False,provider_object_authority='Existing132 accepted-provider inventory and exact source/object pins retained; accepted provider binary payloads are not duplicated in this control/evidence export.',new_native_actions=0,original_context_mutations=0)
idx=write('index.json',index)
parts=[];chunk_size=600000;count=(len(raw)+chunk_size-1)//chunk_size
for k in range(count):
 part=raw[k*chunk_size:(k+1)*chunk_size]
 carrier=dict(schema='p196.binary-carrier-part.v1',label='61415Fourth_failed_v1_controls_evidence',index=k,count=count,encoding='base64',decoded=dig(part),data=base64.b64encode(part).decode())
 p=write(f'carriers/part_{k:03d}.json',carrier);parts.append(p)
joined=b''.join(base64.b64decode(json.loads(Path(p['path']).read_text())['data'],validate=True) for p in parts)
assert joined==raw
descriptor=dict(schema='p196.61415fourth.failed-v1-export-descriptor.v1',status='LOCAL_COMPLETE_REMOTE_PUBLICATION_PENDING',index=idx,zip=pin(E/'failed_v1_controls_and_evidence.zip'),carriers=parts,whole_decoded_archive_verified=True,new_native_actions=0,original_context_mutations=0)
dp=write('descriptor.json',descriptor)
print(json.dumps(dict(directory=str(E),descriptor=dp,index=idx,file_count=len(rows),zip_bytes=len(raw),carrier_count=count),indent=2))
