from pathlib import Path
import json, hashlib, shutil, os, stat
ROOT=Path('/dev/shm/p196_2fda_native149/recovered159-cap-ten-nine-one')
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
plan=json.loads((ROOT/'recovery/gate-plan002.json').read_text())
closure=json.loads((ROOT/'recovery/minimal-closure002.json').read_text())
assert pin((ROOT/'recovery/minimal-closure002.json').read_bytes())==plan['expected_parent_closure']
target=ROOT/'native/sources002';assert not target.exists();target.mkdir()
rows=[]
for row in closure['rows']:
 rel=Path(*row['module'].split('.')).with_suffix('.lean')
 old=(ROOT/'source002'/rel) if row['module']==plan['module'] else (ROOT/'native/sources001'/rel)
 data=old.read_bytes();before=old.lstat();assert stat.S_ISREG(before.st_mode) and not old.is_symlink() and pin(data)==row['source']
 dest=target/rel;dest.parent.mkdir(parents=True,exist_ok=True)
 with dest.open('xb') as stream:stream.write(data);stream.flush();os.fsync(stream.fileno())
 dest.chmod(0o444);after=dest.lstat();assert after.st_nlink==1 and stat.S_IMODE(after.st_mode)==0o444 and pin(dest.read_bytes())==row['source']
 assert old.lstat().st_mode==before.st_mode and old.lstat().st_nlink==before.st_nlink
 rows.append({'module':row['module'],'source':row['source'],'original':str(old),'destination':str(dest),'original_mode':oct(stat.S_IMODE(before.st_mode)),'original_nlink':before.st_nlink,'destination_mode':'0o444','destination_nlink':1})
receipt={'schema':'AOneTenNineOne.FreshSource002Copies.v1','status':'EXACT','rows':rows,'old_sources_modified':0,'objects_copied':0,'parent_objects':'Exact readonly independent native/lib001 reused','native_invocations':0,'codec_operations':0}
(ROOT/'recovery/source002-copy-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'status':'EXACT','source_count':len(rows),'object_copies':0}))
