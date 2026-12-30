from pathlib import Path
import hashlib,json,os,shutil,stat
root=Path(__file__).resolve().parents[3]
src=root/'runtime_cache/official_lean4_19_0'
dst=Path('/tmp/p196-runtime-cache-494839/official_lean4_19_0')
backup=src.with_name('official_lean4_19_0_verified_relocation_backup')
journal=root/'root_pending/checkpoint300/research/OFFICIAL_RUNTIME_RELOCATION.json'
assert src.is_dir() and not src.is_symlink()
assert not dst.exists() and not backup.exists() and not journal.exists()
def manifest(p):
    out={}
    for q in sorted(p.rglob('*')):
        k=q.relative_to(p).as_posix()
        mode=stat.S_IMODE(q.lstat().st_mode)
        if q.is_symlink():out[k]={'type':'symlink','target':os.readlink(q),'mode':mode}
        elif q.is_file():
            h=hashlib.sha256()
            with q.open('rb') as f:
                for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
            out[k]={'type':'file','bytes':q.stat().st_size,'sha256':h.hexdigest(),'mode':mode}
        elif q.is_dir():out[k]={'type':'directory','mode':mode}
    return out
before=manifest(src)
size=sum(x.get('bytes',0) for x in before.values())
assert shutil.disk_usage('/tmp').free>size+200_000_000
record={'original':str(src),'destination':str(dst),'status':'ORIGINAL_IDENTIFIED','bytes':size,'entries':before}
journal.write_text(json.dumps(record,indent=2)+'\n')
shutil.copytree(src,dst,symlinks=True)
assert manifest(dst)==before
record['status']='COPY_VERIFIED';journal.write_text(json.dumps(record,indent=2)+'\n')
os.rename(src,backup)
src.symlink_to(dst,target_is_directory=True)
assert manifest(src)==before
record['status']='EXACT_SYMLINK_READBACK_VERIFIED';journal.write_text(json.dumps(record,indent=2)+'\n')
shutil.rmtree(backup)
print(json.dumps({'entries':len(before),'preserved_bytes':size,'workspace_free':shutil.disk_usage(root).free,'tmp_free':shutil.disk_usage('/tmp').free,'compiler_invocations':0}))
