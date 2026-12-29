from pathlib import Path
import hashlib,json,os,shutil,stat,re
root=Path(__file__).resolve().parents[3]
destination=Path('/tmp/p196-completed-cache-494839-recovery306')
journal=root/'root_pending/checkpoint306/research/STORAGE_RELOCATION_04.json'
assert not journal.exists()
rows=[]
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
candidates=[(0,root/'runtime_pending/actual_continuation',0,'runtime_pending')]
for _,src,i,parent in sorted(candidates,key=lambda x:x[0],reverse=True):
    if shutil.disk_usage(root).free>450_000_000:break
    dst=destination/parent/src.name
    dst.parent.mkdir(parents=True,exist_ok=True)
    backup=src.with_name(src.name+'_verified_relocation_backup')
    assert src.is_dir() and not src.is_symlink()
    assert not dst.exists() and not backup.exists()
    before=manifest(src)
    size=sum(x.get('bytes',0) for x in before.values())
    inodes={}
    for q in src.rglob('*'):
        if q.is_file() and not q.is_symlink():
            st=q.stat();inodes[(st.st_dev,st.st_ino)]=st.st_size
    unique_bytes=sum(inodes.values())
    assert shutil.disk_usage('/tmp').free>unique_bytes+80_000_000
    row={'checkpoint':i,'original':str(src),'destination':str(dst),'bytes':size,'entries':before,'status':'ORIGINAL_IDENTIFIED'}
    rows.append(row);journal.write_text(json.dumps(rows,indent=2)+'\n')
    copied={}
    def hardlink_copy(source,target):
        st=os.stat(source);key=(st.st_dev,st.st_ino)
        if key in copied:os.link(copied[key],target)
        else:shutil.copy2(source,target);copied[key]=target
        return target
    shutil.copytree(src,dst,symlinks=True,copy_function=hardlink_copy)
    assert manifest(dst)==before
    row['status']='COPY_VERIFIED';journal.write_text(json.dumps(rows,indent=2)+'\n')
    os.rename(src,backup)
    src.symlink_to(dst,target_is_directory=True)
    assert manifest(src)==before
    row['status']='EXACT_SYMLINK_READBACK_VERIFIED';journal.write_text(json.dumps(rows,indent=2)+'\n')
    shutil.rmtree(backup)
    print(json.dumps({'checkpoint':i,'preserved_bytes':size,'workspace_free':shutil.disk_usage(root).free,'tmp_free':shutil.disk_usage('/tmp').free}),flush=True)
print(json.dumps({'status':'ALL_VERIFIED','directories':len(rows),'compiler_invocations':0}),flush=True)
