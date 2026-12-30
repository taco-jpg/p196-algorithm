from pathlib import Path
import hashlib,json,os,shutil,stat,re
root=Path(__file__).resolve().parents[3]
destination=Path('/tmp/p196-cold-packets-494839-306')
journal=root/'root_pending/checkpoint306/research/STORAGE_RELOCATION_05.json'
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
candidates=[]
choices={
 'root_pending':['checkpoint300','checkpoint301','checkpoint302','checkpoint303','checkpoint304'],
 'semantic_pending':['return_five_six_trap','phase17_three_future','return_seven','return_six_small_seventh','phase17_pair_profile_decidable_repair','phase25_forward'],
 'frontier_pending':['phase13_seven_fourteen','phase13_seven_nine_incoming','phase13_low_two_six_sixth','phase13_seven_sixth_residual','phase13_seven_nine_ten_next']}
choices['frontier_pending'] += [q.name for q in (root/'frontier_pending').glob('phase11_*') if q.is_dir() and not q.is_symlink()]
for parent,names in choices.items():
 for name in names:
  src=root/parent/name
  if src.is_dir() and not src.is_symlink():
   candidates.append((sum(q.stat().st_size for q in src.rglob('*') if q.is_file() and not q.is_symlink()),src,name,parent))
copied={}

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
