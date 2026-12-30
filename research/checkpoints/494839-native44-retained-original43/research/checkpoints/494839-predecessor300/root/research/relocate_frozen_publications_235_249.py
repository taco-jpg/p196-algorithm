from pathlib import Path
import hashlib,json,os,shutil
root=Path(__file__).resolve().parents[3]
destination=Path('/tmp/p196-publication-cache-494839')
journal=root/'root_pending/checkpoint300/research/PUBLICATION_RELOCATION_235_249.json'
assert not journal.exists()
rows=[]
def manifest(p):
    result={}
    for q in sorted(p.rglob('*')):
        assert not q.is_symlink(),str(q)
        if q.is_file():
            b=q.read_bytes()
            result[q.relative_to(p).as_posix()]={'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
    return result
for i in range(235,250):
    src=root/f'root_pending/checkpoint{i}/publication'
    if src.is_symlink() or not (src/'FILES.json').exists():continue
    dst=destination/f'checkpoint{i}'
    backup=src.with_name('publication_verified_relocation_backup')
    assert not dst.exists() and not backup.exists()
    before=manifest(src)
    shutil.copytree(src,dst)
    assert manifest(dst)==before
    row={'checkpoint':i,'original':str(src),'destination':str(dst),'files':before,'status':'COPY_VERIFIED'}
    rows.append(row);journal.write_text(json.dumps(rows,indent=2)+'\n')
    os.rename(src,backup)
    src.symlink_to(dst,target_is_directory=True)
    assert manifest(src)==before
    shutil.rmtree(backup)
    row['status']='EXACT_SYMLINK_READBACK_VERIFIED'
    journal.write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'directories':len(rows),'preserved_bytes':sum(f['bytes'] for r in rows for f in r['files'].values()),'workspace_free':shutil.disk_usage(root).free,'tmp_free':shutil.disk_usage('/tmp').free}))
