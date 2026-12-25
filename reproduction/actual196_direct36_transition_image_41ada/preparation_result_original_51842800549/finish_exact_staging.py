from pathlib import Path
import os,json,hashlib,shutil,errno
ROOT=Path('/tmp/p196_transition_image_preparation_original_51842800549_0001')
inv=json.loads((ROOT/'staging_input_inventory.json').read_text())
availability=json.loads((ROOT/'staging_availability.json').read_text())
found=availability['resolved']
cache=ROOT/'exact_metadata_cache'
def describe(p,b=None):
    if b is None:b=p.read_bytes()
    return {'path':str(p),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
for row in json.loads((ROOT/'additional_exact_metadata.json').read_text()):
    b=row['raw'].encode()
    g=describe(Path('.'),b)['git_blob']
    assert g==row['git_blob'],g
    p=cache/g
    assert not p.exists(),str(p)
    p.write_bytes(b);found[g]=describe(p,b)
assert {r['git_blob'] for r in inv['files']}==set(found)
stage=ROOT/'input_stage'
assert not stage.exists()
stage.mkdir()
out=[]
links=0;copies=0
for row in inv['files']:
    d=found[row['git_blob']]
    p=Path(d['path']);assert p.is_file() and not p.is_symlink()
    before=describe(p);assert before==d
    if 'sha256' in row:assert (row['sha256'],row['bytes'])==(d['sha256'],d['bytes'])
    rel=Path(row['path']);assert not rel.is_absolute() and '..' not in rel.parts
    dst=stage/rel;dst.parent.mkdir(parents=True,exist_ok=True)
    assert not dst.exists()
    try:os.link(p,dst);links+=1
    except OSError as e:
        if e.errno!=errno.EXDEV:raise
        with dst.open('xb') as f:f.write(p.read_bytes())
        copies+=1
    actual=describe(dst)
    assert actual['git_blob']==row['git_blob'] and actual['sha256']==d['sha256'] and actual['bytes']==d['bytes']
    out.append({'path':row['path'],'git_blob':row['git_blob'],'sha256':d['sha256'],'bytes':d['bytes'],'origin_path':d['path']})
assert len(out)==1137
reader=stage/'reproduction/actual196_direct36_transition_image_41ada/intake_preparation.py'
assert hashlib.sha256(reader.read_bytes()).hexdigest()=='74623c98b8213e6128172c2814005ed8529e7de5c558b1af600b045223fc5f6b'
log=ROOT/'original_job.log'
assert describe(log)['sha256']=='05c95a0dd4ad5a80e2e1661338b00d81461c4c1068f46727a90f6fcaae6ba660'
report={'schema':'p196-preparation-intake-staging-readback-v1','status':'PASS_EXACT_ORIGINAL_INTAKE_STAGING','source_commit':inv['source_commit'],'base_commit':inv['base_commit'],'files':out,'file_count':len(out),'unique_blobs':len(found),'hardlinks':links,'cross_filesystem_copies':copies,'new_package_files':481,'strengthened_parent_files':389,'reverse_parent_files':267,'archive_scans':0,'reader_invocations':0,'proof_calls':0}
raw=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode()
dst=ROOT/'staging_readback.json';assert not dst.exists();dst.write_bytes(raw)
print(json.dumps({'status':report['status'],'file_count':len(out),'unique_blobs':len(found),'hardlinks':links,'cross_filesystem_copies':copies,'readback_sha256':hashlib.sha256(raw).hexdigest(),'readback_bytes':len(raw),'reader_sha256':hashlib.sha256(reader.read_bytes()).hexdigest(),'archive_scans':0,'reader_invocations':0,'proof_calls':0}))
