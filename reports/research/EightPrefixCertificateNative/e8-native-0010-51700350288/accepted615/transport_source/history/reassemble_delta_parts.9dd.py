#!/usr/bin/env python3
"""Reassemble an exact existing ZIP; never parse an intake or invoke a proof."""
from pathlib import Path
import argparse,hashlib,json,os,resource,stat,time
ZIP_SHA='22be82feb0be288b2eaa67b19553ad53e2b70c3e51ae75beda2bf2dbe8b649c9'
ZIP_BYTES=39078378
CHUNK=4194304
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):h.update(b)
    return h.hexdigest()
def record(p,d):
    tmp=p.with_name(p.name+'.tmp')
    with tmp.open('x') as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
    tmp.replace(p)
def main():
    assert __debug__
    a=argparse.ArgumentParser(description=__doc__)
    for k in ['manifest','manifest-sha256','output','receipt']:a.add_argument('--'+k,required=True)
    args=a.parse_args()
    mf=Path(args.manifest).absolute();out=Path(args.output).absolute();receipt=Path(args.receipt).absolute()
    assert mf==mf.resolve() and mf.is_file() and not mf.is_symlink()
    assert sha(mf)==args.manifest_sha256
    m=json.loads(mf.read_text())
    assert set(m)=={'schema','archive_sha256','archive_bytes','chunk_bytes','parts'}
    assert m['schema']=='e8-intake516-delta-opaque-parts-v1'
    assert m['archive_sha256']==ZIP_SHA and m['archive_bytes']==ZIP_BYTES and m['chunk_bytes']==CHUNK
    assert len(m['parts'])==10
    assert out==out.resolve() and receipt==receipt.resolve()
    assert out.parent.is_dir() and receipt.parent.is_dir()
    assert not os.path.lexists(out) and not os.path.lexists(receipt)
    partial=out.with_name(out.name+'.partial');assert not os.path.lexists(partial)
    paths=[]
    for i,b in enumerate(m['parts']):
        assert set(b)=={'index','path','bytes','sha256'} and b['index']==i
        assert b['path']==f'part-{i:03d}.bin'
        assert b['bytes']==min(CHUNK,ZIP_BYTES-i*CHUNK)
        assert len(b['sha256'])==64 and all(c in '0123456789abcdef' for c in b['sha256'])
        p=mf.parent/b['path'];s=p.lstat()
        assert p==p.resolve() and stat.S_ISREG(s.st_mode) and not p.is_symlink() and s.st_size==b['bytes']
        paths.append(p)
    assert out not in paths and receipt not in paths and partial not in paths
    rec={'status':'RECONSTRUCTION_STARTED','manifest_sha256':args.manifest_sha256,'expected_archive_sha256':ZIP_SHA,'expected_archive_bytes':ZIP_BYTES,'producer_sha256':sha(Path(__file__)),'proof_actions':0,'intake_invocations':0}
    record(receipt,rec);started=time.monotonic()
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_CPU,(90,90))
    resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
    try:
        whole=hashlib.sha256();total=0
        with partial.open('xb') as target:
            for p,b in zip(paths,m['parts']):
                h=hashlib.sha256();n=0
                with p.open('rb') as source:
                    for block in iter(lambda:source.read(1048576),b''):
                        n+=len(block);assert n<=b['bytes'];h.update(block);whole.update(block);target.write(block)
                assert n==b['bytes'] and h.hexdigest()==b['sha256'];total+=n
        assert total==ZIP_BYTES and whole.hexdigest()==ZIP_SHA
        assert sha(mf)==args.manifest_sha256 and not os.path.lexists(out)
        partial.replace(out)
        rec.update(status='EXACT_ORIGINAL_ZIP_RECONSTRUCTED',bytes=total,sha256=whole.hexdigest())
    except BaseException as error:
        rec.update(status='FAILED_NO_GATE',error_type=type(error).__name__);raise
    finally:
        rec['seconds']=time.monotonic()-started;record(receipt,rec)
    print(json.dumps(rec,sort_keys=True))
if __name__=='__main__':main()
