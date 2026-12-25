#!/usr/bin/env python3
"""Reassemble an exact existing ZIP; never parse an intake or invoke a proof."""
from pathlib import Path
import argparse,hashlib,json,os,resource,stat,time
ZIP_SHA='38284110624723669632a9c87f24a7dec406b0ca9f1b324288964059818eed2a'
ZIP_BYTES=24123126
ZIP_GIT_BLOB='62ea447c941a35e11e45d8cb7c16b87e98af3159'
MANIFEST_SHA='ba56c06bb5dc223556c748cdf3c753ef900c35b02a56024278808d6a2b667d5b'
MANIFEST_BYTES=4766
PARTS_DIR='reports/research/EightPrefixCertificateNative/e8-native-depth4-partition-evenchargelocalcolumns01-51786601896/original_member_parts/17849101774/result_packet/native_result.zip'
ARCHIVE_REL='reports/research/EightPrefixCertificateNative/e8-native-depth4-partition-evenchargelocalcolumns01-51786601896/original_output/result_packet/native_result.zip'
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
    if not __debug__: raise RuntimeError('Python optimization is not permitted')
    a=argparse.ArgumentParser(description=__doc__)
    for k in ['repository-root','manifest','manifest-sha256','output','receipt']:a.add_argument('--'+k,required=True)
    args=a.parse_args()
    root=Path(args.repository_root).absolute()
    assert root==root.resolve() and root.is_dir() and not root.is_symlink()
    mf=Path(args.manifest).absolute();out=Path(args.output).absolute();receipt=Path(args.receipt).absolute()
    assert mf==root/PARTS_DIR/'PARTS.json' and out==root/ARCHIVE_REL
    assert args.manifest_sha256==MANIFEST_SHA and mf.stat().st_size==MANIFEST_BYTES
    assert mf==mf.resolve() and mf.is_file() and not mf.is_symlink()
    assert sha(mf)==args.manifest_sha256
    m=json.loads(mf.read_text())
    assert set(m)=={'all_original_member_bytes_preserved','artifact_id','inner_archive_expanded',
        'original_crc32','original_member','original_member_bytes','original_member_git_blob_created',
        'original_member_git_blob_sha','original_member_path','original_member_sha256','original_zip_mode',
        'pack_receipt_binding','parts','recompression','schema'}
    assert m['schema']=='e8-exact-original-large-zip-member-parts-v1'
    assert m['artifact_id']==17849101774 and m['original_member']=='result_packet/native_result.zip'
    assert m['original_member_path']==ARCHIVE_REL and m['original_member_sha256']==ZIP_SHA
    assert m['original_member_bytes']==ZIP_BYTES and m['original_member_git_blob_sha']==ZIP_GIT_BLOB
    assert m['all_original_member_bytes_preserved'] is True and m['recompression'] is False
    assert m['inner_archive_expanded'] is False and m['original_member_git_blob_created'] is False
    assert m['original_zip_mode']=='0o100644' and m['original_crc32']==2244850203
    assert len(m['parts'])==6
    assert out==out.resolve() and receipt==receipt.resolve()
    assert out.parent.is_dir() and receipt.parent.is_dir()
    assert not os.path.lexists(out) and not os.path.lexists(receipt)
    assert not receipt.is_relative_to(root)
    partial=receipt.with_name(receipt.name+'.archive.partial');assert not os.path.lexists(partial)
    assert partial.parent.stat().st_dev==out.parent.stat().st_dev
    paths=[]
    for i,b in enumerate(m['parts']):
        assert set(b)=={'offset','path','bytes','sha256','git_blob_sha'} and b['offset']==i*CHUNK
        assert b['path']==PARTS_DIR+f'/part-{i:03d}.bin'
        assert b['bytes']==min(CHUNK,ZIP_BYTES-i*CHUNK)
        assert len(b['sha256'])==64 and all(c in '0123456789abcdef' for c in b['sha256'])
        assert len(b['git_blob_sha'])==40 and all(c in '0123456789abcdef' for c in b['git_blob_sha'])
        p=root/b['path'];s=p.lstat()
        assert p==p.resolve() and stat.S_ISREG(s.st_mode) and not p.is_symlink() and s.st_size==b['bytes']
        paths.append(p)
    assert out not in paths and receipt not in paths and partial not in paths
    assert mf not in (out,receipt,partial)
    rec={'status':'RECONSTRUCTION_STARTED','manifest_sha256':args.manifest_sha256,'expected_archive_sha256':ZIP_SHA,'expected_archive_bytes':ZIP_BYTES,'producer_sha256':sha(Path(__file__)),'proof_actions':0,'intake_invocations':0}
    record(receipt,rec);started=time.monotonic()
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_CPU,(90,90))
    resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
    try:
        whole=hashlib.sha256();total=0
        whole_git=hashlib.sha1(('blob '+str(ZIP_BYTES)+'\0').encode('ascii'))
        with partial.open('xb') as target:
            for p,b in zip(paths,m['parts']):
                h=hashlib.sha256();n=0
                part_git=hashlib.sha1(('blob '+str(b['bytes'])+'\0').encode('ascii'))
                with p.open('rb') as source:
                    for block in iter(lambda:source.read(1048576),b''):
                        n+=len(block);assert n<=b['bytes'];h.update(block);whole.update(block)
                        part_git.update(block);whole_git.update(block);target.write(block)
                assert n==b['bytes'] and h.hexdigest()==b['sha256'] and part_git.hexdigest()==b['git_blob_sha']
                total+=n
            target.flush();os.fsync(target.fileno())
        assert total==ZIP_BYTES and whole.hexdigest()==ZIP_SHA and whole_git.hexdigest()==ZIP_GIT_BLOB
        assert sha(mf)==args.manifest_sha256 and not os.path.lexists(out)
        partial.replace(out)
        rec.update(status='EXACT_ORIGINAL_ZIP_RECONSTRUCTED',bytes=total,sha256=whole.hexdigest(),
            git_blob_sha=whole_git.hexdigest(),original_parts=6,original_member_crc32=m['original_crc32'],
            inner_archive_parsed=False,recompression=False)
    except BaseException as error:
        rec.update(status='FAILED_NO_GATE',error_type=type(error).__name__);raise
    finally:
        rec['seconds']=time.monotonic()-started;record(receipt,rec)
    print(json.dumps(rec,sort_keys=True))
if __name__=='__main__':main()
