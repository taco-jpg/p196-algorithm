#!/usr/bin/env python3
"""Reconstruct one saved original archive and retain its exact fixed result member."""
from pathlib import Path, PurePosixPath
import argparse,hashlib,json,os,resource,stat,time,zipfile
ARCHIVE_SHA = "2d463f86e77408e26a75d33626ca3faaf763e577568da89f5ab6382e08a50c8a"
ARCHIVE_BYTES = 110813236
MANIFEST_SHA = "fef67093e625baa0e9f953aba4457b0bca50e184e584d55a461bd6703660795d"
MANIFEST_BYTES = 9395
PARTS_DIR = "reports/research/EightPostSevenLateFoundation624Native01/52227803616/original_archives/18024470949"
DIRECTORY_REL = "research/ci/e8_postseven_after_foundation624_intake01_v1/ORIGINAL_ARCHIVE_DIRECTORY.json"
DIRECTORY_SHA = "aea56f907b8508ce8bbd0e970c69e260a7329843e4dea11eb801a0b763633fd0"
DIRECTORY_BYTES = 643559
MEMBER="result_packet/native_result.zip"
MEMBER_SHA = "a1e7e9afd9a68b1f211dda6517ed8be5958c2e9f9f4f99d08e7fbbc00b2bef0b"
MEMBER_BYTES = 26138566
MEMBER_GIT = "d7cb54e629d71d0e3b9da89c569e62026fcef376"
MEMBER_CRC = 139451788
MEMBER_COMPRESSED = 25795169
MEMBER_REL = "reports/research/EightPostSevenLateFoundation624Native01/52227803616/original_output/result_packet/native_result.zip"
CHUNK=4194304
MEMBER_CAP=64*1024**2
EXPANDED_CAP=512*1024**2
ENTRY_CAP=10000
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):h.update(b)
    return h.hexdigest()
def record(p,d):
    tmp=p.with_name(p.name+'.tmp')
    with tmp.open('x') as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
    tmp.replace(p)
def unique(pairs):
    out={}
    for key,value in pairs:
        assert key not in out
        out[key]=value
    return out
def relative(name):
    assert isinstance(name,str) and name and '\\' not in name and '\x00' not in name
    path=PurePosixPath(name)
    assert not path.is_absolute() and all(x not in ('','.','..') for x in path.parts)
    assert path.as_posix()==name.rstrip('/')
    return path
def main():
    if not __debug__: raise RuntimeError('Python optimization is not permitted')
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ['repository-root','manifest','manifest-sha256','directory','directory-sha256','output','receipt']:
        parser.add_argument('--'+key,required=True)
    args=parser.parse_args()
    root=Path(args.repository_root).absolute()
    assert root==root.resolve() and root.is_dir() and not root.is_symlink()
    mf=Path(args.manifest).absolute();df=Path(args.directory).absolute()
    out=Path(args.output).absolute();receipt=Path(args.receipt).absolute()
    assert mf==root/PARTS_DIR/'PARTS.json' and out==root/MEMBER_REL
    assert df==root/DIRECTORY_REL
    assert args.manifest_sha256==MANIFEST_SHA and args.directory_sha256==DIRECTORY_SHA
    for path,size,digest in [(mf,MANIFEST_BYTES,MANIFEST_SHA),(df,DIRECTORY_BYTES,DIRECTORY_SHA)]:
        assert path==path.resolve() and path.is_file() and not path.is_symlink()
        assert path.stat().st_size==size and sha(path)==digest
    manifest=json.loads(mf.read_text(),object_pairs_hook=unique)
    expected=json.loads(df.read_text(),object_pairs_hook=unique)
    assert set(manifest)=={'archive_bytes','archive_sha256','artifact_id','parts','recompression'}
    assert manifest['artifact_id']==18024470949 and manifest['recompression'] is False
    assert manifest['archive_bytes']==ARCHIVE_BYTES and manifest['archive_sha256']==ARCHIVE_SHA
    assert expected['schema']=='e8-postseven-saved-original-archive-directory-v1'
    observation=expected['historical_first_collector_directory_observation']
    assert observation['artifact_id']==18024470949
    assert observation['archive_bytes']==ARCHIVE_BYTES and observation['archive_sha256']==ARCHIVE_SHA
    assert observation['member_count']==1928 and observation['expanded_bytes']==295121933
    assert observation['maximum_regular_member_bytes']==39635184
    assert len(manifest['parts'])==27
    assert out==out.resolve() and receipt==receipt.resolve()
    assert out.parent.is_dir() and receipt.parent.is_dir() and not receipt.is_relative_to(root)
    archive=receipt.parent.parent/'saved_originals/original_output.zip'
    assert archive==archive.resolve() and archive.parent.is_dir()
    partial=archive.with_name(archive.name+'.partial')
    member_partial=out.with_name(out.name+'.partial')
    for path in [out,receipt,archive,partial,member_partial]:
        assert not os.path.lexists(path)
    assert partial.parent.stat().st_dev==archive.parent.stat().st_dev
    paths=[]
    for i,binding in enumerate(manifest['parts']):
        assert set(binding)=={'offset','path','bytes','sha256','git_blob_sha'}
        assert type(binding['offset']) is int and binding['offset']==i*CHUNK
        assert binding['path']==PARTS_DIR+f'/part-{i:03d}.bin'
        assert type(binding['bytes']) is int and binding['bytes']==min(CHUNK,ARCHIVE_BYTES-i*CHUNK)
        assert len(binding['sha256'])==64 and all(x in '0123456789abcdef' for x in binding['sha256'])
        assert len(binding['git_blob_sha'])==40 and all(x in '0123456789abcdef' for x in binding['git_blob_sha'])
        path=root/binding['path'];before=path.lstat()
        assert path==path.resolve() and stat.S_ISREG(before.st_mode) and not path.is_symlink()
        assert before.st_size==binding['bytes']
        assert path not in (out,receipt,archive,partial,member_partial)
        paths.append(path)
    rec={'status':'RECONSTRUCTION_STARTED','manifest_sha256':MANIFEST_SHA,'directory_sha256':DIRECTORY_SHA,
         'expected_archive_sha256':ARCHIVE_SHA,'expected_archive_bytes':ARCHIVE_BYTES,
         'selected_member':MEMBER,'expected_member_sha256':MEMBER_SHA,'expected_member_bytes':MEMBER_BYTES,
         'producer_sha256':sha(Path(__file__)),'proof_actions':0,'intake_invocations':0,
         'original_acquisitions':0,'recompression':False}
    record(receipt,rec);started=time.monotonic()
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_CPU,(90,90))
    resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
    try:
        whole=hashlib.sha256();total=0
        with partial.open('xb') as target:
            for path,binding in zip(paths,manifest['parts']):
                h=hashlib.sha256();n=0
                part_git=hashlib.sha1(('blob '+str(binding['bytes'])+'\0').encode('ascii'))
                before=path.stat()
                with path.open('rb') as source:
                    for block in iter(lambda:source.read(1048576),b''):
                        n+=len(block);assert n<=binding['bytes']
                        h.update(block);whole.update(block);part_git.update(block);target.write(block)
                after=path.stat()
                assert (before.st_dev,before.st_ino,before.st_mode,before.st_size,before.st_mtime_ns,before.st_ctime_ns)==(after.st_dev,after.st_ino,after.st_mode,after.st_size,after.st_mtime_ns,after.st_ctime_ns)
                assert n==binding['bytes'] and h.hexdigest()==binding['sha256']
                assert part_git.hexdigest()==binding['git_blob_sha']
                total+=n
            target.flush();os.fsync(target.fileno())
        assert total==ARCHIVE_BYTES and whole.hexdigest()==ARCHIVE_SHA
        assert sha(mf)==MANIFEST_SHA and sha(df)==DIRECTORY_SHA and not os.path.lexists(archive)
        partial.replace(archive)
        rec.update(status='EXACT_OUTER_ARCHIVE_RECONSTRUCTED',archive_sha256=whole.hexdigest(),archive_bytes=total,
                   original_parts=27,outer_original_retained=str(archive))
        record(receipt,rec)
        with zipfile.ZipFile(archive) as source:
            infos=source.infolist()
            names=[info.filename for info in infos]
            assert len(infos)==len(set(names))==1928 and len(infos)<=ENTRY_CAP
            assert sum(info.file_size for info in infos)==295121933<=EXPANDED_CAP
            observed=[]
            for info in infos:
                relative(info.filename)
                assert not info.flag_bits&1
                mode=info.external_attr>>16
                if info.is_dir():
                    assert stat.S_ISDIR(mode) and info.file_size==0
                else:
                    assert stat.S_ISREG(mode) and 0<=info.file_size<=MEMBER_CAP
                observed.append({'bytes':info.file_size,'compressed_bytes':info.compress_size,
                    'crc32':info.CRC,'directory':info.is_dir(),'name':info.filename,'original_zip_mode':oct(mode)})
            assert observed==observation['members']
            assert max((info.file_size for info in infos if not info.is_dir()),default=0)==39635184
            selected=[info for info in infos if info.filename==MEMBER]
            assert len(selected)==1
            info=selected[0]
            assert not info.is_dir() and info.file_size==MEMBER_BYTES and info.compress_size==MEMBER_COMPRESSED
            assert info.CRC==MEMBER_CRC and info.external_attr>>16==0o100644
            value=hashlib.sha256();git_value=hashlib.sha1(('blob '+str(MEMBER_BYTES)+'\0').encode('ascii'));count=0
            with source.open(info) as incoming,member_partial.open('xb') as target:
                for block in iter(lambda:incoming.read(1048576),b''):
                    count+=len(block);assert count<=MEMBER_BYTES
                    target.write(block);value.update(block);git_value.update(block)
                target.flush();os.fsync(target.fileno())
            assert count==MEMBER_BYTES and value.hexdigest()==MEMBER_SHA and git_value.hexdigest()==MEMBER_GIT
        assert sha(archive)==ARCHIVE_SHA and sha(mf)==MANIFEST_SHA and sha(df)==DIRECTORY_SHA
        assert not os.path.lexists(out)
        member_partial.replace(out)
        rec.update(status='EXACT_SAVED_ORIGINAL_AND_RESULT_MEMBER_RECONSTRUCTED',
            member_bytes=count,member_sha256=value.hexdigest(),member_git_blob_sha=git_value.hexdigest(),
            selected_member_crc32=MEMBER_CRC,outer_directory_entries=1928,
            outer_expanded_bytes=295121933,inner_archive_expanded=False,original_parts_unchanged=True)
    except BaseException as error:
        rec.update(status='FAILED_NO_GATE',error_type=type(error).__name__);raise
    finally:
        rec['seconds']=time.monotonic()-started;record(receipt,rec)
    print(json.dumps(rec,sort_keys=True))
if __name__=='__main__':main()
