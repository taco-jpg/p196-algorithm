#!/usr/bin/env python3
import argparse, hashlib, json, os, shutil, stat, time
from pathlib import Path

BASE=Path('/tmp/p196-orbit-runtime043')
OWN=Path('/tmp/p196-2fda-cp162-hosted/local-runtime026/runtime/toolchain')
DONOR=Path('/workspace/shared/p196-d13-recovery618/runtime/lean4')
VIEW=BASE/'toolchain-exact-alias-view'
BACKUP=OWN.with_name('toolchain.original-tmpfs043')
COMPARE=BASE/'complete-toolchain-donor-comparison.compact.json'
RETAIN=['lib/lean/libInit.a','lib/lean/libLake.a','lib/lean/libLean.a','lib/lean/libStd.a']
CORRECT=['lib/libc++abi.so','lib/libunwind.so']

def hashfile(p):
    h=hashlib.sha256()
    with open(p,'rb') as f:
        for b in iter(lambda:f.read(1048576),b''): h.update(b)
    return h.hexdigest()

def pin(p):
    b=Path(p).read_bytes()
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}

def read_compare():
    assert pin(COMPARE)=={'blob':'9a9ae4d6da87166ed924f37e9fa054ef58980cac',
        'sha256':'2f90a0321338caed407dce136525d1bf897138b15bddc9790406a9dda5e328b2','bytes':1679967}
    d=json.loads(COMPARE.read_text())
    assert d['status']=='PASS_COMPLETE_COMPARISON' and not d['original_binding_failures']
    assert {r['relative_path'] for r in d['complete_differences']}==set(RETAIN+[p+'.gz' for p in RETAIN]+CORRECT)
    return d

def entry(p,follow=False,hash_payload=True):
    s=p.stat() if follow else p.lstat()
    r={'mode':stat.S_IMODE(s.st_mode)}
    if stat.S_ISREG(s.st_mode):
        r.update(type='file',bytes=s.st_size)
        if hash_payload:r['sha256']=hashfile(p)
    elif stat.S_ISDIR(s.st_mode):r['type']='directory'
    elif stat.S_ISLNK(s.st_mode):r.update(type='symlink',target=os.readlink(p))
    else:r['type']='unsupported'
    return r

def topology():
    rows=[];stack=[VIEW]
    while stack:
        d=stack.pop()
        for p in sorted(d.iterdir(),key=lambda x:x.name):
            rel=p.relative_to(VIEW).as_posix();e=entry(p,hash_payload=False)
            rows.append({'relative_path':rel,**e})
            if e['type']=='directory':stack.append(p)
    return sorted(rows,key=lambda r:r['relative_path'])

def capacity():
    result=[]
    for p in ['/tmp','/workspace']:
        v=os.statvfs(p);result.append({'path':p,'available_bytes':v.f_bavail*v.f_frsize,'total_bytes':v.f_blocks*v.f_frsize})
    mem={}
    for line in Path('/proc/meminfo').read_text().splitlines():
        if line.split(':')[0] in ['MemAvailable','MemFree','Shmem']:mem[line.split(':')[0]]=line.split(':',1)[1].strip()
    return {'filesystems':result,'memory':mem}

def save(name,d):
    p=BASE/name;p.write_text(json.dumps(d,ensure_ascii=False,separators=(',',':'))+'\n')
    print(json.dumps({'path':str(p),'identity':pin(p),'status':d['status']}),flush=True)
    return p

def prepare():
    d=read_compare();assert OWN.is_dir() and not OWN.is_symlink()
    assert not VIEW.exists() and not BACKUP.exists()
    ours={r['relative_path']:r['our_original'] for r in d['complete_entries'] if r['our_original'] is not None}
    theirs={r['relative_path']:r['authorized_donor'] for r in d['complete_entries'] if r['authorized_donor'] is not None}
    bad=RETAIN+CORRECT
    children={}
    for rel in ours:
        if rel=='.':continue
        parent=Path(rel).parent.as_posix();children.setdefault(parent,[]).append(rel)
    def build(rel):
        target=VIEW if rel=='.' else VIEW/rel
        expected=ours[rel]
        if expected['type']=='directory':
            affected=rel=='.' or any(x.startswith(rel+'/') for x in bad)
            if affected:
                target.mkdir();os.chmod(target,expected['mode'])
                for child in sorted(children.get(rel,[])):build(child)
            else:
                assert theirs[rel]==expected
                os.symlink(str(DONOR/rel),target,target_is_directory=True)
        elif expected['type']=='symlink':
            os.symlink(expected['target'],target)
        elif rel in RETAIN:
            assert entry(OWN/rel)==expected
            os.link(OWN/rel,target)
            assert (OWN/rel).stat().st_ino==target.stat().st_ino
        else:
            assert expected['type']=='file' and theirs[rel]==expected
            os.symlink(str(DONOR/rel),target)
    build('.')
    retained=[{'relative_path':p,**entry(VIEW/p),'device':(VIEW/p).stat().st_dev,
        'inode':(VIEW/p).stat().st_ino,'hardlinked_to_original':True} for p in RETAIN]
    save('toolchain-alias-preparation.json',{'schema':'p196.orbit.runtime043.exact-alias-preparation.v1',
        'status':'PREPARED_NOT_ACTIVATED','author':'/root/orbit_route','comparison':pin(COMPARE),
        'original_toolchain':str(OWN),'readonly_donor':str(DONOR),'replacement_view':str(VIEW),
        'backup_until_published_full_readback':str(BACKUP),'complete_topology':topology(),
        'retained_original_files':retained,'retained_bytes':sum(r['bytes'] for r in retained),
        'symlink_spelling_corrections':[r for r in d['complete_differences'] if r['relative_path'] in CORRECT],
        'excluded_donor_only_names':[p+'.gz' for p in RETAIN],
        'policy':'Read-only donor reuse; no donor chmod/write/codec. Original regular modes and original symlink spellings are preserved in resolved view. New directory/file alias topology is explicit, not original lstat equivalence.',
        'capacity':capacity(),'operations':{'native':0,'builds':0,'proofs':0,'codecs':0,'donor_writes':0,'provider_writes':0,'replacement':0}})

def switch_verify():
    d=read_compare();p=BASE/'toolchain-alias-preparation.json';prep=json.loads(p.read_text())
    assert prep['status']=='PREPARED_NOT_ACTIVATED' and prep['complete_topology']==topology()
    assert OWN.is_dir() and not OWN.is_symlink() and not BACKUP.exists()
    before=capacity()
    OWN.rename(BACKUP);os.symlink(str(VIEW),OWN,target_is_directory=True)
    failures=[];rows=[]
    for r in d['complete_entries']:
        rel=r['relative_path'];e=r['our_original']
        if e is None:continue
        path=OWN if rel=='.' else OWN/rel
        obs=entry(path,follow=e['type']!='symlink')
        ok=obs==e
        rows.append({'relative_path':rel,'original_equal':ok,'observed_payload':obs,
            'resolved_path':str(path.resolve()),'physical_at_named_path':entry(path,hash_payload=False)})
        if not ok:failures.append(rows[-1])
    for rel in [x+'.gz' for x in RETAIN]:assert not (OWN/rel).exists()
    checker=Path(d['checker_before']['path']);checker_now={'path':str(checker),**entry(checker)}
    assert checker_now==d['checker_before']
    assert os.readlink(OWN)==str(VIEW) and prep['complete_topology']==topology()
    result={'schema':'p196.orbit.runtime043.exact-donor-alias-binding.v1',
        'status':'PASS_EXACT_RESOLVED_PAYLOAD_WITH_EXPLICIT_ALIAS_TOPOLOGY' if not failures else 'FAIL_ALIAS_PAYLOAD',
        'author':'/root/orbit_route','comparison':pin(COMPARE),'preparation':pin(p),
        'original_runtime_receipt':{'blob':'c7c9efe9402e4b960d4afd95033f5d7bf4bdb1c4','sha256':'c19708858c08220ee02014cac4765e005273038f60d8f07a5697dd85f432ebe1','bytes':800965},
        'current_toolchain_path':str(OWN),'top_level_alias_target':str(VIEW),'readonly_donor_root':str(DONOR),
        'retained_original_static_archives':prep['retained_original_files'],
        'complete_alias_topology':prep['complete_topology'],'complete_payload_readback':rows,'failures':failures,
        'original_payload_entries':len(rows),'original_regular_bytes':d['our_regular_bytes'],
        'checker_before':d['checker_before'],'checker_after':checker_now,
        'metadata_qualification':'All original payload types/modes/hashes and original symlink spellings match after resolving the explicitly listed new aliases. Root and selected directory/file physical node types are new symlinks; no original physical-tree metadata equivalence is claimed.',
        'host_library_provenance':'The same six original host-library evidence files remain unrestored and are not runtime substitutes.',
        'backup_retained_pending_published_full_readback':str(BACKUP),'capacity_before':before,'capacity_after':capacity(),
        'operations':{'native':0,'builds':0,'proofs':0,'codecs':0,'donor_writes':0,'provider_writes':0,'checker_writes':0,'top_level_alias_replacements':1,'original_tree_deletion':0}}
    save('toolchain-alias-binding.json',result)
    assert not failures

def release():
    p=BASE/'toolchain-alias-binding.json';binding=json.loads(p.read_text())
    published=json.loads((BASE/'toolchain-alias-publication.json').read_text())
    assert published['status']=='PUBLISHED_EXACT_READBACK' and published['pin']==pin(p)
    assert binding['status']=='PASS_EXACT_RESOLVED_PAYLOAD_WITH_EXPLICIT_ALIAS_TOPOLOGY' and not binding['failures']
    assert OWN.is_symlink() and os.readlink(OWN)==str(VIEW)
    assert BACKUP.is_dir() and not BACKUP.is_symlink()
    d=read_compare();expected={r['relative_path']:r['our_original'] for r in d['complete_entries'] if r['our_original'] is not None}
    actual={'.':entry(BACKUP,hash_payload=False)};stack=[BACKUP]
    while stack:
        directory=stack.pop()
        for f in directory.iterdir():
            rel=f.relative_to(BACKUP).as_posix();actual[rel]=entry(f,hash_payload=False)
            if actual[rel]['type']=='directory':stack.append(f)
    assert set(actual)==set(expected)
    for rel,e in expected.items():assert actual[rel]=={k:v for k,v in e.items() if k!='sha256'}
    retained_before=[]
    for rel in RETAIN:
        a=(BACKUP/rel).stat();b=(VIEW/rel).stat()
        assert (a.st_dev,a.st_ino)==(b.st_dev,b.st_ino) and b.st_nlink>=2
        retained_before.append({'relative_path':rel,'device':b.st_dev,'inode':b.st_ino,'links':b.st_nlink})
    before=capacity();shutil.rmtree(BACKUP)
    assert not BACKUP.exists() and os.readlink(OWN)==str(VIEW)
    for rel in RETAIN:assert entry(VIEW/rel)==expected[rel]
    checker=Path(d['checker_before']['path']);assert {'path':str(checker),**entry(checker)}==d['checker_before']
    save('toolchain-original-cache-release.json',{'schema':'p196.orbit.runtime043.owned-toolchain-duplicate-release.v1',
        'status':'PASS_ONLY_OWN_REDUNDANT_TMPFS_TREE_REMOVED','author':'/root/orbit_route',
        'published_complete_binding':published,'deleted_owned_backup':str(BACKUP),'backup_entry_count':len(actual),
        'retained_static_archive_hardlinks':retained_before,'retained_regular_bytes':sum(expected[r]['bytes'] for r in RETAIN),
        'released_regular_payload_bytes':sum(r.get('bytes',0) for r in expected.values())-sum(expected[r]['bytes'] for r in RETAIN),
        'current_toolchain_path':str(OWN),'current_alias_target':str(VIEW),
        'capacity_before':before,'capacity_after':capacity(),
        'preserved':['all donor files','all four exact original static archives','checker subtree','all providers','all original failure/evidence records'],
        'operations':{'native':0,'builds':0,'proofs':0,'codecs':0,'donor_writes':0,'provider_writes':0,'checker_writes':0}})

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('action',choices=['prepare','switch-verify','release']);args=parser.parse_args()
    {'prepare':prepare,'switch-verify':switch_verify,'release':release}[args.action]()
