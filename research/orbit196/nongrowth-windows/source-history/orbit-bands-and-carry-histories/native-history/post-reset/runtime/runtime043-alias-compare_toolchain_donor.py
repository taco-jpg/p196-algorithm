#!/usr/bin/env python3
import hashlib, json, os, stat, time
from pathlib import Path

OWN = Path('/tmp/p196-2fda-cp162-hosted/local-runtime026/runtime/toolchain')
DONOR = Path('/workspace/shared/p196-d13-recovery618/runtime/lean4')
BASE = Path('/tmp/p196-orbit-runtime043')
ORIGINAL = BASE / 'original516335-runtime_manifest.json'

def digest(path):
    h = hashlib.sha256()
    with open(path, 'rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            h.update(block)
    return h.hexdigest()

def pin(path):
    data = Path(path).read_bytes()
    return {'blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}

def entry(path):
    s = path.lstat()
    r = {'mode': stat.S_IMODE(s.st_mode)}
    if stat.S_ISREG(s.st_mode):
        r.update(type='file', bytes=s.st_size, sha256=digest(path))
    elif stat.S_ISDIR(s.st_mode):
        r.update(type='directory')
    elif stat.S_ISLNK(s.st_mode):
        r.update(type='symlink', target=os.readlink(path))
    else:
        r.update(type='unsupported')
    return r

def inventory(root):
    out = {'.': entry(root)}
    stack = [root]
    while stack:
        directory = stack.pop()
        for p in sorted(directory.iterdir(), key=lambda x: x.name):
            rel = p.relative_to(root).as_posix()
            out[rel] = entry(p)
            if out[rel]['type'] == 'directory':
                stack.append(p)
    return out

def capacity(path):
    s = os.statvfs(path)
    return {'path': str(path), 'available_bytes': s.f_bavail*s.f_frsize,
            'total_bytes': s.f_blocks*s.f_frsize}

def main():
    assert OWN.is_dir() and not OWN.is_symlink()
    assert DONOR.is_dir() and not DONOR.is_symlink()
    assert pin(ORIGINAL) == {'blob':'fe59cc889495bd7c2e6adbab6080b03d8fcdf431',
        'sha256':'7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9','bytes':1755326}
    original=json.loads(ORIGINAL.read_text())
    before=[capacity('/tmp'),capacity('/workspace')]
    own=inventory(OWN)
    donor=inventory(DONOR)
    rows=[];differences=[];original_failures=[]
    for rel in sorted(set(own)|set(donor)):
        a=own.get(rel);b=donor.get(rel)
        eq=a==b
        rows.append({'relative_path':rel,'our_original':a,'authorized_donor':b,'exact_equal':eq})
        if not eq: differences.append(rows[-1])
    original_count=0
    for r in original['files']:
        if not r['path'].startswith('runtime/toolchain/'):
            continue
        original_count+=1
        rel=r['path'][len('runtime/toolchain/'):]
        e={k:r[k] for k in ['type','mode','bytes','sha256','target'] if k in r}
        if e.get('type')=='symlink' and 'mode' not in e: e['mode']=0o777
        if own.get(rel)!=e: original_failures.append({'relative_path':rel,'expected':e,'observed':own.get(rel)})
    checker=OWN.parent/'checker/.lake/build/bin/lean4checker'
    report={'schema':'p196.orbit.runtime043.authorized-donor-comparison.v1',
        'author':'/root/orbit_route','status':'PASS_COMPLETE_COMPARISON' if not original_failures else 'FAIL_OWN_ORIGINAL_BINDING',
        'created_utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),
        'authorization':'Root cites Serotine803 events19037/19046; read-only donor reuse; no donor mutation',
        'our_root':str(OWN),'authorized_donor_root':str(DONOR),
        'original_manifest':pin(ORIGINAL),'our_original_manifest_records':original_count,
        'original_binding_failures':original_failures,
        'our_entry_count':len(own),'donor_entry_count':len(donor),
        'our_regular_bytes':sum(r.get('bytes',0) for r in own.values()),
        'complete_entries':rows,'complete_differences':differences,
        'exact_equal_entries':sum(r['exact_equal'] for r in rows),
        'checker_before':{'path':str(checker),**entry(checker)},
        'capacity_before':before,
        'operations':{'native':0,'builds':0,'proofs':0,'codecs':0,'donor_writes':0,'provider_writes':0,'replacement':0}}
    out=BASE/'complete-toolchain-donor-comparison.json'
    out.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({'report':str(out),'identity':pin(out),'status':report['status'],
        'own_entries':len(own),'donor_entries':len(donor),'own_regular_bytes':report['our_regular_bytes'],
        'original_binding_failures':len(original_failures),'differences':differences},ensure_ascii=False))

if __name__=='__main__': main()
