#!/usr/bin/env python3
"""Author-side read-only binding derivation. No native, cache, ref or authority action."""
from pathlib import Path
import argparse,hashlib,json,os,sys
sys.dont_write_bytecode=True
def identity(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
def unique(rows):
    result={}
    for key,value in rows:
        if key in result: raise ValueError('duplicate JSON key')
        result[key]=value
    return result
def parse(raw): return json.loads(raw,object_pairs_hook=unique,parse_constant=lambda _: (_ for _ in ()).throw(ValueError('nonfinite JSON')))
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--controls',type=Path,required=True)
    parser.add_argument('--manifest',type=Path,required=True)
    parser.add_argument('--manifest-sha256',required=True)
    parser.add_argument('--donor-binding',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    manifest_raw=args.manifest.read_bytes()
    if hashlib.sha256(manifest_raw).hexdigest()!=args.manifest_sha256: raise ValueError('manifest identity')
    manifest=parse(manifest_raw)
    if len(manifest['files'])!=12: raise ValueError('control domain')
    for item in manifest['files']:
        raw=(args.controls/item['path']).read_bytes()
        if identity(raw)!={k:item[k] for k in ('bytes','sha256','git_blob')}: raise ValueError('control identity')
    sys.path.insert(0,str(args.controls.resolve()))
    import compiler_policy_transition as policy
    import compilation_progress as progress
    raw=args.donor_binding.read_bytes()
    if len(raw)>policy.MAX_BINDING or identity(raw)!=progress.DONOR['files']['final-binding.json']['identity']: raise ValueError('complete donor binding identity')
    old=parse(raw)
    policy.source_contract(old)
    new=dict(old)
    new['control_files']={v['path']:{k:v[k] for k in ('bytes','sha256')} for v in manifest['files']}
    new['compiler_policy_execution']=policy.execution_contract(old['source'],policy.PROGRESS_MODE)
    progress.require_donor_relation(new,old)
    changed={k for k in set(old)|set(new) if old.get(k)!=new.get(k)}
    if changed!={'control_files','compiler_policy_execution'}: raise ValueError('binding mutation domain')
    result=(json.dumps(new,sort_keys=True,separators=(',',':'))+'\n').encode()
    if len(result)>policy.MAX_BINDING: raise ValueError('binding bound')
    if args.output.resolve() in {args.donor_binding.resolve(),args.manifest.resolve()}: raise ValueError('output preimage')
    with args.output.open('xb') as stream:
        stream.write(result);stream.flush();os.fsync(stream.fileno())
    print(json.dumps({'before':identity(raw),'after':identity(result),'changed_top_level_fields':sorted(changed),'source_fingerprint':policy.fingerprint(new['source']),'source_counts':new['source']['counts'],'source_equal':new['source']==old['source'],'runtime_equal':new['runtime_contract']==old['runtime_contract'],'native_invocations':0,'authority_issued':False},sort_keys=True))
    return 0
if __name__=='__main__': raise SystemExit(main())
