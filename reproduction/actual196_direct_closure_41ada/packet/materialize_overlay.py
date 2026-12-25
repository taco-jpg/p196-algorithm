"""Materialize an exact, non-overwriting overlay over the original native21 packet."""
from pathlib import Path,PurePosixPath
import argparse,base64,gzip,hashlib,json,os,re

def sha(raw):return hashlib.sha256(raw).hexdigest()
def require(ok,message):
    if not ok:raise ValueError(message)

def raw_payload(package,row):
    p=PurePosixPath(row['path'])
    require(str(p)==row['path'] and not p.is_absolute() and '..' not in p.parts
            and re.fullmatch(r'[A-Za-z0-9_./-]+',row['path']) is not None,'Unsafe output path')
    require(re.fullmatch(r'payload/[0-9]{4}\.b64',row['payload']) is not None,'Unsafe payload path')
    raw=(package/row['payload']).read_bytes()
    require(len(raw)==row['payload_bytes'] and sha(raw)==row['payload_sha256'],'Text payload differs')
    data=gzip.decompress(base64.b64decode(b''.join(raw.splitlines()),validate=True))
    require(len(data)==row['bytes'] and sha(data)==row['sha256'],'Decoded payload differs')
    return data

def main():
    p=argparse.ArgumentParser();p.add_argument('--root',required=True,type=Path)
    p.add_argument('--materialize',action='store_true');args=p.parse_args()
    package=Path(__file__).resolve().parent;raw=(package/'manifest.json').read_bytes();m=json.loads(raw)
    require(m['schema']=='p196-original-full-closure-overlay-v1' and m['status']=='REVIEWED_READY_ONE_NEW_ATTEMPT',
            'Overlay is not fully bound and reviewed')
    require(str(args.root)==m['required_workspace_root']=='/workspace/scratch/41adaf5a294f','Wrong workspace root')
    paths=[row['path'] for row in m['files']];require(len(paths)==len(set(paths)),'Repeated overlay path')
    for row in m['files']:raw_payload(package,row)
    if not args.materialize:
        print(json.dumps({'status':'OVERLAY_BYTES_VERIFIED_NO_FILES_WRITTEN','files':len(paths)}));return
    base=json.loads((args.root/'materialization_receipt.json').read_text())
    require(base['status']=='EXACT_BYTES_MATERIALIZED'
            and base['source_manifest_sha256']==m['base_manifest_sha256'],'Frozen base restoration differs')
    for row in m['files']:
        target=args.root/row['path']
        require(not target.exists() and not target.is_symlink(),'Overlay would overwrite existing bytes')
        target.parent.mkdir(parents=True,exist_ok=True)
        with target.open('xb') as f:f.write(raw_payload(package,row));f.flush();os.fsync(f.fileno())
        require(sha(target.read_bytes())==row['sha256'],'Overlay readback differs')
    receipt={'status':'EXACT_OVERLAY_MATERIALIZED','manifest_sha256':sha(raw),'files':len(paths),
             'base_manifest_sha256':m['base_manifest_sha256'],'solver_started':False,'lean_started':False}
    with (args.root/'direct_overlay_receipt.json').open('x') as f:json.dump(receipt,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
    print(json.dumps(receipt))

if __name__=='__main__':main()
