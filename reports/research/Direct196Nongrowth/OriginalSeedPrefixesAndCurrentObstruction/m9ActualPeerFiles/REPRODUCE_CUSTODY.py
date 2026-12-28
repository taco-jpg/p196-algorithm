from pathlib import Path
import base64,hashlib,json,sys,zlib
def ident(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def dec(m):
 return zlib.decompress(base64.b64decode(m['body'],validate=True)) if m.get('encoding')=='zlib+base64' else m['body'].encode()
C=json.loads(Path(sys.argv[1]).read_bytes());raw={}
for n,m in C['members'].items():
 b=dec(m);assert ident(b)==m['identity'];raw[n]=b
N=json.loads(raw['inputs/ROOT_NATIVE_COMPLETE.json']);D=json.loads(raw['inputs/ROOT_DATA_COMPLETE.json']);K=json.loads(D['members']['references/COMPLETE_DISABLED_INTAKE.json']['body'])
for m in N['members'].values():assert ident(dec(m))==m['identity']
for r in N['inherited_originals']:
 q=r['recovery']
 if r['path']=='COMPLETE_DATA_PREPARATION.json':b=raw['inputs/ROOT_DATA_COMPLETE.json']
 elif q['carrier']=='64b75894e7b3368206f673852203d2531ec246f3':b=dec(D['members'][q['member']])
 else:b=dec(K['members'][q['member']])
 assert ident(b)==r['identity']
print(json.dumps(dict(status='PASS_SAVED_CUSTODY_ONLY',review_members=len(C['members']),new_originals=len(N['members']),inherited_originals=len(N['inherited_originals']),fresh_product_bytes=N['fresh_product_bytes'],checker_rerun=0,native_calls=0,gate_calls=0)))

