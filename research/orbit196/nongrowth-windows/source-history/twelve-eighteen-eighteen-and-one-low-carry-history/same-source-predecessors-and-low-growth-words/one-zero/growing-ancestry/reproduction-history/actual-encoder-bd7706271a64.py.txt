#!/usr/bin/env python3
"""Exactly-once opaque transport of the closed R31 actual-history native object; no decoder."""
from pathlib import Path
import base64,hashlib,json
ROOT=Path('/workspace/scratch/2fda1e9ac317').resolve()
BASE=ROOT/'construction-outer-one-zero001'
OUT=BASE/'opaque-transport004'
MODULE='P196.Actual196TwoFourteenOuterOneZeroGrowingAncestry'
EXPECTED_GATE='c685101776a48127565fa12b9e3c8c06ae73bd53'
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def write_json(p,x):
 p.write_text(json.dumps(x,indent=2)+'\n')
gate_raw=(BASE/'gate013/result.json').read_bytes()
gate=json.loads(gate_raw)
assert pin(gate_raw)['blob']==EXPECTED_GATE
assert gate['status']=='PASSED' and gate['audited_public_theorems']==19
obj=BASE/'gate013/Actual196TwoFourteenOuterOneZeroGrowingAncestry.olean'
raw=obj.read_bytes()
assert pin(raw)==gate['object']
assert (BASE/'lib/P196/Actual196TwoFourteenOuterOneZeroGrowingAncestry.olean').read_bytes()==raw
assert not OUT.exists()
OUT.mkdir()
intent={'schema':'p196.native-object.opaque-encode-once-intent.v1','module':MODULE,'gate':pin(gate_raw),'source':gate['source'],'object':gate['object'],'encode_calls_authorized':1,'decode_calls_authorized':0,'owner':'/root/construction'}
with (OUT/'intent.json').open('x') as f:f.write(json.dumps(intent,indent=2)+'\n')
encoded=base64.b64encode(raw).decode('ascii')
whole=encoded.encode('ascii')
(OUT/'whole.olean.b64').write_bytes(whole)
parts=[]
for i,start in enumerate(range(0,len(whole),1500000),1):
 b=whole[start:start+1500000];p=OUT/f'part{i:02}.b64';p.write_bytes(b);p.chmod(0o444)
 parts.append({'index':i,'offset_bytes':start,'path':str(p),'pin':pin(b),'fetch':{'tool':'mcp__codex_apps__github_fetch_blob','repository_full_name':'taco-jpg/p196-algorithm','blob_sha':pin(b)['blob']}})
assert b''.join(Path(x['path']).read_bytes() for x in parts)==whole
assert pin(obj.read_bytes())==gate['object']
manifest={'schema':'p196.native-object.bounded-base64-transport.v1','owner':'/root/construction','module':MODULE,'source':gate['source'],'gate':pin(gate_raw),'raw_object':gate['object'],'encoding':'base64 UTF-8, no line breaks','encoded_whole':pin(whole),'parts':parts,'encoded_once':True,'encode_calls':1,'decode_calls':0,'proof_or_checker_reruns':0,'each_part_below_2MiB':all(x['pin']['bytes']<2097152 for x in parts),'logical_object_not_a_standalone_fetch':True,'intent':pin((OUT/'intent.json').read_bytes())}
write_json(OUT/'manifest.json',manifest)
(OUT/'manifest.json').chmod(0o444)
print(json.dumps({'manifest':pin((OUT/'manifest.json').read_bytes()),'object':gate['object'],'parts':len(parts),'encoded_bytes':len(whole),'encode_calls':1,'decode_calls':0}))
