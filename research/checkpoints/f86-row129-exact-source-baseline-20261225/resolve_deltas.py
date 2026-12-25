from pathlib import Path
import hashlib,json
from inspect_bundle import delta,oid
ROOT=Path('/home/agent/f86_row128_source_equivalence_0001')
objects=ROOT/'objects'
api=json.loads((ROOT/'external_root_tree_api.json').read_text())
assert api['sha']=='ccbfbded60e1508467bcebfe152a0429cad12f0f' and api['truncated'] is False
parts=[]
for entry in sorted(api['tree'],key=lambda e:(e['path']+('/' if e['type']=='tree' else '')).encode()):
 assert '/' not in entry['path'] and '\0' not in entry['path']
 parts.append(entry['mode'].lstrip('0').encode()+b' '+entry['path'].encode()+b'\0'+bytes.fromhex(entry['sha']))
body=b''.join(parts)
assert oid('tree',body)==api['sha']
target=objects/(api['sha']+'.tree')
if target.exists():assert target.read_bytes()==body
else:target.write_bytes(body)
inventory=json.loads((ROOT/'BUNDLE_OBJECT_INVENTORY.json').read_text())
rows={r['offset']:dict(r) for r in inventory['objects']}
rounds=sorted(ROOT.glob('RESOLUTION_*.json'))
for path in rounds:
 for row in json.loads(path.read_text())['resolved']:
  rows[row['offset']].update(row)
by_oid={p.name.split('.')[0]:(p.suffix[1:],p) for p in objects.iterdir() if p.suffix in ('.blob','.tree','.commit','.tag')}
new=[];progress=True
while progress:
 progress=False
 for offset,row in rows.items():
  if 'oid' in row:continue
  base_oid=rows.get(row['base_offset'],{}).get('oid') if row['pack_type']==6 else row['base_oid']
  base=by_oid.get(base_oid)
  if base is None:continue
  kind,base_path=base
  result=delta(base_path.read_bytes(),(objects/('unresolved_'+str(offset)+'.delta')).read_bytes())
  object_oid=oid(kind,result);path=objects/(object_oid+'.'+kind)
  if path.exists():assert path.read_bytes()==result
  else:path.write_bytes(result)
  row.update(oid=object_oid,type=kind,bytes=len(result),sha256=hashlib.sha256(result).hexdigest())
  by_oid[object_oid]=(kind,path);new.append({k:row[k] for k in ('offset','oid','type','bytes','sha256')});progress=True
receipt={'schema':1,'status':'EXACT_ORIGINAL_DELTA_BASE_RESOLUTION','resolved':new,
 'remaining':[r for r in rows.values() if 'oid' not in r],
 'Lean_or_native_proof_processes':0,'provider_acquisitions':0,'ref_changes':0}
path=ROOT/('RESOLUTION_'+str(len(rounds)+1).zfill(4)+'.json')
path.write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps({'receipt':str(path),'new':new,'remaining':len(receipt['remaining'])}))
for key in ('c5cf1abc5e90ac9085854e6df32b4006763b7b8c','c77fe87cbd61107488318c1e69b6cc9dfa48ee3a'):
 path=objects/(key+'.tree')
 if not path.exists():continue
 raw=path.read_bytes();at=0;entries=[]
 while at<len(raw):
  end=raw.index(b'\0',at);mode,name=raw[at:end].split(b' ',1);sha=raw[end+1:end+21].hex()
  entries.append({'mode':mode.decode(),'name':name.decode(),'sha':sha});at=end+21
 print(json.dumps({'tree':key,'entries':entries}))
