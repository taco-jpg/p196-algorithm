#!/usr/bin/env python3
"""Independent exact physical observation; no proof, encoder, decoder, or network."""
from pathlib import Path
import hashlib,json,stat
B=Path(__file__).resolve().parent
R=Path('/dev/shm/p196_2fda_native149/recovered154-nine-profiles')
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def obs(p):
 p=Path(p);return {'path':str(p),'pin':pin(p.read_bytes()),'mode':oct(stat.S_IMODE(p.stat().st_mode)),'writable_bits':stat.S_IMODE(p.stat().st_mode)&0o222}
def main():
 c=json.loads((R/'reports/import-closure.json').read_bytes());g=json.loads((R/'attempt001/result.json').read_bytes())
 m=json.loads((R/'transport001/manifest.json').read_bytes());rows=[];checks=[]
 for row in c['rows']:
  x={'module':row['module']}
  for kind in ['source','object']:
   x[kind]=obs(row[kind+'_path']);checks.append(x[kind]['pin']==row[kind])
   if kind=='object':checks.append(x[kind]['writable_bits']==0)
  rows.append(x)
 paths={'current_source':R/'sources/P196/Actual196OneGrowthFirstHitNineProfiles.lean',
        'frozen_source':R/'attempt001/Actual196OneGrowthFirstHitNineProfiles.lean',
        'new_object':R/'attempt001/candidate.olean',
        'importable_object':R/'lib/P196/Actual196OneGrowthFirstHitNineProfiles.olean',
        'opaque_transport':R/'transport001/object.olean.gz.b64',
        'compiler':Path(c['compiler']['path']),'checker':Path(c['checker']['path'])}
 files={k:obs(p) for k,p in paths.items()}
 checks.extend([files['current_source']['pin']==files['frozen_source']['pin']==g['source'],
                files['new_object']['pin']==files['importable_object']['pin']==g['object'],
                files['new_object']['writable_bits']==files['importable_object']['writable_bits']==0,
                files['opaque_transport']['pin']==m['physical_transport'],
                files['compiler']['pin']['sha256']==c['compiler']['sha256'],
                files['checker']['pin']['sha256']==c['checker']['sha256']])
 result={'schema':'p196.orbit.nine-profiles.independent-physical-readback.v1','reviewer':'/root/orbit_route',
         'status':'PASS' if all(checks) else 'FAIL','checks':len(checks),'input_rows':rows,'files':files,
         'native':pin((R/'attempt001/result.json').read_bytes()),'object_decodes':0,'object_encodings':0,'proof_invocations':0}
 assert all(checks)
 with (B/'physical-readback.json').open('x') as f:json.dump(result,f,indent=2);f.write('\n')
 print(json.dumps({'status':result['status'],'checks':len(checks),'pin':pin((B/'physical-readback.json').read_bytes())}))
if __name__=='__main__':main()
