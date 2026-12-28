#!/usr/bin/env python3
"""Read complete current identities only; no compiler, replay, network or decoder."""
from pathlib import Path
import hashlib,json,stat
B=Path(__file__).resolve().parent
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def observe(path):
 p=Path(path);return {'path':str(p),'pin':pin(p.read_bytes()),'mode':oct(stat.S_IMODE(p.stat().st_mode)),'writable_bits':stat.S_IMODE(p.stat().st_mode)&0o222}
def main():
 c=json.loads((B/'reports/import-closure.json').read_bytes())
 n=json.loads((B/'attempt002/result.json').read_bytes())
 e=json.loads((B/'reports/new-object-encoding-receipt.json').read_bytes())
 rows=[];checks=[]
 for row in c['rows']:
  d={'module':row['module']}
  for kind in ['source','object']:
   d[kind]=observe(row[kind+'_path']);checks.append(d[kind]['pin']==row[kind])
   if kind=='object':checks.append(d[kind]['writable_bits']==0)
  rows.append(d)
 files={}
 for role,path in {'source':B/'sources/P196/Actual196OneGrowthFirstHitGrowingZero.lean',
                   'frozen_source':B/'attempt002/Actual196OneGrowthFirstHitGrowingZero.lean',
                   'object':B/'attempt002/candidate.olean',
                   'importable_object':B/'lib/P196/Actual196OneGrowthFirstHitGrowingZero.olean',
                   'new_transport':B/'transports/growing-zero-object.gzip.b64',
                   'compiler':Path(c['compiler']['path']),'checker':Path(c['checker']['path'])}.items():
  files[role]=observe(path)
 checks.extend([files['source']['pin']==files['frozen_source']['pin']==n['source'],
                files['object']['pin']==files['importable_object']['pin']==n['object'],
                files['object']['writable_bits']==files['importable_object']['writable_bits']==0,
                files['new_transport']['pin']==e['physical_transport'],
                files['compiler']['pin']['sha256']==c['compiler']['sha256'],
                files['checker']['pin']['sha256']==c['checker']['sha256']])
 out={'schema':'p196.orbit.growing-zero.current-physical-readback.v1','status':'PASS' if all(checks) else 'FAIL',
      'check_count':len(checks),'input_rows':rows,'current_files':files,'native_result':pin((B/'attempt002/result.json').read_bytes()),
      'proof_invocations':0,'object_encodings':0,'object_decodes':0,'historical_raw_windows_reopened':False}
 assert all(checks)
 p=B/'reports/current-physical-readback.json'
 with p.open('x') as f:json.dump(out,f,indent=2);f.write('\n')
 print(json.dumps({'status':out['status'],'check_count':len(checks),'report':pin(p.read_bytes())}))
if __name__=='__main__':main()
