#!/usr/bin/env python3
"""Collect existing original bytes and read-only full-file hashes; no native/network."""
import argparse, hashlib, json, pathlib
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def measure(p):
 size=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(size).encode()+b'\0');read=0
 with p.open('rb') as f:
  while True:
   b=f.read(1048576)
   if not b:break
   s.update(b);g.update(b);read+=len(b)
 if read!=size:raise ValueError('Concurrent size change')
 return dict(bytes=size,sha256=s.hexdigest(),git_blob=g.hexdigest(),bytes_read=read,whole_file_read=True)
def main(workspace,output):
 root=pathlib.Path(workspace);base=root/'research_cache/one_low_two_back_nine_native/attempt2';review=root/'research_cache/nine_corridor_independent'
 files={}
 def add(key,p):
  b=p.read_bytes();files[key]={**pin(b),'content':b.decode('utf-8')}
 for n in ['ACTIVATION.json','RESULT.json','ENDPOINTS.json','ImportedAudit.lean','evidence/dependency-reuse.json','evidence/compile.json','evidence/replay.json','evidence/audit.json','evidence/compile.log','evidence/replay.log','evidence/audit.log','work/P196/Direct196Nongrowth/OneLowTwoBackNineCorridor.lean','work/P196/Direct196Nongrowth/OneLowTwoBackBoundary.lean','work/P196/Foundations/LychrelDigitSums.lean']:
  add('original/'+n,base/n)
 extra={
  'source/SOURCE_INPUTS.json':review/'SOURCE_INPUTS.json',
  'source/SOURCE_REVIEW.json':review/'SOURCE_REVIEW.json',
  'execution/driver.py':root/'recovery/run_nine_corridor_native_v2.py',
  'execution/successor_gate.py':root/'original_artifacts/generic_six_original_full/r91-mirrored-boundary-six-prepare/packet/successor_gate.py',
  'execution/control.json':root/'original_artifacts/generic_six_original_full/r91-mirrored-boundary-six-prepare/packet/control.json',
  'runtime/export_receipt.json':root/'original_artifacts/actual20_r1_original_full/runtime-provenance/export_receipt.json',
  'runtime/runtime_manifest.json':root/'original_artifacts/actual20_r1_original_full/runtime-provenance/runtime_manifest.json',
  'runtime/RESTORATION.json':root/'runtime_recovery/replacement36/RESTORATION.json'}
 for k,p in extra.items():add(k,p)
 measured={}
 binaries={
  'current_object':base/'work/P196/Direct196Nongrowth/OneLowTwoBackNineCorridor.olean',
  'runtime_lean':root/'runtime_recovery/runtime36/lean4/bin/lean',
  'runtime_checker':root/'runtime_recovery/runtime36/checker/.lake/build/bin/lean4checker'}
 reuse=json.loads(files['original/evidence/dependency-reuse.json']['content'])
 for name,item in reuse['files'].items():
  binaries['old_source/'+name]=pathlib.Path(item['source']);binaries['old_copy/'+name]=base/'work'/name
 for k,p in binaries.items():measured[k]=measure(p)
 attempt1=root/'research_cache/one_low_two_back_nine_native/attempt1/work/P196/Direct196Nongrowth/OneLowTwoBackNineCorridor.olean'
 bundle={'schema':'p196-independent-nine-corridor-original-inputs-v1','origin':'Existing Root local attempt2; no original-provider acquisition',
  'files':files,'actual_whole_file_reads':measured,
  'observed_absences':{'v1_new_object':not attempt1.exists()},
  'scope':{'native_executions':0,'old_proof_executions':0,'network_requests':0,'provider_original_acquisitions':0,
           'fresh_whole_file_hash_reads':len(measured),'runtime_whole_manifest_revalidation':False},
  'qualification':'Measured hashes come from direct complete local file reads. Pure report replay validates these retained observations; it does not claim new binary reads. The collector can be rerun against the same saved originals without proof execution.'}
 b=(json.dumps(bundle,ensure_ascii=False,indent=2)+'\n').encode();pathlib.Path(output).write_bytes(b)
 print(json.dumps({'input':pin(b),'text_files':len(files),'whole_file_reads':len(measured),'object':measured['current_object']}))
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',required=True);p.add_argument('--output',required=True);a=p.parse_args();main(a.workspace,a.output)
