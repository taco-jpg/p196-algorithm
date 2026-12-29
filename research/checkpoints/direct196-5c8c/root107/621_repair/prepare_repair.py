from pathlib import Path
import hashlib, json, re

L=Path('/workspace/library-files')
old=L/'p196-root105-six-two-one-peer-repair-5c8c105226cc'
out=Path(__file__).parent
source=old/'BSixTwoOneObstruction.lean'
s=source.read_text()
assert hashlib.sha256(s.encode()).hexdigest()=='3c7a346cd381e614290371b35cc5771240a5eb9c9f096697306e5b936bf6661c'
before=s
a='''  have q2 : q 2=9*z := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have emission := oldGrowingEmission'''
b='''  have q2 : q 2=9*z := congrArg (fun xs : List Nat => xs.getD 2 0) source
  change carry q (R-2)=z at far2
  change carry q (R-3)=f at far3
  have emission := oldGrowingEmission'''
assert s.count(a)==1
s=s.replace(a,b)
a='''      have collision : carry q 3=1 := by simpa only [R6,Nat.reduceSub] using far3
      omega'''
b='''      have collision : carry q 3=1 := by simpa only [R6,Nat.reduceSub] using far3
      change carry q 3=0 at low3
      omega'''
assert s.count(a)==1
s=s.replace(a,b)
headers=lambda x: re.findall(r'^theorem\s+.*?:= by',x,re.M|re.S)
def publics(x):
    return [m.group(0) for m in re.finditer(r'^theorem\s+\w+.*?:= by',x,re.M|re.S)]
assert len(publics(s))==4 and publics(s)==publics(before)
assert not re.search(r'\b(sorry|admit|axiom)\b',re.sub(r'/\-.*?\-/','',s,flags=re.S))
(out/source.name).write_text(s)
audit=old/'BSixTwoOneObstruction.full4.audit.lean'
(out/audit.name).write_bytes(audit.read_bytes())
def pin(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
record={
 'schema':'p196.actual-native-diagnostic-repair.v1',
 'status':'SOURCE_ONLY_NATIVE_RETRY_PENDING',
 'failed_native_session':68294,
 'failed_action':'strict-build',
 'failed_action_seconds':18.81476020899936,
 'old_source':pin(before.encode()),'new_source':pin(s.encode()),
 'audit':pin(audit.read_bytes()),'public_headers_unchanged':True,
 'source_delta_bytes':len(s.encode())-len(before.encode()),
 'changes':[
  {'diagnostic_line':97,'change':'Expose q as the actual column sum in the two inherited far carry equalities before simp-only normalization. Same inherited z/f and same actual source remain.'},
  {'diagnostic_line':175,'change':'Normalize the inverse low carry at index2+1 to carry q3=0 before comparing the physical width-six far carry q3=1.'}],
 'no_mathematical_hypothesis_change':True,'accepted_supplier_replays':0,
 'original_interrupted_60305_status':'UNKNOWN_ABANDONED_AFTER_HOST_LOSS',
 'failure_directory':'/workspace/library-files/p196-research-scratch-5c8c105226cc/root107-six-two-one-ram-native-retry-v2/stage/attempts/BSixTwoOneObstruction/attempt01',
 'native_acceptance':False}
(out/'repair_record.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
