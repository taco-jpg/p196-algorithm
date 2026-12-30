from pathlib import Path
import ast, hashlib, json, os
R=Path('/workspace/scratch/494839441414')
B=R/'runtime_pending/actual_continuation/return_six_small_seventh_algebra_repair'
P=R/'runtime_pending/actual_continuation/prepare_return_six_small_seventh_algebra_repair_once.py'
F=B/'run_local_return_six_small_seventh_algebra_repair_once.py'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def dump(p,v):
 b=(json.dumps(v,indent=2)+'\n').encode()
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
assert not (B/'local_return_six_small_seventh_algebra_repair_attempt01').exists()
old=F.read_text();prep=P.read_text();old_inverse=json.loads((B/'RUNNER_INVERSE.json').read_bytes())
edits=[('["dependency_order"][:-2]','["dependency_order"][:-1]'),('"source_history":"UNCHANGED_SOURCE_FIRST_INVOCATION_PENDING"','"source_history":"CHANGED_SOURCE_FIRST_INVOCATION_PENDING"')]
new=old
for a,b in edits:assert new.count(a)==1;new=new.replace(a,b)
back=new
for a,b in reversed(edits):assert back.count(b)==1;back=back.replace(b,a)
assert back==old
needle="('len(passed)==2','len(passed)==1')]"
replacement="('len(passed)==2','len(passed)==1'),"+','.join(repr((a,b)) for a,b in edits)+']'
assert prep.count(needle)==1
newprep=prep.replace(needle,replacement)
assert newprep.replace(replacement,needle)==prep
ast.parse(new);ast.parse(newprep)
baseline=(R/'runtime_pending/actual_continuation/return_six_small_tail/run_local_return_six_small_tail_once.py').read_text()
all_edits=old_inverse['edits']+[{'before':a,'after':b} for a,b in edits]
rebuilt=baseline
for e in all_edits:assert e['before'] in rebuilt;rebuilt=rebuilt.replace(e['before'],e['after'])
assert rebuilt==new
reverse=new
for e in reversed(all_edits):reverse=reverse.replace(e['after'],e['before'])
assert reverse==baseline
record={'schema':'p196-single-subject-runner-finalization-v1','status':'PRE_NATIVE_ONLY','subject_source':'4744170ca75faa040bba4a265b0bd47ebbbe5b89','runner_before':pin(old.encode()),'runner_after':pin(new.encode()),'runner_before_text':old,'runner_after_text':new,'preparer_before':pin(prep.encode()),'preparer_after':pin(newprep.encode()),'preparer_before_text':prep,'preparer_after_text':newprep,'prior_runner_inverse':old_inverse,'exact_edits':[{'before':a,'after':b} for a,b in edits],'source_edits':0,'compiler_invocations':0,'attempt_directory_absent':True}
receipt=dump(B/'RUNNER_FINALIZATION.json',record)
inverse={'before':pin(baseline.encode()),'after':pin(new.encode()),'edits':all_edits,'finalization':receipt}
for p,b in [(F,new.encode()),(P,newprep.encode()),(B/'RUNNER_INVERSE.json',(json.dumps(inverse,indent=2)+'\n').encode())]:
 tmp=p.with_name(p.name+'.finalizing')
 with tmp.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 os.replace(tmp,p);assert p.read_bytes()==b
print(json.dumps({'status':'FINALIZED_BEFORE_FIRST_INVOCATION','runner':pin(new.encode()),'preparer':pin(newprep.encode()),'receipt':receipt}))
