from pathlib import Path
import json,hashlib,re,shutil
root=Path(__file__).resolve().parent
history=root/'history'/'postprocess_count';history.mkdir(parents=True,exist_ok=False)
for name in ['verify_three_stages.py','LEAN_VERIFICATION.json']:
 shutil.copyfile(root/name,history/name)
(history/'OBSERVED_EXCEPTION.txt').write_text('After all three successful stage reports were saved, verify_three_stages.py line87 raised AssertionError at len(groups)==4. The inherited wrapper expected two public source theorems plus two audit prints; this current component has one source theorem and one literal audit print. No Lean stage failed in this attempt.\n')
r=json.loads((root/'LEAN_VERIFICATION.json').read_text())
assert len(r['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in r['stages'])
assert [s['stage'] for s in r['stages']]==['compile','official_replay','imported_audit']
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
for name,key in [('ThreeTwelveFutureFrame.lean','source'),('ThreeTwelveFutureFrameAudit.lean','audit'),('ThreeTwelveFutureFrame.olean','object')]:assert fp(root/name)==r[key]
for s in r['stages']:
 assert fp(root/s['log'])['sha256']==s['log_sha256'] and s['object']==r['object']
 assert fp(root/(s['stage']+'.resource.json'))==s['resource_evidence_binding']
 assert s['dependency_objects_unchanged']
for path,binding in r['dependency_objects_before'].items():assert fp(path)==binding
source_log=(root/'compile.log').read_text();audit_log=(root/'imported_audit.log').read_text()
assert "'P196.Research.ThreeTwelveFutureFrame.future_three_twelve_next_frame' depends on axioms:" in source_log
assert "'literal_future_three_twelve_next_frame' depends on axioms:" in audit_log
text=source_log+audit_log
groups=re.findall(r'depends on axioms: \[([^\]]*)\]',text)
assert len(groups)==2 and 'sorryAx' not in text
axioms=sorted({a.strip() for g in groups for a in g.split(',') if a.strip()})
assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
r['axioms']=axioms;r['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
r['data_only_postprocess_completion']={'history':'history/postprocess_count','expected_axiom_reports':2,'actual_axiom_reports':2,'additional_compile_replay_audit_processes':0,'same_object':r['object'],'source_audit_unchanged':True}
(root/'LEAN_VERIFICATION.json').write_text(json.dumps(r,indent=2)+'\n')
old=(root/'verify_three_stages.py').read_text();needle='assert len(groups)==4 and';assert old.count(needle)==1
new=old.replace(needle,'assert len(groups)==2 and')
(root/'verify_three_stages.py').write_text(new)
(root/'WRAPPER_COUNT_CORRECTION.json').write_text(json.dumps({'schema':1,'scope':'Postprocess count only, following three already completed successful native stages','before':'assert len(groups)==4 and','after':'assert len(groups)==2 and','unique_inverse':new.replace('assert len(groups)==2 and',needle)==old,'current_corrected_wrapper_executions':0,'completion_script_native_processes':0,'all_native_stage_bytes_retained':True},indent=2)+'\n')
print(json.dumps({'status':r['status'],'axioms':axioms,'stages':[(s['stage'],s['seconds']) for s in r['stages']],'additional_native_processes':0}))
