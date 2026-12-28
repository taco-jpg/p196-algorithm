from pathlib import Path
import hashlib,json,re,shutil
B=Path(__file__).resolve().parent
M='NormalSixteenZeroReturnRecurrence'
names=['zero_return_frame_not_standard','zero_return_frame_next_support','same_u26_nine_one_nine_zero_return_recurrence']
def fp(p):
 b=p.read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
r=json.loads((B/'LEAN_VERIFICATION.json').read_text())
assert r['status']=='RUNNING' and r['launch_attempts']==r['native_processes_started']==3
assert [x['stage'] for x in r['stages']]==['compile','official_replay','imported_audit']
assert all(x['returncode']==0 and not x['timed_out'] and x['object']==r['object'] for x in r['stages'])
assert (B/'official_replay.log').read_bytes()==b''
assert fp(B/(M+'.olean'))==r['object'] and fp(B/(M+'.lean'))==r['source'] and fp(B/(M+'Audit.lean'))==r['audit']
hist=B/'history';hist.mkdir(exist_ok=False)
shutil.copyfile(B/'LEAN_VERIFICATION.json',hist/'REPORT_BEFORE_LOG_FORMAT_CORRECTION.json')
shutil.copyfile(B/'verify_three_stages.py',hist/'DRIVER_WITH_POSITIVE_AXIOM_LIST_ONLY.py')
observations=[];all_axioms=set()
for file,namespace,prefix in [('compile.log',M,''),('imported_audit.log',M+'Audit','literal_')]:
 text=(B/file).read_text();pos=0;parsed=[]
 for n in names:
  pattern="'"+re.escape('P196.Research.'+namespace+'.'+prefix+n)+"' (?:does not depend on any axioms\\s*|depends on axioms:\\s*\\[([^\\]]*)\\]\\s*)"
  match=re.compile(pattern).match(text,pos);assert match,(file,n,text[pos:])
  axioms={x.strip() for x in (match.group(1) or '').split(',') if x.strip()}
  assert axioms<={'propext','Classical.choice','Quot.sound'}
  parsed.append(dict(endpoint=n,axioms=sorted(axioms)));all_axioms|=axioms;pos=match.end()
 assert pos==len(text) and 'sorryAx' not in text
 assert parsed[0]['axioms']==[]
 observations.append(dict(file=file,log=fp(B/file),complete_exact_three_reports=True,parsed=parsed))
history=dict(schema=1,status='PASS_SAVED_LOG_FORMAT_CORRECTION_ONLY',observed_driver_exception="AssertionError in verify_three_stages.py line 65: the existing parser required 'depends on axioms: [...]' but zero_return_frame_not_standard prints 'does not depend on any axioms'.",all_three_native_stages_previously_passed=True,source_audit_object_changed=False,original_report=fp(hist/'REPORT_BEFORE_LOG_FORMAT_CORRECTION.json'),original_driver=fp(hist/'DRIVER_WITH_POSITIVE_AXIOM_LIST_ONLY.py'),observations=observations,new_native_processes=0,old_stage_reruns=0)
(B/'SAVED_LOG_FORMAT_CORRECTION.json').write_text(json.dumps(history,indent=2)+'\n')
r['axioms']=sorted(all_axioms);r['status']='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT';r['saved_log_format_finalization']=dict(file='SAVED_LOG_FORMAT_CORRECTION.json',binding=fp(B/'SAVED_LOG_FORMAT_CORRECTION.json'),new_native_processes=0)
(B/'LEAN_VERIFICATION.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'status':r['status'],'stages':3,'existing_native_processes':3,'new_native_processes':0,'source':r['source'],'audit':r['audit'],'object':r['object']}))
