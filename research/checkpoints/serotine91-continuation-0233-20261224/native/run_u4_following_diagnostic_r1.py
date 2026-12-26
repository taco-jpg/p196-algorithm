from pathlib import Path
import hashlib,json,os,re,resource,subprocess,time
B=Path(__file__).resolve().parent
P=B/'u4_following_diagnostic_r1';P.mkdir(exist_ok=False)
W=P/'work';W.mkdir()
prior=json.loads((B/'swapped_r_return_success/diagnostic/PREPARATION.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
module='P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFourNineFollowing'
source_raw=(B/'u4_following_r1_source/ElevenSixFourteenSwappedRFourNineFollowing.r1.lean.txt').read_bytes()
audit_raw=(B/'swapped_r_four_next/ImportedAudit.lean.txt').read_bytes()
assert hashlib.sha256(source_raw).hexdigest()=='85a3466295514697a2f1f2a9a0c8547e4ca19afface219ac345e7b32830f1c4f'
assert hashlib.sha256(audit_raw).hexdigest()=='e82ed8ed3baffd462cb7954f0d41afd9e9a15ca13128b862b04cdebe206d9fcd'
pins={};restored={}
assert len(prior['reused_imports'])==34
for name,r in prior['reused_imports'].items():
 assert name!=module
 restored[name]={'source_status':r['status'],'files':{}}
 for ext,info in r['files'].items():
  origin=Path(info['path']);assert origin.is_file(),origin
  assert origin.stat().st_size==info['bytes']and sha(origin)==info['sha256'],origin
  dest=W/(name.replace('.','/')+ext);dest.parent.mkdir(parents=True,exist_ok=True)
  dest.symlink_to(origin.resolve())
  pins[str(dest)]=info['sha256']
  restored[name]['files'][ext]={'path':str(dest),'origin':str(origin),'resolved_origin':str(origin.resolve()),'bytes':info['bytes'],'sha256':info['sha256'],'transport':'read_only_symlink'}
 for dep in r['imports']:assert dep in prior['reused_imports'],(name,dep)
source=W/(module.replace('.','/')+'.lean');source.parent.mkdir(parents=True,exist_ok=True);source.write_bytes(source_raw)
obj=source.with_suffix('.olean');assert not obj.exists()
audit=P/'ImportedAudit.lean';audit.write_bytes(audit_raw)
assert re.findall(r'^import\s+(\S+)',source_raw.decode(),re.M)==['P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun']
def verify():
 for p,h in pins.items():assert sha(Path(p))==h,p
 assert sha(source)=='85a3466295514697a2f1f2a9a0c8547e4ca19afface219ac345e7b32830f1c4f'
 assert sha(audit)=='e82ed8ed3baffd462cb7954f0d41afd9e9a15ca13128b862b04cdebe206d9fcd'
verify()
runtime=prior['runtime'];lean=Path(runtime['lean']['path']);checker=Path(runtime['checker']['path'])
assert sha(lean)==runtime['lean']['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(checker)==runtime['checker']['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
env=os.environ.copy();env.update(LEAN_PATH=str(W),LEAN_SYSROOT=str(lean.parent.parent),LEAN_NUM_THREADS='1',PATH=str(lean.parent)+os.pathsep+env.get('PATH',''))
def caps():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
prep={'status':'LOCAL_NEW_FULL1_DIAGNOSTIC_PREPARED','module':module,'original_source_owner':'7909d478aad02b15f79b18e3882adbdd68020ffc','repaired_source_owner':'PENDING_CHECKPOINT','repair_file':str(B/'u4_following_r1_source/REPAIR.json'),'source_sha256':sha(source),'audit_sha256':sha(audit),'source_bytes':len(source_raw),'audit_bytes':len(audit_raw),'reused_imports':restored,'reused_import_count':34,'input_pins':pins,'source_review_blob':'6f5749c2ebc49f3eac615a09f4e14cb1c59ea47d','source_review_checks':145,'source_review_findings':17,'runtime':runtime,'old_compilations':0,'old_replays':0,'new_targets':1,'full_endpoints':1,'new_stages':3,'canonical_acceptance_claim':False,'runtime_full_manifest_verified':False}
(P/'PREPARATION.json').write_text(json.dumps(prep,indent=2)+'\n')
result={**prep,'status':'RUNNING_NEW_FULL1_DIAGNOSTIC','records':[]}
def save():(P/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
save()
for stage,cmd in [('compile',[str(lean),'-DwarningAsError=true','-j1','-o',str(obj),str(source)]),('replay',[str(checker),'-v',module]),('audit',[str(lean),'-DwarningAsError=true','-j1',str(audit)])]:
 verify();before=sha(obj)if obj.exists()else None;log=P/(stage+'.log');assert not log.exists()
 result['active_stage']={'stage':stage,'command':cmd};save();start=time.monotonic()
 with log.open('wb')as out:
  p=subprocess.Popen(cmd,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=caps)
  try:code=p.wait(timeout=1200)
  except subprocess.TimeoutExpired:p.kill();p.wait();code=124
 verify();after=sha(obj)if obj.exists()else None
 if stage!='compile'and code==0:assert after==before
 row={'stage':stage,'command':cmd,'exit_code':code,'seconds':time.monotonic()-start,'log_bytes':log.stat().st_size,'log_sha256':sha(log),'input_object_sha256':before if stage!='compile'else None,'object_sha256':after,'object_bytes':obj.stat().st_size if obj.exists()else None,'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'threads':1}
 result['records'].append(row);result.pop('active_stage',None);save();print(json.dumps(row),flush=True)
 if code:
  result['status']='FAILED_LOCAL_DIAGNOSTIC';save();raise SystemExit(1)
result['status']='PASS_LOCAL_COMPILE_SAME_OBJECT_REPLAY_FULL1_AUDIT_CANONICAL_PENDING';result['all_reused_inputs_unchanged']=True;save()
print(result['status'],flush=True)
