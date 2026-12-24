#!/usr/bin/env python3
"""Sole fixed hosted continuation: group336, then CompleteInterface3122."""
import argparse,os,signal,shutil,subprocess,sys,time
from common import *
from hosted_identity import validate_identity,verify_hosted_inputs

def capture(results,module):
 short=module.rsplit('.',1)[1];folder=results/'targets'/short;folder.mkdir(parents=True,exist_ok=True)
 canonical=(BASE/'grouped/lean'/Path(module.replace('.','/'))).with_suffix('.lean')
 retained=folder/'retention.json'
 if retained.exists() and read_json(retained)['status']=='LEAN_KERNEL_CHECKED':
  packet=read_json(retained)
  for name,pin in packet['files'].items():checked({'path':str(folder/name),**pin})
  # The first accepted packet is immutable. Record later observations separately.
  observed={}
  for path in [canonical,canonical.with_suffix('.olean'),BASE/'grouped/logs'/short/'ACCEPTED.json']:
   observed[str(path)]=info(path) if path.exists() else {'missing':True}
  save(results/'later_observations'/(short+'.json'),{'retained_acceptance':info(folder/'ACCEPTED.json'),'retained_packet_unchanged':True,'later_original_paths':observed})
  return 'LEAN_KERNEL_CHECKED'
 for suffix in ['.lean','.olean']:
  path=canonical.with_suffix(suffix)
  if path.exists():
   name=short+(suffix+'.txt' if suffix=='.lean' else suffix)
   destination=folder/name;shutil.copyfile(path,destination);assert sha(path)==sha(destination)
 logs=BASE/'grouped/logs'/short
 if logs.exists():
  for path in sorted(logs.iterdir()):
   if path.is_file() and path.suffix in ['.json','.log']:
    shutil.copyfile(path,folder/path.name);assert sha(path)==sha(folder/path.name)
 dep=BASE/'grouped/dependencies'/(short+'.json')
 if dep.exists():shutil.copyfile(dep,folder/'dependency_manifest.json')
 audit=BASE/'grouped/audits'/((('Hosted'+short) if module==LOCAL else short)+'.lean')
 if audit.exists():shutil.copyfile(audit,folder/'Audit.lean.txt')
 accepted=folder/'ACCEPTED.json';status=read_json(accepted)['status'] if accepted.exists() else 'NO_ACCEPTANCE'
 if status=='LEAN_KERNEL_CHECKED':
  a=read_json(accepted)
  assert a['module']==module and a['source_sha256']==(LOCAL_SHA if module==LOCAL else SOURCE_SHA)
  assert sha(folder/(short+'.lean.txt'))==a['source_sha256']
  assert sha(folder/(short+'.olean'))==a['object_sha256']
  assert a['endpoint_count']==(336 if module==LOCAL else 3122)
  for stage in ['compile','replay','audit']:
   receipt=folder/(stage+'.json');r=read_json(receipt)
   assert sha(receipt)==a['stage_receipts'][stage]
   assert r['status']=='PASSED' and r['returncode']==0
   assert r['source_sha256']==a['source_sha256'] and r['object_sha256']==a['object_sha256']
   assert sha(folder/(stage+'.log'))==r['log_sha256']
 save(folder/'retention.json',{'module':module,'status':status,'scope':'Only an actual complete ACCEPTED packet grants credit. Partial objects and failed/running receipts remain evidence.','files':{p.name:{'sha256':sha(p),'bytes':p.stat().st_size} for p in folder.iterdir() if p.is_file() and p.name!='retention.json'}})
 return status

def child(command,log_path,deadline):
 remaining=min(3900,deadline-time.monotonic())
 assert remaining>0,'Overall hosted controller deadline reached before next target'
 with log_path.open('w') as log:
  proc=subprocess.Popen(command,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
  try:code=proc.wait(timeout=remaining)
  except subprocess.TimeoutExpired:
   os.killpg(proc.pid,signal.SIGKILL);proc.wait()
   save(log_path.with_suffix('.interruption.json'),{'status':'INTERRUPTED_HOSTED_CONTROLLER_DEADLINE','actual_returncode':proc.returncode,'finished_unix':time.time(),'log_sha256':sha(log_path),'note':'Process group killed after deadline. Any original RUNNING stage receipt is incomplete, not accepted. No next target executes.'})
   raise RuntimeError('Target deadline exceeded; no next target will execute')
 assert code==0,'Target failed; see '+str(log_path)

def main():
 parser=argparse.ArgumentParser();parser.add_argument('--results',type=Path,required=True);args=parser.parse_args()
 results=args.results;assert (results/'execution.json').is_file()
 verify_hosted_inputs();validate_identity(results/'execution.json',LOCAL)
 assert CONTROL==COMPLETE/'hosted_preparation','Run only exact restored controls'
 assert not (BASE/'grouped/logs'/LOCAL.rsplit('.',1)[1]).exists()
 assert not (BASE/'grouped/logs'/MODULE.rsplit('.',1)[1]).exists()
 cpus=os.sched_getaffinity(0);assert cpus;os.sched_setaffinity(0,{min(cpus)})
 save(results/'execution_contract.json',{'native_targets':[LOCAL,MODULE],'target_source_sha256':SOURCE_SHA,'group_source_sha256':LOCAL_SHA,'endpoint_counts':[336,3122],'address_space_bytes':3*1024**3,'stack_bytes':64*1024**2,'stage_timeout_seconds':1200,'overall_controller_wall_seconds':7350,'workflow_gate_step_seconds':7800,'upload_reserved_minutes':15,'threads':1,'affinity':sorted(os.sched_getaffinity(0)),'dependency_recompilations':0,'dependency_replays':0})
 deadline=time.monotonic()+7350
 statuses={};failure=None
 try:
  child([sys.executable,'-B',str(CONTROL/'run_group.py'),'--execution-file',str(results/'execution.json')],results/'group_driver.log',deadline)
  statuses[LOCAL]=capture(results,LOCAL);assert statuses[LOCAL]=='LEAN_KERNEL_CHECKED'
  a=read_json(BASE/'grouped/logs'/LOCAL.rsplit('.',1)[1]/'ACCEPTED.json')
  assert a['module']==LOCAL and a['source_sha256']==LOCAL_SHA and a['endpoint_count']==336
  assert a['execution_backend']=='github_actions_isolated' and a['hosted_execution']==validate_identity(results/'execution.json',LOCAL)
  # First result is retained before second driver rechecks its exact accepted packet.
  child([sys.executable,'-B',str(COMPLETE/'run_gate_hosted.py'),'--execution-file',str(results/'execution.json')],results/'interface_driver.log',deadline)
  statuses[MODULE]=capture(results,MODULE);assert statuses[MODULE]=='LEAN_KERNEL_CHECKED'
 except BaseException as error:
  failure={'type':type(error).__name__,'detail':str(error)};raise
 finally:
  for module in [LOCAL,MODULE]:statuses[module]=capture(results,module)
  save(results/'pipeline_result.json',{'status':'BOTH_EXACT_TARGETS_ACCEPTED' if failure is None else 'STOPPED_WITH_ACTUAL_EVIDENCE','targets':statuses,'failure':failure,'group_result_retained_before_interface':statuses.get(LOCAL)=='LEAN_KERNEL_CHECKED','p196_verdict':False,'new_target_scope':[LOCAL,MODULE]})
if __name__=='__main__':main()
