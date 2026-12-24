#!/usr/bin/env python3
"""Complete two new owned gates through the existing compile and replay helpers."""
import argparse, contextlib, fcntl, json, os, shutil, subprocess, sys, time
from pathlib import Path
from common import ROOT, OWN, BASE, PACKAGE, need, plan, sha, write_new, record, load_module, protected_snapshot, assert_snapshot
def validate_pass(path, target):
    result=json.loads(path.read_text())
    need(result['status']=='PASS' and result['module']==target['module'] and
         result['before']==result['after'] and
         result['before'][target['module']]['source']==target['source_sha256'] and
         result['endpoints']==target['endpoints'] and len(result['steps'])==2 and
         all(s['returncode']==0 for s in result['steps']),'Incomplete original replay/audit')
    for step in result['steps']:
        need(sha(path.parent/(step['stage']+'.log'))==step['log_sha256'],'Original proof log changed')
    return result
def export_gate(phase, target, replay_path, compile_path, value):
    out=OWN/'exports'/phase;out.mkdir(parents=True,exist_ok=False)
    stem=BASE/Path(*target['module'].split('.'))
    for path,name in [(stem.with_suffix('.lean'),'source.lean'),(stem.with_suffix('.olean'),'module.olean'),
                      (compile_path,'compile_receipt.json'),(compile_path.parent/'compiler.log','compiler.log')]:
        write_new(out/name,path.read_bytes())
    for path in replay_path.parent.iterdir():
        need(path.is_file(),'Unexpected replay artifact entry')
        write_new(out/'official'/path.name,path.read_bytes())
    record(out/'module_gate.json',{'status':'PASS_NEW_MODULE_OFFICIAL_REPLAY_AND_AXIOM_AUDIT',
        'module':target['module'],'source_sha256':sha(stem.with_suffix('.lean')),
        'object_sha256':sha(stem.with_suffix('.olean')),'compile_receipt_sha256':sha(compile_path),
        'official_receipt_sha256':sha(replay_path),'endpoints':target['endpoints'],
        'runtime':value['runtime'],'accepted_dependency_replays':0,'ledger_writes':0})
def main():
    value,dispatch=plan()
    need(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1','First hosted attempt only')
    need(not os.environ.get('GH_TOKEN') and not os.environ.get('GITHUB_TOKEN'),'No artifact credentials in proof stage')
    ap=argparse.ArgumentParser();ap.add_argument('phase',choices=['generic','finite_table']);args=ap.parse_args()
    target=value['targets'][0 if args.phase=='generic' else 1]
    lock=(OWN/'proof_queue.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    stage=OWN/'hosted_stages'/args.phase;stage.mkdir(parents=True,exist_ok=False)
    receipt=stage/'receipt.json'
    state={'schema':'p196-incoming-profile-hosted-stage-v1','status':'RUNNING','phase':args.phase,
           'module':target['module'],'started_unix':time.time(),'old_dependency_compiles':0,
           'old_official_replays':0,'new_project_compiles':0,'new_official_replays':0,
           'plan_sha256':dispatch['plan_sha256']}
    record(receipt,state)
    try:
        before=protected_snapshot(value)
        bootstrap=json.loads((OWN/'bootstrap_receipt.json').read_text())
        need(bootstrap['status']=='PASS_EXACT25_IMPORTS_AND_PENDING_GENERIC_OBJECT','Original bootstrap incomplete')
        toolchain=ROOT/'toolchains/lean-4.19.0-linux'
        checker=Path(bootstrap['runtime_ready']['checker'])
        need(sha(toolchain/'bin/lean')==value['runtime']['lean_sha256'] and
             sha(checker)==value['runtime']['checker_sha256'],'Original runtime differs')
        os.environ['LEAN_SYSROOT']=str(toolchain)
        os.environ['LD_LIBRARY_PATH']=str(toolchain/'lib/lean')+os.pathsep+str(toolchain/'lib')
        os.environ['LEAN_PATH']=str(BASE)
        os.environ['LEAN_NUM_THREADS']='1'
        generic=value['targets'][0]
        gp=BASE/Path(*generic['module'].split('.'))
        need(sha(gp.with_suffix('.lean'))==generic['source_sha256'] and
             sha(gp.with_suffix('.olean'))==generic['compiled_object']['object_sha256'],'Generic source/object differs')
        generic_before={str(gp.with_suffix('.lean')):sha(gp.with_suffix('.lean')),
                        str(gp.with_suffix('.olean')):sha(gp.with_suffix('.olean'))}
        if args.phase=='generic':
            compile_path=OWN/'compile_history/generic/attempt_0001/receipt.json'
            expected_object=generic['compiled_object']['object_sha256']
        else:
            previous=OWN/'hosted_stages/generic/receipt.json'
            old=json.loads(previous.read_text())
            need(old['status']=='PASS_NEW_OWNED_STAGE','Generic gate must already be complete')
            generic_gate=OWN/'official_verification/transport_kernel_verification/IncomingProfileNormalization/attempt_0001/receipt.json'
            validate_pass(generic_gate,generic)
            need(sha(generic_gate)==old['official_receipt_sha256'],'Generic completed receipt differs')
            tp=BASE/Path(*target['module'].split('.'))
            need(not tp.with_suffix('.olean').exists() and
                 not (OWN/'compile_history/finite_table/attempt_0002').exists() and
                 not (OWN/'compile_staging/finite_table/attempt_0002').exists(),'No successful or partial second compile may be repeated')
            need(sha(OWN/'compile_new_module.py')==value['files']['compile_new_module.py']['sha256'],'Original compiler helper differs')
            with (stage/'compile_driver.log').open('w') as log:
                rc=subprocess.run([sys.executable,'-E',str(OWN/'compile_new_module.py'),target['module'],
                     '--group','finite_table','--seconds','1200','--stack-kib','262144'],
                     stdout=log,stderr=subprocess.STDOUT,timeout=1260).returncode
            state['new_project_compiles']=1;record(receipt,state)
            need(rc==0,'Original compile driver failed; preserve its receipt')
            compile_path=OWN/'compile_history/finite_table/attempt_0002/receipt.json'
            c=json.loads(compile_path.read_text())
            need(c['status']=='COMPILER_SUCCESS' and c['returncode']==0 and
                 c['source_sha256']==target['source_sha256'] and
                 c['official_replay'] is False and c['old_import_build'] is False and
                 sha(tp.with_suffix('.olean'))==c['object_sha256'] and
                 sha(compile_path.parent/'compiler.log')==c['compiler_log_sha256'],'Finite compiler result is incomplete')
            expected_object=c['object_sha256']
            assert_snapshot(before);assert_snapshot(generic_before)
        helper=load_module('incoming_profile_official_replay',PACKAGE/'replay_owned_module.py',
                           value['files']['replay_owned_module.py']['sha256'])
        helper.D=OWN/'official_verification';helper.B=BASE;helper.T=toolchain;helper.C=checker
        short=target['module'].split('.')[-1]
        helper.TARGETS={short:(target['endpoint_space'],target['endpoint_suffixes'],
                               target['source_sha256'],expected_object)}
        hist=helper.D/'transport_kernel_verification'/short
        need(not hist.exists(),'Original replay attempt already exists; stop without repeating')
        sys.argv=[str(PACKAGE/'replay_owned_module.py'),short]
        with (stage/'replay_driver.log').open('w') as log,contextlib.redirect_stdout(log):
            helper.main()
        official=hist/'attempt_0001/receipt.json'
        result=validate_pass(official,target)
        need(result['before'][target['module']]['object']==expected_object,'Replayed object differs')
        state['new_official_replays']=1
        assert_snapshot(before);assert_snapshot(generic_before)
        plan()
        need(sha(toolchain/'bin/lean')==value['runtime']['lean_sha256'] and
             sha(checker)==value['runtime']['checker_sha256'],'Runtime changed after verification')
        export_gate(args.phase,target,official,compile_path,value)
        state.update(status='PASS_NEW_OWNED_STAGE',ended_unix=time.time(),protected_imports_unchanged=True,
                     official_receipt_sha256=sha(official),compile_receipt_sha256=sha(compile_path),
                     source_sha256=target['source_sha256'],object_sha256=expected_object,endpoints=target['endpoints'])
        record(receipt,state)
        if args.phase=='finite_table':
            record(OWN/'two_module_verification.json',{'status':'PASS_TWO_NEW_MODULES_NINE_ENDPOINTS',
                'targets':value['targets'],'generic_stage':json.loads((OWN/'hosted_stages/generic/receipt.json').read_text()),
                'finite_stage':state,'official_replays':2,'axiom_audit_commands':2,'audit_endpoints':9,
                'new_project_compilations':1,'old_dependency_compiles':0,'old_official_replays':0,
                'ledger_writes':0,'whole_repository_verification':False})
        print(json.dumps({'status':state['status'],'module':target['module'],'object_sha256':expected_object}))
    except BaseException as error:
        state.update(status='INCOMPLETE_STOP_WITHOUT_RETRY',error=repr(error),ended_unix=time.time())
        record(receipt,state)
        raise
if __name__=='__main__':main()
