#!/usr/bin/env python3
"""Compile and officially verify only the new quotient module."""
import contextlib, fcntl, json, os, subprocess, sys, time
from pathlib import Path
from common import ROOT, OWN, BASE, PACKAGE, need, plan, sha, write_new, record, load_module, protected_snapshot, assert_snapshot
def main():
    value,dispatch=plan()
    need(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1','First hosted attempt only')
    need(not os.environ.get('GH_TOKEN') and not os.environ.get('GITHUB_TOKEN'),'No artifact credential in proof stage')
    target=value['targets'][0]
    lock=(OWN/'proof_queue.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    stage=OWN/'hosted_quotient_stage';stage.mkdir(parents=True,exist_ok=False)
    receipt=stage/'receipt.json'
    state={'schema':'p196-new-quotient-hosted-stage-v1','status':'RUNNING','module':target['module'],
        'started_unix':time.time(),'plan_sha256':dispatch['plan_sha256'],
        'old_dependency_compiles':0,'old_official_replays':0,'new_project_compiles':0,'new_official_replays':0}
    record(receipt,state)
    try:
        before=protected_snapshot(value)
        bootstrap=json.loads((OWN/'quotient_bootstrap_receipt.json').read_text())
        need(bootstrap['status']=='PASS_EXACT27_ACCEPTED_IMPORTS','Completed bootstrap required')
        toolchain=ROOT/'toolchains/lean-4.19.0-linux'
        checker=Path(bootstrap['runtime_ready']['checker'])
        need(sha(toolchain/'bin/lean')==value['runtime']['lean_sha256'] and
             sha(checker)==value['runtime']['checker_sha256'],'Original runtime differs')
        os.environ['LEAN_SYSROOT']=str(toolchain)
        os.environ['LD_LIBRARY_PATH']=str(toolchain/'lib/lean')+os.pathsep+str(toolchain/'lib')
        os.environ['LEAN_PATH']=str(BASE);os.environ['LEAN_NUM_THREADS']='1'
        stem=BASE/Path(*target['module'].split('.'))
        need(sha(stem.with_suffix('.lean'))==target['source_sha256'] and not stem.with_suffix('.olean').exists(),
             'New quotient source or object boundary')
        need(not (OWN/'compile_history/quotient_hosted').exists() and
             not (OWN/'compile_staging/quotient_hosted').exists(),'Existing hosted compile may not be repeated')
        need(sha(OWN/'compile_quotient_module.py')==value['files']['compile_quotient_module.py']['sha256'],
             'Original compile helper differs')
        with (stage/'compile_driver.log').open('w') as log:
            rc=subprocess.run([sys.executable,'-E',str(OWN/'compile_quotient_module.py'),target['module'],
                '--group','quotient_hosted','--seconds','1200','--stack-kib','262144'],
                stdout=log,stderr=subprocess.STDOUT,timeout=1260).returncode
        state['new_project_compiles']=1;record(receipt,state)
        need(rc==0,'Original compile driver failed; preserve its result')
        compile_path=OWN/'compile_history/quotient_hosted/attempt_0001/receipt.json'
        c=json.loads(compile_path.read_text())
        need(c['status']=='COMPILER_SUCCESS' and c['returncode']==0 and
             c['source_sha256']==target['source_sha256'] and c['official_replay'] is False and
             c['old_import_build'] is False and sha(stem.with_suffix('.olean'))==c['object_sha256'] and
             sha(compile_path.parent/'compiler.log')==c['compiler_log_sha256'],'Compiler result incomplete')
        expected_object=c['object_sha256'];assert_snapshot(before)
        helper=load_module('quotient_original_replay',PACKAGE/'replay_owned_module.py',
                           value['files']['replay_owned_module.py']['sha256'])
        helper.D=OWN/'quotient_official_verification';helper.B=BASE;helper.T=toolchain;helper.C=checker
        short=target['module'].split('.')[-1]
        helper.TARGETS={short:(target['endpoint_space'],target['endpoint_suffixes'],
                              target['source_sha256'],expected_object)}
        hist=helper.D/'transport_kernel_verification'/short
        need(not hist.exists(),'Existing official attempt may not be repeated')
        sys.argv=[str(PACKAGE/'replay_owned_module.py'),short]
        with (stage/'replay_driver.log').open('w') as log,contextlib.redirect_stdout(log):
            helper.main()
        official=hist/'attempt_0001/receipt.json'
        result=json.loads(official.read_text())
        need(result['status']=='PASS' and result['module']==target['module'] and
             result['before']==result['after'] and result['endpoints']==target['endpoints'] and
             result['before'][target['module']]=={'source':target['source_sha256'],'object':expected_object} and
             [s['stage']for s in result['steps']]==['official_kernel_replay','imported_axiom_audit'] and
             all(s['returncode']==0 for s in result['steps']),'Complete original official gate required')
        for s in result['steps']:
            need(sha(official.parent/(s['stage']+'.log'))==s['log_sha256'],'Original official log differs')
        state['new_official_replays']=1;assert_snapshot(before);plan()
        need(sha(toolchain/'bin/lean')==value['runtime']['lean_sha256'] and
             sha(checker)==value['runtime']['checker_sha256'],'Runtime changed after gate')
        out=OWN/'quotient_exports';out.mkdir(exist_ok=False)
        for src,name in [(stem.with_suffix('.lean'),'source.lean'),(stem.with_suffix('.olean'),'module.olean'),
                         (compile_path,'compile_receipt.json'),(compile_path.parent/'compiler.log','compiler.log')]:
            write_new(out/name,src.read_bytes())
        for src in official.parent.iterdir():
            need(src.is_file(),'Unexpected official output entry')
            write_new(out/'official'/src.name,src.read_bytes())
        state.update(status='PASS_NEW_QUOTIENT_MODULE_SEVEN_ENDPOINTS',ended_unix=time.time(),
            source_sha256=target['source_sha256'],object_sha256=expected_object,
            compile_receipt_sha256=sha(compile_path),official_receipt_sha256=sha(official),
            endpoints=target['endpoints'],protected_imports_unchanged=True,ledger_writes=0)
        record(receipt,state)
        record(OWN/'quotient_verification.json',{'status':state['status'],'target':target,'stage':state,
            'official_replays':1,'axiom_audit_commands':1,'audit_endpoints':7,
            'new_hosted_project_compilations':1,'prior_local_compile':'UNKNOWN_EXECUTOR_LOSS',
            'old_dependency_compiles':0,'old_official_replays':0,'ledger_writes':0,
            'whole_repository_verification':False})
        print(json.dumps({'status':state['status'],'module':target['module'],'object_sha256':expected_object}))
    except BaseException as error:
        state.update(status='INCOMPLETE_STOP_WITHOUT_RETRY',error=repr(error),ended_unix=time.time())
        record(receipt,state)
        raise
if __name__=='__main__':main()
