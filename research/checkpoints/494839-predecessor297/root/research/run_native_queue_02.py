from pathlib import Path
import hashlib,json,subprocess,sys,re,shutil,time
W=Path(__file__).resolve().parents[3]
R=W/'root_pending/checkpoint297'
old=json.loads((W/'root_pending/checkpoint295/native/phase49_three_nine_actual_first/RECEIPT.json').read_text())
assert old['status']!='RUNNING','The previous original is still active.'
prior=R/'native/low13_seven_eleven_return_first/RECEIPT.json'
age=time.time()-prior.stat().st_mtime
assert age>=1250, 'Allow the disconnected original wall limit to elapse.'
original=json.loads(prior.read_text())
assert original['status']=='RUNNING', 'Inspect newly recovered original outcome before proceeding.'
assert not Path(original['object']).exists(), 'Inspect original object before proceeding.'
recovery={'status':'ORIGINAL_OUTCOME_UNAVAILABLE_AFTER_HOST_SESSION_LOSS','original_session':22064,'original_wall_limit_seconds':1200,'elapsed_since_original_receipt_seconds':round(age,6),'original_final_logs_available':False,'accepted':False,'new_invocations':'Distinct uninvoked modules only; original025 is not replayed.'}
(prior.parent/'CONNECTION_INTERRUPTION.json').write_text(json.dumps(recovery,indent=2)+'\n')
guard=R/'research/QUEUE_02_ENTERED.json'
assert not guard.exists(),'Inspect exact original receipts; do not replay the queue.'
queue=json.loads((R/'research/NATIVE_QUEUE_02.json').read_text())
guard.write_text(json.dumps({'status':'ENTERED','modules':len(queue),'compiler_parallelism':1,'previous_original_status':old['status']},indent=2)+'\n')
driver=W/'runtime_pending/phase21_eight_zero_return/native_driver/native_compile_once_j1.py'
for item in queue:
    assert shutil.disk_usage(W).free>120_000_000, 'Preserve storage before starting another original.'
    source_root=W/item['source_root'];module=item['module']
    b=(source_root/(module.replace('.','/')+'.lean')).read_bytes()
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==item['source_git_blob']
    run=R/'native'/item['run'];assert not run.exists(),item['run']
    log=R/'research'/('driver_'+item['run']+'.txt')
    print(json.dumps({'starting':item['run'],'source':item['source_git_blob']}),flush=True)
    with log.open('x') as stream:
        subprocess.run([sys.executable,str(driver),'--source-root',str(source_root),'--module',module,
          '--sha256',hashlib.sha256(b).hexdigest(),'--run-root',str(run),
          '--objects',str(W/'root_pending/checkpoint235/native/objects')],stdout=stream,stderr=subprocess.STDOUT,check=True)
    receipt=json.loads((run/'RECEIPT.json').read_text());out=(run/'STDOUT.txt').read_text()
    audit_lines=[s for s in out.splitlines() if 'depends on axioms:' in s or 'does not depend on any axioms' in s]
    print(json.dumps({'run':item['run'],'status':receipt['status'],'elapsed':receipt.get('elapsed_seconds'),'source':item['source_git_blob'],'audits':audit_lines,'object_sha256':receipt.get('object_sha256'),'object_bytes':receipt.get('object_bytes')}),flush=True)
    if receipt['status']!='PASS':
        print(out,flush=True);sys.exit(1)
    assert all(x not in out for x in ['sorryAx','Lean.ofReduceBool','Lean.trustCompiler','Lean.trustEval'])
print(json.dumps({'status':'ALL_QUEUE_ORIGINALS_COMPLETED','count':len(queue)}),flush=True)
