#!/usr/bin/env python3
"""Bounded compilation-only diagnostics; never fabricates kernel acceptance."""
import datetime,hashlib,json,os,resource,subprocess,sys,time
from pathlib import Path
import verify_module as V
ROOT=Path(__file__).resolve().parent
BASE=Path('/dev/shm/p196_regular_scale_5c8c/accepted129/lean')
def run(module):
    source=V.LEAN_ROOT/(module.replace('.','/')+'.lean')
    if (BASE/(module.replace('.','/')+'.olean')).exists():
        raise RuntimeError('Refusing accepted dependency rebuild: '+module)
    parent=ROOT/'compile_only'/module.replace('.','_')
    parent.mkdir(parents=True,exist_ok=True)
    n=1
    while (parent/('attempt_%04d'%n)).exists(): n+=1
    out=parent/('attempt_%04d'%n); out.mkdir()
    receipt={'module':module,'started_utc':V.now(),'compile_succeeded':False,
      'fresh_official_replay':False,'separate_endpoint_audit':False,
      'full_repository_gate':False,'native_ledger_created_or_modified':False,
      'harness_sha256':V.sha(Path(V.__file__)),'driver_sha256':V.sha(__file__),
      'lean_binary':str(V.LEAN),'lean_binary_sha256':V.sha(V.LEAN),
      'source_path':str(source),'address_space_limit_bytes':V.AS_LIMIT,
      'wall_limit_seconds':V.STEP_LIMIT,'cpu_limit_seconds':V.STEP_LIMIT}
    def save():
        (out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    try:
        receipt['toolchain']=subprocess.check_output([str(V.LEAN),'--version'],text=True).strip()
        before=V.import_closure(module)
        receipt['before_dependency_closure']=before
        missing=[k for k,v in before.items() if k!=module and v['olean_sha256'] is None]
        if missing: raise RuntimeError('Missing object dependencies: '+repr(missing))
        receipt['source_sha256']=V.sha(source)
        (out/'source_snapshot.lean').write_bytes(source.read_bytes())
        receipt['source_rule_violations']=V.scan_source(source.read_text())
        if receipt['source_rule_violations']: raise RuntimeError('Source rules failed')
        stdout=out/'compile.stdout.log'; stderr=out/'compile.stderr.log'
        cmd=[str(V.LEAN),'-j1','-D','Elab.async=false','-o',str(source.with_suffix('.olean')),str(source)]
        env=dict(os.environ,LEAN_PATH=str(V.LEAN_ROOT),LEAN_SYSROOT=str(V.RUNTIME/'lean-4.19.0-linux'),LEAN_NUM_THREADS='1')
        receipt['command']=cmd; receipt['lean_path']=env['LEAN_PATH'];save()
        start=time.monotonic(); r0=resource.getrusage(resource.RUSAGE_CHILDREN)
        try:
            with stdout.open('w') as so,stderr.open('w') as se:
                result=subprocess.run(cmd,cwd=V.LEAN_ROOT,env=env,stdout=so,stderr=se,
                                      preexec_fn=V.limits,timeout=V.STEP_LIMIT)
            exitcode=result.returncode
        except subprocess.TimeoutExpired: exitcode='WALL_TIMEOUT_1200'
        r1=resource.getrusage(resource.RUSAGE_CHILDREN)
        receipt.update(exit_code=exitcode,wall_seconds=time.monotonic()-start,
          cpu_seconds=(r1.ru_utime+r1.ru_stime)-(r0.ru_utime+r0.ru_stime),
          maxrss_kib_cumulative_children=r1.ru_maxrss,
          stdout_sha256=V.sha(stdout),stderr_sha256=V.sha(stderr))
        after=V.import_closure(module);receipt['after_dependency_closure']=after
        changes=[]
        for name,old in before.items():
            new=after[name]
            if old['source_sha256']!=new['source_sha256']:changes.append(name+':source')
            if name!=module and old['olean_sha256']!=new['olean_sha256']:changes.append(name+':object')
        receipt['unexpected_input_changes']=changes
        receipt['compiled_olean_sha256']=V.sha(source.with_suffix('.olean')) if exitcode==0 else None
        receipt['compile_succeeded']=exitcode==0 and not changes
        if not receipt['compile_succeeded']:
            print(stdout.read_text()[-24000:]+stderr.read_text()[-24000:],flush=True)
    except Exception as exc:
        receipt['failure']=type(exc).__name__+': '+str(exc)
    receipt['finished_utc']=V.now();save()
    print(json.dumps({k:receipt.get(k) for k in ['module','compile_succeeded','source_sha256','compiled_olean_sha256','exit_code','wall_seconds','failure']}|{'receipt':str(out/'receipt.json')}),flush=True)
    return receipt['compile_succeeded']
if __name__=='__main__':
    for module in sys.argv[1:]:
        if not run(module): raise SystemExit(1)
