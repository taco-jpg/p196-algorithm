#!/usr/bin/env python3
"""One original invocation per exact project source; accepted objects are copied inputs."""
import argparse, base64, datetime, gzip, hashlib, json, os, re, signal, subprocess, sys, time, uuid
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from run_fresh_std import ident, jsonraw, exclusive, ordinary, stripped, need, limits, stop_owned, audits, now
ROOT=Path('/workspace/scratch/ffba608bf883')
SRC=ROOT/'source/ProjectIntakes359'
PROV=ROOT/'providers/local-context359'
LEAN=ROOT/'runtime/lean-4.19.0-linux/bin/lean'
VER=ROOT/'verification/Project359'
CORE=ROOT/'verification/Root357_Recovery/accepted-core958.json'
MANIFEST=ROOT/'coordination/Root359_project_manifest.json'
RESERVE=ROOT/'coordination/Root359_project_reservation_readback.json'
WALL=120.0

def closure(imports):
    raw=ordinary(CORE)
    need(ident(raw)['git_blob']=='0742e7f12651d788ca97602a7ed47d7edd6e622f','Accepted core identity changed')
    core=json.loads(raw); pairs={p['module']:p for p in core['pairs']}
    local=json.loads(ordinary(PROV/'LOCAL_SELECTED_PROOFS.json'))
    for p in local['pairs']:
        need(p['module'] not in pairs,'Local proof conflicts with accepted core')
        pairs[p['module']]=p
    local_modules={p['module'] for p in local['pairs']}
    core_origins={p['module']:p['origin'] for p in json.loads(ordinary(PROV/'CORE_CONTEXT.json'))['pairs']}
    records={}; visiting=set(); external=set()
    def visit(m):
        if not m.startswith('P196.'):
            need(m.split('.')[0] in ('Init','Std','Lean'), 'Unexpected external dependency '+m)
            external.add(m);return
        if m in records:return
        need(m not in visiting, 'Dependency cycle '+m);visiting.add(m)
        need(m in pairs, 'Unaccepted dependency '+m); p=pairs[m]
        rel=Path(*m.split('.'))
        s=ordinary(PROV/'src'/rel.with_suffix('.lean'))
        o=ordinary(PROV/'lib/lean'/rel.with_suffix('.olean'))
        si,oi=ident(s),ident(o)
        need(si['sha256']==p['source_sha256'] and oi['sha256']==p['object_sha256'], 'Accepted source/object mismatch '+m)
        imports0=[x.strip() for x in re.findall(r'(?m)^\s*import\s+([^\r\n]+)$',stripped(s.decode()))]
        need(imports0==p['imports'], 'Literal accepted import mismatch '+m)
        for d in p['imports']:visit(d)
        visiting.remove(m)
        records[m]={'module':m,'source_identity':si,'object_identity':oi,'imports':p['imports'],'provenance':'LOCAL_SELECTED_PROOF' if m in local_modules else core_origins[m]}
    for m in imports:visit(m)
    return {'core_identity':ident(raw),'pairs':[records[k] for k in sorted(records)],'external_standard_modules':sorted(external),'provider_compilations':0,'historical_receipt_qualifications_unchanged':True}

def source(e):
    rel=Path(*e['module'].split('.')).with_suffix('.lean')
    raw=ordinary(SRC/rel);need(ident(raw)==e['identity'],'Source identity mismatch')
    code=stripped(raw.decode())
    need(re.findall(r'(?m)^\s*import\s+([^\r\n]+)$',code)==e['imports'],'Exact imports mismatch')
    need(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b|skipKernelTC',code),'Forbidden source token')
    need(re.findall(r'(?m)^\s*theorem\s+([A-Za-z_][A-Za-z_0-9]*)',code)==e['theorems'],'Exact theorem mismatch')
    need(re.findall(r'(?m)^\s*(#[^\r\n]*)',code)==['#print axioms '+x for x in e['audit_directives']],'Exact audit mismatch')
    return rel,raw

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--module',required=True)
    a=ap.parse_args()
    manifest_raw=ordinary(MANIFEST);m=json.loads(manifest_raw)
    e=next(x for x in m['sources'] if x['module']==a.module)
    rel,raw=source(e);deps=closure(e['imports'])
    reservation=ordinary(RESERVE);coord=json.loads(reservation)
    need(str(coord['id'])=='8211901373' and e['identity']['git_blob'] in coord['body'],'Source reservation mismatch')
    runtime=ident(ordinary(LEAN));need(runtime['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023','Official runtime mismatch')
    for root in [SRC,PROV/'lib/lean']:
        for name in ['Std','Std.olean','Init','Init.olean','Lean','Lean.olean']:
            need(not(root/name).exists(),'Unexpected standard-library shadow '+str(root/name))
    intents=VER/'intents';intents.mkdir(parents=True,exist_ok=True)
    run=VER/('runs/'+datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')+'-'+e['identity']['git_blob'][:8]+'-'+uuid.uuid4().hex[:8])
    run.mkdir(parents=True,exist_ok=False)
    obj=run/'objects'/rel.with_suffix('.olean');obj.parent.mkdir(parents=True)
    copied=[]
    for p in deps['pairs']:
        pr=Path(*p['module'].split('.')).with_suffix('.olean')
        target=run/'objects'/pr;target.parent.mkdir(parents=True,exist_ok=True)
        data=ordinary(PROV/'lib/lean'/pr);need(ident(data)==p['object_identity'],'Provider changed before copy')
        exclusive(target,data);need(ident(ordinary(target))==p['object_identity'],'Copied provider mismatch')
        copied.append({'module':p['module'],'identity':p['object_identity']})
    retry_basis=None;intent_suffix='';invocation_number=1
    argv=[str(LEAN),'-j1','-o',str(obj),str(rel)]
    intent={'schema':'FFBA_ROOT359_PROJECT_ONCE_INTENT_V1','source':e,'time':now(),'argv':argv,'cwd':str(SRC),'attempt_dir':str(run),'manifest_identity':ident(manifest_raw),'reservation_identity':ident(reservation),'verified_import_closure':deps,'runtime_identity':runtime,'controller_identity':ident(ordinary(Path(__file__).absolute())),'limits':{'address_bytes':2147483648,'cpu_seconds':120,'wall_seconds':WALL,'lean_jobs':1},'invocation_number_for_exact_source':invocation_number,'maximum_invocations_for_this_context':1,'context_recovery':retry_basis,'accepted_provider_copies':copied,'accepted_provider_replay':False}
    exclusive(intents/(e['identity']['git_blob']+intent_suffix+'.json'),jsonraw(intent))
    for name,data in [('intent.json',jsonraw(intent)),('source.lean',raw),('manifest.json',manifest_raw),('reservation.json',reservation),('controller.py',ordinary(Path(__file__).absolute()))]:exclusive(run/name,data)
    env=os.environ.copy()
    for k in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LD_PRELOAD','LD_LIBRARY_PATH']:env.pop(k,None)
    env['LEAN_PATH']=str(run/'objects')
    started=now();clock=time.monotonic();child=None;rc=None;timed=False;termination=None;exc=None
    print(json.dumps({'status':'LAUNCHING','module':a.module,'source':e['identity']['git_blob'],'project_dependencies':len(deps['pairs']),'run':str(run)}),flush=True)
    with (run/'stdout.log').open('xb') as out,(run/'stderr.log').open('xb') as err:
        try:
            child=subprocess.Popen(argv,cwd=SRC,env=env,stdin=subprocess.DEVNULL,stdout=out,stderr=err,shell=False,close_fds=True,start_new_session=True,preexec_fn=limits)
            exclusive(run/'process.json',jsonraw({'pid':child.pid,'started_at':started,'LEAN_PATH':env['LEAN_PATH']}))
            try:rc=child.wait(timeout=max(0,WALL-(time.monotonic()-clock)))
            except subprocess.TimeoutExpired:timed=True;termination=stop_owned(child);rc=child.returncode
        except BaseException as x:
            exc={'type':type(x).__name__,'message':str(x)}
            if child is not None:termination=stop_owned(child);rc=child.returncode
        finally:
            if child is not None and child.poll() is None:termination=stop_owned(child);rc=child.returncode
            out.flush();err.flush();os.fsync(out.fileno());os.fsync(err.fileno())
    elapsed=time.monotonic()-clock
    stdout=ordinary(run/'stdout.log');stderr=ordinary(run/'stderr.log')
    audit=audits(stdout,stderr,e['audits']);oid=ident(ordinary(obj)) if obj.exists() else None
    after=ident(ordinary(SRC/rel));deps_after=closure(e['imports'])
    passed=rc==0 and child is not None and not timed and exc is None and oid is not None and oid['bytes']>0 and audit['passed'] and after==e['identity'] and deps_after==deps
    result={'schema':'FFBA_ROOT359_PROJECT_ONCE_RESULT_V1','status':'PASS_COMPILE_AND_NAMED_AXIOM_AUDIT' if passed else 'FAILED_ORIGINAL_SOURCE','module':a.module,'source_identity':e['identity'],'source_identity_after':after,'started_at':started,'finished_at':now(),'elapsed_seconds':elapsed,'exit_code':rc,'wall_timeout':timed,'termination':termination,'exception':exc,'process_created':child is not None,'pid':child.pid if child else None,'invocations':1,'stdout':stdout.decode(),'stderr':stderr.decode(),'stdout_identity':ident(stdout),'stderr_identity':ident(stderr),'axiom_audit':audit,'object_path':str(obj),'object_identity':oid,'dependencies_unchanged':deps_after==deps,'runtime_identity':runtime,'accepted_core_promotion':False,'accepted_provider_compilation_or_replay':False,'official_object_checker_invoked':False}
    result['invocation_number_for_exact_source']=invocation_number
    result['context_recovery']=retry_basis
    exclusive(run/'result.json',jsonraw(result));exclusive(intents/(e['identity']['git_blob']+intent_suffix+'.result.json'),jsonraw(result))
    receipt={'schema':'FFBA_ROOT359_RESTORABLE_PROJECT_ORIGINAL_V1','intent':intent,'result':result,'exact_source_utf8':raw.decode(),'exact_controller_utf8':ordinary(Path(__file__).absolute()).decode(),'exact_manifest_utf8':manifest_raw.decode(),'exact_reservation_utf8':reservation.decode()}
    if oid:receipt['object_gzip_base64']=base64.b64encode(gzip.compress(ordinary(obj),mtime=0)).decode()
    exclusive(run/'RESTORABLE_RECEIPT.json',jsonraw(receipt))
    if passed:
        target=PROV/'lib/lean'/rel.with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);exclusive(target,ordinary(obj))
        target_source=PROV/'src'/rel;target_source.parent.mkdir(parents=True,exist_ok=True);exclusive(target_source,raw)
        registry=json.loads(ordinary(PROV/'LOCAL_SELECTED_PROOFS.json'))
        need(not any(x['module']==e['module'] for x in registry['pairs']),'Local proof already registered')
        registry['pairs'].append({'module':e['module'],'source_sha256':e['identity']['sha256'],'object_sha256':oid['sha256'],'imports':e['imports'],'source_identity':e['identity'],'object_identity':oid,'receipt_identity':ident(ordinary(run/'RESTORABLE_RECEIPT.json')),'scope':'LEAN_VERIFIED_SELECTED_PROJECT_PROOF'})
        temp=PROV/('LOCAL_SELECTED_PROOFS.'+uuid.uuid4().hex+'.json');exclusive(temp,jsonraw(registry));os.replace(temp,PROV/'LOCAL_SELECTED_PROOFS.json')
    print(json.dumps({'status':result['status'],'module':a.module,'exit_code':rc,'elapsed_seconds':elapsed,'object':oid,'audit':audit,'receipt':str(run/'RESTORABLE_RECEIPT.json'),'receipt_identity':ident(ordinary(run/'RESTORABLE_RECEIPT.json'))}),flush=True)
    if not passed:print(stdout.decode()+stderr.decode(),flush=True)
    return 0 if passed else 1

def interrupted(signum,frame):raise RuntimeError('Owned controller interrupted '+str(signum))
if __name__=='__main__':
    signal.signal(signal.SIGTERM,interrupted);signal.signal(signal.SIGINT,interrupted)
    raise SystemExit(main())
