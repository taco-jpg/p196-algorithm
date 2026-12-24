#!/usr/bin/env python3
"""Host supervisor: one reviewed native-engine stage per invocation."""
import argparse, hashlib, importlib.util, json, os, signal, sys, time, traceback
from pathlib import Path

ROOT = Path('/workspace/scratch/ee28969dc423')
OUT = ROOT / 'evidence/successor6_gate'
GATE = OUT / 'gate.py'
MODULE = 'P196.NeutralNineCap.EightBulkAcceptedSuccessorCounterexample'
SOURCE_SHA = '6912d8640614065f10e2ed6dd490d4172b972602231b46370e7eace01720c297'
CONTROLLER_SHA = 'a74f456840e3226a4335d2d49db52d322e8c0ca82d8434e168b0cd76cb9d0f35'
INPUT_SHA = '95b67916adf57c55f210c41c288306ea652dfc1f2c9e7ec090b37d1cc78109d5'
LIMITS = {'address_space_bytes':3221225472, 'cpu_seconds':1200, 'threads':1, 'wall_seconds':1200}
TARGET = Path('P196/NeutralNineCap/EightBulkAcceptedSuccessorCounterexample')

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda:f.read(1024*1024), b''):
            h.update(block)
    return h.hexdigest()

def read(path):
    return json.loads(Path(path).read_text())

def save(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as f:
        f.write((json.dumps(value, indent=2, sort_keys=True)+'\n').encode())
        f.flush(); os.fsync(f.fileno())

def check_manifest(path):
    path = Path(path).resolve(); value = read(path)
    need(value['schema']=='p196-isolated-hosted-successor-six-v1', 'Hosted schema differs')
    need(value['module']==MODULE and value['source_sha256']==SOURCE_SHA, 'Target differs')
    need(value['controller_sha256']==CONTROLLER_SHA and value['input_manifest_sha256']==INPUT_SHA, 'Frozen pins differ')
    need(value['limits']==LIMITS, 'Native limits differ')
    need((value['endpoint_count'], value['input_pair_count'], value['stage_count'])==(6,156,4), 'Scope differs')
    for item in value['host_files']:
        rel=Path(item['path'])
        need(not rel.is_absolute() and '..' not in rel.parts, 'Unsafe host-file path')
        p=path.parent/rel
        need(p.is_file() and not p.is_symlink() and sha(p)==item['sha256'], 'Host file differs: '+str(p))
    if os.environ.get('GITHUB_ACTIONS')=='true':
        workflows=Path(os.environ['GITHUB_WORKSPACE'])/'.github/workflows'
        active=workflows/value['workflow_filename']
        need(active.is_file() and not active.is_symlink() and sha(active)==sha(path.parent/'workflow.yml.txt'), 'Active workflow differs from reviewed bytes')
        need(sorted(p.name for p in workflows.iterdir() if p.is_file())==[value['workflow_filename']], 'Other workflows present in isolated activation tree')
    review=read(path.parent/'hosted_review.json')
    need(review.get('status')=='PASS' and review.get('native_processes_launched')==0, 'Independent hosted review pending')
    need(review.get('manifest_sha256')==sha(path), 'Hosted review is for another packet')
    need(review.get('reviewer') not in [None,'','/root/fullwidth_boundary'], 'Independent hosted reviewer missing')
    return value


def authorization(path, manifest_path):
    value=read(path)
    need(os.environ.get('GITHUB_ACTIONS')=='true', 'Hosted native entry disabled outside GitHub Actions')
    need(value.get('status')=='AUTHORIZED_ISOLATED_HOSTED_SUCCESSOR6' and value.get('native_run_authorized') is True, 'Hosted execution unauthorized')
    need(value.get('manifest_sha256')==sha(manifest_path), 'Authorization belongs to another packet')
    need(value.get('source_sha256')==SOURCE_SHA and value.get('controller_sha256')==CONTROLLER_SHA, 'Authorization target differs')
    need(value.get('exclusive_hosted_lane_confirmed') is True and value.get('local_native_route_authorized') is False, 'Exclusive hosted-only route not confirmed')
    need(value.get('branch_ref')==os.environ.get('GITHUB_REF') and value.get('repository')==os.environ.get('GITHUB_REPOSITORY'), 'Unexpected repository or activation ref')
    for key in ['root_review_reference','manager_review_reference','exclusive_route_reference','slot_receipt']:
        ref=value.get(key)
        need(isinstance(ref,str) and 0<len(ref)<=4096 and ref.isprintable(), 'Missing actual authorization reference: '+key)
    return value


def load_gate():
    need(GATE.is_file() and not GATE.is_symlink() and sha(GATE)==CONTROLLER_SHA, 'Reviewed repair controller differs')
    spec=importlib.util.spec_from_file_location('frozen_v2_gate',GATE)
    gate=importlib.util.module_from_spec(spec); spec.loader.exec_module(gate)
    need(gate.MODULE==MODULE and gate.SOURCE_SHA==SOURCE_SHA and gate.LIMITS==LIMITS, 'Gate scope differs')
    return gate

def prepared(gate):
    plan,config,inputs=gate.prepare()
    need(config is not None and not plan['blockers'], 'Preflight blocked: '+'; '.join(plan['blockers']))
    need(plan['bridge_gate']['status']=='PASS' and plan['independent_delta_review']['status']=='PASS', 'Frozen prerequisite review not accepted')
    specs=gate.stage_specs(config)
    need([s for s,_ in specs]==['compile','replay']+['audit-group'+str(i).zfill(2) for i in range(2)], 'Stage inventory differs')
    need([len(s) for _,s in specs]==[6,0,3,3], 'Endpoint inventory differs')
    return plan,config,inputs,specs


def execute_stage(index, manifest_path, auth_path):
    check_manifest(manifest_path); auth=authorization(auth_path,manifest_path)
    need(0<=index<4, 'Invalid stage index'); gate=load_gate()
    with gate.lock_controller():
        plan,config,inputs,specs=prepared(gate); accepted=gate.state_check(config,inputs)
        need(all(stage in accepted for stage,_ in specs[:index]), 'Earlier stage not accepted')
        slot=gate.slot_reference(auth['slot_receipt']); invocation=gate.numbered(OUT/'invocations')
        stage,symbols=specs[index]
        record={'schema':gate.SCHEMA,'status':'REQUESTED_NOT_ACCEPTED','module':MODULE,
                'controller_sha256':CONTROLLER_SHA,'slot_receipt':slot,'started_unix':time.time(),
                'prepared_sha256':gate.json_sha(plan),'receipts':[],'stage_index':index,
                'host_manifest_sha256':sha(manifest_path),'host_supervisor_sha256':sha(__file__),
                'host_authorization_sha256':sha(auth_path),'github_sha':os.environ['GITHUB_SHA'],
                'github_run_id':os.environ['GITHUB_RUN_ID'],'github_run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],
                'scope':'ONE_ORIGINAL_STAGE_NO_FULL_GATE_CLAIM'}
        gate.save(invocation/'started.json',record)
        try:
            receipt=gate.run_stage(config,stage,symbols,slot)
            record['receipts'].append(receipt)
            # Preserve the original supervisor journal and actual post-seal observation.
            progress={'schema':gate.SCHEMA,'status':'STAGE_COMPLETIONS_OBSERVED','module':MODULE,
                      'controller_sha256':CONTROLLER_SHA,'slot_receipt':slot,'observed_unix':time.time(),
                      'receipts':list(record['receipts']),
                      'stage_completions':list(config.get('_stage_completions',{}).values())}
            gate.save(invocation/('observed-stage-'+str(index).zfill(2)+'.json'),progress)
            gate.verify_success(config,Path(receipt),stage,symbols,gate.input_snapshot(config))
            record['status']='STAGE_COMPLETIONS_OBSERVED'
        except BaseException as error:
            record.update(status='BLOCKED_OR_FAILED',error=type(error).__name__+': '+str(error)); raise
        finally:
            record['stage_completions']=list(config.get('_stage_completions',{}).values())
            record['completed_unix']=time.time(); gate.save(invocation/'final.json',record)
        print(json.dumps({'status':record['status'],'stage':stage,'receipt':str(invocation/'final.json')}),flush=True)


def assert_complete(manifest_path,auth_path):
    check_manifest(manifest_path); authorization(auth_path,manifest_path); gate=load_gate()
    with gate.lock_controller():
        _,config,inputs,specs=prepared(gate); accepted=gate.state_check(config,inputs)
        need(set(accepted)=={stage for stage,_ in specs}, 'Full gate lacks an accepted stage')
        object_sha=sha(config['target']['object'])
        need(all(record['object_sha256']==object_sha for _,record in accepted.values()), 'Same-object binding differs')
        result={'schema':'p196-isolated-hosted-successor-six-acceptance-v1','status':'FULL_GATE_PASS','module':MODULE,
                'source_sha256':SOURCE_SHA,'controller_sha256':CONTROLLER_SHA,'object_sha256':object_sha,
                'endpoints':config['target']['endpoints'],'input_snapshot_sha256':gate.json_sha(inputs),
                'limits':LIMITS,'host_manifest_sha256':sha(manifest_path),'host_authorization_sha256':sha(auth_path),
                'github_sha':os.environ['GITHUB_SHA'],'github_run_id':os.environ['GITHUB_RUN_ID'],
                'github_run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'accepted_stage_count':4,
                'accepted_compile_stages':1,'accepted_same_object_replay_stages':1,'accepted_audit_groups':2,
                'old_proofs_rebuilt':0,'old_proofs_replayed':0,'successor_six_only':True, 'accepted_v2_rebuilt_or_replayed':False,
                'receipts':{stage:{'path':str(path),'sha256':sha(path)} for stage,(path,_) in accepted.items()},
                'p196_status':'UNRESOLVED'}
        output=OUT/'hosted_full_gate_acceptance.json'
        if output.exists():
            need(read(output)==result, 'Existing hosted acceptance differs')
        else:
            gate.save(output,result)
        print(json.dumps({'status':result['status'],'receipt':str(output)}),flush=True)


def collect(destination,manifest_path,auth_path):
    # No gate import/native execution. Preserve even restore or authorization failures.
    destination=Path(destination).resolve(); temporary=Path(os.environ.get('RUNNER_TEMP','/tmp')).resolve()
    need(destination.is_relative_to(temporary) and not destination.is_relative_to(ROOT), 'Unsafe artifact destination')
    destination.mkdir(parents=True,exist_ok=False); entries=[]
    def copy(source,relative):
        source,relative=Path(source),Path(relative)
        need(source.is_file() and not source.is_symlink(), 'Artifact input is not regular: '+str(source))
        need(not relative.is_absolute() and '..' not in relative.parts, 'Unsafe artifact path')
        if relative.suffix=='.lean':
            relative=relative.with_suffix('.lean.txt')
        target=destination/relative; target.parent.mkdir(parents=True,exist_ok=True); data=source.read_bytes()
        with target.open('xb') as f:
            f.write(data)
        entries.append({'original':str(source),'snapshot':str(relative),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()})
    if OUT.is_dir():
        for source in sorted(OUT.rglob('*')):
            rel=source.relative_to(OUT)
            if 'overlay' in rel.parts or '__pycache__' in rel.parts or source.name.endswith('.lock'):
                continue
            if source.is_file():
                copy(source,Path('gate')/rel)
        for extension in ['.lean','.olean']:
            source=OUT/'overlay'/TARGET.with_suffix(extension)
            if source.is_file():
                copy(source,Path('new-module')/TARGET.with_suffix(extension))
    packet=Path(manifest_path).resolve().parent
    for source in sorted(packet.rglob('*')):
        if source.is_file() and '__pycache__' not in source.parts and source.name not in ['existing-artifact-17787243031.zip']:
            copy(source,Path('hosted-packet')/source.relative_to(packet))
    logs=temporary/'p196-r24-hosted-logs'
    if logs.is_dir():
        for source in sorted(logs.glob('*.log')):
            copy(source,Path('supervisor-logs')/source.name)
    save(destination/'artifact_manifest.json',{'schema':'p196-isolated-hosted-successor-six-artifact-v1','module':MODULE,
         'source_sha256':SOURCE_SHA,'controller_sha256':CONTROLLER_SHA,'github_sha':os.environ.get('GITHUB_SHA'),
         'github_run_id':os.environ.get('GITHUB_RUN_ID'),'claim':'ACTUAL_EVIDENCE_ONLY; inspect receipts; failures remain preserved',
         'old_import_library_included':False,'runtime_included':False,'files':entries})
    print(json.dumps({'status':'COLLECTED','files':len(entries),'destination':str(destination)}),flush=True)


def main():
    p=argparse.ArgumentParser(); p.add_argument('command',choices=['stage','collect','assert-complete'])
    p.add_argument('--manifest',type=Path,required=True); p.add_argument('--authorization',type=Path,required=True)
    p.add_argument('--index',type=int); p.add_argument('--destination',type=Path); a=p.parse_args()
    if a.command=='stage':
        need(a.index is not None,'Stage index required'); execute_stage(a.index,a.manifest,a.authorization)
    elif a.command=='assert-complete':
        assert_complete(a.manifest,a.authorization)
    else:
        need(a.destination is not None,'Collection destination required'); collect(a.destination,a.manifest,a.authorization)

if __name__=='__main__':
    def interrupted(signum,_frame):
        raise KeyboardInterrupt('Host supervisor received signal '+str(signum))
    signal.signal(signal.SIGTERM,interrupted); signal.signal(signal.SIGHUP,interrupted)
    try:
        main()
    except BaseException as error:
        print(type(error).__name__+': '+str(error),file=sys.stderr,flush=True); traceback.print_exc(); sys.exit(2)
