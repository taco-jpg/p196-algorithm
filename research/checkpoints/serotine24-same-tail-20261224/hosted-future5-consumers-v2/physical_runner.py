#!/usr/bin/env python3
"""Host supervisor: one frozen reviewed consumer stage per invocation."""
import argparse, hashlib, importlib.util, json, os, signal, sys, time, traceback
from pathlib import Path

ROOT = Path('/workspace/scratch/ee28969dc423')
OUT = Path('/workspace/scratch/ee28969dc423/evidence/future5_controls_v2/physical')
GATE = OUT / 'gate.py'
MODULE = 'P196.NeutralNineCap.EightBulkWidthTwoPhysicalReturnExclusion'
SOURCE_SHA = '09a7c8df3494e93634afa19484933ed4679274bd1c605d99575e5113f2899262'
CONTROLLER_SHA = 'd0f383783fa5abe27c878438759a26281594a26df43b79332f4199fbd7fb482d'
INPUT_SHA = '1ab5e4899aef3005c0ddd530e78b1204a3c8c9229193e6f1f41b2f50e47cf4cd'
LIMITS = {'address_space_bytes':3221225472, 'cpu_seconds':1200, 'threads':1, 'wall_seconds':1200}
TARGET = Path('P196/NeutralNineCap/EightBulkWidthTwoPhysicalReturnExclusion')

CAPSULE = 'physical'
ENDPOINT_COUNT = 2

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
    need(value['schema']=='p196-isolated-hosted-consumer-v2', 'Hosted schema differs')
    need(value['module']==MODULE and value['source_sha256']==SOURCE_SHA, 'Target differs')
    need(value['controller_sha256']==CONTROLLER_SHA and value['input_manifest_sha256']==INPUT_SHA, 'Frozen pins differ')
    need(value['limits']==LIMITS, 'Native limits differ')
    need((value['endpoint_count'], value['input_pair_count'], value['stage_count'])==(ENDPOINT_COUNT,113,3), 'Scope differs')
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
    review=read(path.parent/(CAPSULE+'_hosted_review.json'))
    need(review.get('status')=='PASS' and review.get('native_processes_launched')==0, 'Independent hosted review pending')
    need(review.get('manifest_sha256')==sha(path), 'Hosted review is for another packet')
    need(review.get('reviewer') not in [None,'','/root/dependency_audit'], 'Independent hosted reviewer missing')
    return value


def authorization(path, manifest_path):
    value=read(path)
    need(os.environ.get('GITHUB_ACTIONS')=='true', 'Hosted native entry disabled outside GitHub Actions')
    need(value.get('status')=='AUTHORIZED_ISOLATED_HOSTED_FUTURE5' and value.get('native_run_authorized') is True, 'Hosted execution unauthorized')
    need(value.get('manifest_sha256')==sha(manifest_path), 'Authorization belongs to another packet')
    need(value.get('source_sha256')==SOURCE_SHA and value.get('controller_sha256')==CONTROLLER_SHA, 'Authorization target differs')
    need(value.get('exclusive_hosted_lane_confirmed') is True and value.get('other_native_lanes_clear') is True, 'Native lane exclusivity pending')
    need(value.get('branch_ref')==os.environ.get('GITHUB_REF') and value.get('repository')==os.environ.get('GITHUB_REPOSITORY'), 'Unexpected repository or activation ref')
    for key in ['root_review_reference','manager_review_reference','lane_exclusivity_reference','slot_receipt']:
        ref=value.get(key)
        need(isinstance(ref,str) and 0<len(ref)<=4096 and ref.isprintable(), 'Missing actual authorization reference: '+key)
    return value


def load_gate():
    need(GATE.is_file() and not GATE.is_symlink() and sha(GATE)==CONTROLLER_SHA, 'Frozen depth2 controller differs')
    spec=importlib.util.spec_from_file_location('frozen_v2_gate',GATE)
    gate=importlib.util.module_from_spec(spec); spec.loader.exec_module(gate)
    need(gate.MODULE==MODULE and gate.SOURCE_SHA==SOURCE_SHA and gate.LIMITS==LIMITS, 'Gate scope differs')
    return gate

def prepared(gate):
    plan,config,inputs=gate.prepare()
    need(config is not None and not plan['blockers'], 'Preflight blocked: '+'; '.join(plan['blockers']))
    need(plan['dependency_gate']['status']=='PASS' and plan['independent_delta_review']['status']=='PASS', 'Frozen prerequisite review not accepted')
    specs=gate.stage_specs(config)
    need([s for s,_ in specs]==['compile','replay']+['audit-group'+str(i).zfill(2) for i in range(1)], 'Stage inventory differs')
    need([len(s) for _,s in specs]==[ENDPOINT_COUNT,0,ENDPOINT_COUNT], 'Endpoint inventory differs')
    return plan,config,inputs,specs


def execute_stage(index, manifest_path, auth_path):
    check_manifest(manifest_path); auth=authorization(auth_path,manifest_path)
    need(0<=index<3, 'Invalid stage index'); gate=load_gate()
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
        result={'schema':'p196-isolated-hosted-consumer-acceptance-v2','status':'FULL_GATE_PASS','module':MODULE,
                'source_sha256':SOURCE_SHA,'controller_sha256':CONTROLLER_SHA,'object_sha256':object_sha,
                'endpoints':config['target']['endpoints'],'input_snapshot_sha256':gate.json_sha(inputs),
                'limits':LIMITS,'host_manifest_sha256':sha(manifest_path),'host_authorization_sha256':sha(auth_path),
                'github_sha':os.environ['GITHUB_SHA'],'github_run_id':os.environ['GITHUB_RUN_ID'],
                'github_run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'accepted_stage_count':3,
                'accepted_compile_stages':1,'accepted_same_object_replay_stages':1,'accepted_audit_groups':1,
                'old_proofs_rebuilt':0,'old_proofs_replayed':0,'physical_return_consumer_included':CAPSULE=='physical','forced_inlet_consumer_included':CAPSULE=='forced','v2_source_included':False,
                'receipts':{stage:{'path':str(path),'sha256':sha(path)} for stage,(path,_) in accepted.items()},
                'p196_status':'UNRESOLVED'}
        output=OUT/'hosted_full_gate_acceptance.json'
        if output.exists():
            need(read(output)==result, 'Existing hosted acceptance differs')
        else:
            gate.save(output,result)
        print(json.dumps({'status':result['status'],'receipt':str(output)}),flush=True)



def main():
    p=argparse.ArgumentParser(); p.add_argument('command',choices=['stage','assert-complete'])
    p.add_argument('--manifest',type=Path,required=True); p.add_argument('--authorization',type=Path,required=True)
    p.add_argument('--index',type=int); a=p.parse_args()
    if a.command=='stage':
        need(a.index is not None,'Stage index required'); execute_stage(a.index,a.manifest,a.authorization)
    else:
        assert_complete(a.manifest,a.authorization)

if __name__=='__main__':
    def interrupted(signum,_frame):
        raise KeyboardInterrupt('Host supervisor received signal '+str(signum))
    signal.signal(signal.SIGTERM,interrupted); signal.signal(signal.SIGHUP,interrupted)
    try:
        main()
    except BaseException as error:
        print(type(error).__name__+': '+str(error),file=sys.stderr,flush=True); traceback.print_exc(); sys.exit(2)
