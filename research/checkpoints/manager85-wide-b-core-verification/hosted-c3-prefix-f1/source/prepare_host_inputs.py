#!/usr/bin/env python3
"""Prepare exact83 current-host DATA inputs from completed original95 recovery and the pinned six ZIP."""
import argparse,hashlib,importlib.util,json,os,stat,sys,time,zipfile
from io import BytesIO
from pathlib import Path
sys.dont_write_bytecode=True
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ('packet','data-output','delta6-zip','destination'):
        ap.add_argument('--'+n,type=Path,required=True)
    for n in ('expected-manifest','expected-controller'):
        ap.add_argument('--'+n,required=True)
    a=ap.parse_args()
    for k,v in vars(a).items():
        if isinstance(v,Path):setattr(a,k,Path(os.path.abspath(v)))
    raw=(a.packet/'gate.py').read_bytes()
    if hashlib.sha256(raw).hexdigest()!=a.expected_controller:raise ValueError('Unreviewed controller')
    sys.path.insert(0,str(a.packet))
    spec=importlib.util.spec_from_file_location('prefix83_gate',a.packet/'gate.py')
    g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
    c=g.packet(a);d=g.host_admission
    g.need(c['activation_enabled'] is False,'Host preparation requires the inactive packet')
    g.need(not a.destination.exists() and not a.destination.is_symlink()
           and a.destination.parent.is_dir(),'Fresh owned DATA destination required')
    a.destination.mkdir()
    report={'schema':'manager181-c3-prefix83-current-host-admission-v1','status':'PREPARING',
            'started_unix_time':time.time(),'native_calls':0,'old_compilations':0,'old_replays':0,
            'new_proof_acceptance':False,'canonical_keys_created':False,'files_completed':[],
            'inputs_root':str(a.destination/'inputs'),'host_identity':d.host_identity(),
            'failure':None}
    def record(path):
        raw=g.read(path);return {'path':str(path),'bytes':len(raw),'sha256':g.sha(raw)}
    try:
        final_path=a.data_output/'final_result.json'
        final_raw=g.read(final_path);final=json.loads(final_raw)
        old_path=a.data_output/'old95_evidence/receipt.json'
        old_raw=g.read(old_path);old=json.loads(old_raw)
        g.need(final['status']=='PASS_EXACT_DATA_RECOVERY_NO_NATIVE_NO_NEW_PROOF'
               and final['Lean_checker_invocations']==0 and final['native_authorization'] is False
               and final['unchanged_gate_data_checks']['status']=='PASS_ORIGINAL_PACKET_AND_RUNTIME_READERS_ONLY'
               and final['unchanged_gate_data_checks']['native_invocations']==0,
               'Original DATA recovery has not completed')
        g.need(final['source_context']=={
            'repository':os.environ.get('GITHUB_REPOSITORY'),
            'branch':os.environ.get('GITHUB_REF_NAME'),
            'commit':os.environ.get('GITHUB_SHA'),'run_id':os.environ.get('GITHUB_RUN_ID'),
            'run_attempt':os.environ.get('GITHUB_RUN_ATTEMPT')},
            'DATA result is not from this actual hosted job')
        old_scope=old['scopes']['accepted95']
        g.need(old['status']=='COMPLETE' and old['native_calls']==0
               and old_scope['byte_complete'] is True and old_scope['present_files']==190
               and old_scope['destination']==str(a.data_output/'exact95'),
               'Original95 donor scope incomplete or not the current DATA output')
        expected_runtime={'status':'PASS_EXACT_READ_ONLY_RUNTIME','regular_file_count':1492,
            'symlink_count':12,'receipt_sha256':d.RUNTIME_SHA,'shared_runtime_writes':0}
        g.need(final['unchanged_gate_data_checks']['runtime']==expected_runtime,
               'Completed DATA runtime reader did not validate the exact original runtime')
        g.need(g.sha(g.read(a.packet/c['runtime_receipt_packet_path']))==d.RUNTIME_SHA
               and Path(d.RUNTIME_ROOT).is_dir(),'Current restored runtime or its original receipt is absent')
        zraw=g.read(a.delta6_zip)
        zspec=c['delta6_transport']
        g.need(len(zraw)==zspec['archive']['bytes'] and g.sha(zraw)==zspec['archive']['sha256'],
               'Original delta6 archive changed')
        expected={r['path']:r for r in zspec['members']}
        delta={}
        with zipfile.ZipFile(BytesIO(zraw)) as z:
            infos=z.infolist()
            g.need(len(infos)==len(expected)==25 and len({i.filename for i in infos})==25
                   and {i.filename for i in infos}==set(expected),'Original delta6 ZIP inventory changed')
            for i in infos:
                p=g.io.member(a.destination/'delta6_originals',i.filename)
                mode=i.external_attr>>16
                g.need(not i.is_dir() and not (i.flag_bits&1)
                       and (stat.S_IFMT(mode) in (0,stat.S_IFREG))
                       and i.file_size==expected[i.filename]['bytes'],
                       'Original delta6 member type or size changed')
                with z.open(i) as f:
                    body=f.read(i.file_size+1)
                g.need(len(body)==i.file_size and g.sha(body)==expected[i.filename]['sha256'],
                       'Original delta6 member digest changed')
                g.need(not p.exists(),'Refusing to overwrite original delta6 evidence')
                g.io.copy(body,p);delta[i.filename]=body
                report['files_completed'].append({'path':p.relative_to(a.destination).as_posix(),
                    'bytes':len(body),'sha256':g.sha(body),'original_crc32':i.CRC})
        old_files={r['path']:r for r in old_scope['files']}
        selected=[];overlap=0;delta_count=0
        for row in c['accepted_imports']:
            is_delta=row['module'] in d.DELTA_MODULES
            overlap+=not is_delta;delta_count+=is_delta
            for kind in ('source','object'):
                name=row[kind+'_path'];pin={'path':name,'bytes':row[kind+'_bytes'],
                                               'sha256':row[kind+'_sha256']}
                if is_delta:body=delta[name]
                else:
                    r=old_files[name]
                    g.need(r['bytes']==pin['bytes'] and r['sha256']==pin['sha256'],
                           'Original77 selected identity changed')
                    body=g.read(g.io.member(Path(old_scope['destination']),name))
                g.need(len(body)==pin['bytes'] and g.sha(body)==pin['sha256'],
                       'Selected original pair bytes differ from fixed83 metadata')
                dest=g.io.member(a.destination/'inputs',name)
                g.need(not dest.exists(),'Refusing to overwrite current83 selected pair')
                g.io.copy(body,dest);selected.append(pin)
                report['files_completed'].append({'path':dest.relative_to(a.destination).as_posix(),
                    'bytes':len(body),'sha256':g.sha(body)})
        g.need(overlap==77 and delta_count==6 and len(selected)==166,'Wrong selected83 cardinality')
        for tr in c['delta6_trace_records']:
            raw=delta[tr['path']]
            g.need(len(raw)==tr['bytes'] and g.sha(raw)==tr['sha256'],'Original delta6 trace changed')
        report.update(status='EXACT83_PAIRS_AND_DELTA6_TRACES_READY_NO_NATIVE',
            inactive_manifest_sha256=a.expected_manifest,controller_sha256=a.expected_controller,
            native_scope_sha256=c['native_scope_sha256'],original83_metadata_sha256=d.METADATA_SHA,
            accepted_input_count=83,original95_selected_count=77,delta6_selected_count=6,
            accepted_imports=c['accepted_imports'],source_object_files=sorted(selected,key=lambda r:r['path']),
            original95_root=old_scope['destination'],original_data_result=record(final_path),
            original95_receipt=record(old_path),delta6_archive=record(a.delta6_zip),
            delta6_original_traces=c['delta6_trace_records'],traces_inside_native_project=False,
            runtime_root=d.RUNTIME_ROOT,runtime_receipt_sha256=d.RUNTIME_SHA,
            runtime_validation=expected_runtime,runtime_validation_reused_from_actual_DATA=True,
            actual_hosted_run=final['source_context'],selected_targets=c['targets'])
        d.validate_receipt(report,c)
        returncode=0
    except BaseException as e:
        report.update(status='FAILED_INCOMPLETE_HOST_DATA_ADMISSION',
                      failure={'type':type(e).__name__,'message':str(e)})
        returncode=2
    report['finished_unix_time']=time.time()
    g.save(a.destination/'host-admission.json',report)
    print(json.dumps({'status':report['status'],'receipt':str(a.destination/'host-admission.json'),
        'native_calls':0,'new_proof_acceptance':False},sort_keys=True),flush=True)
    return returncode
if __name__=='__main__':sys.exit(main())
