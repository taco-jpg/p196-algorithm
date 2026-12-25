"""Copy current83 pairs plus the checked original first pair; no native or network calls."""
import argparse,hashlib,importlib.util,json,os,sys
from pathlib import Path
sys.dont_write_bytecode=True

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('packet','original83-host-admission','first-source','first-object','destination','receipt'):
        p.add_argument('--'+name,type=Path,required=True)
    for name in ('expected-manifest','expected-controller','expected-original83-host-admission'):
        p.add_argument('--'+name,required=True)
    a=p.parse_args()
    for k,v in vars(a).items():
        if isinstance(v,Path):setattr(a,k,Path(os.path.abspath(v)))
    def need(ok,msg):
        if not ok:raise ValueError(msg)
    def sha(raw):return hashlib.sha256(raw).hexdigest()
    need(not a.destination.exists() and not a.destination.is_symlink()
         and not a.receipt.exists() and not a.receipt.is_symlink(),'Fresh DATA destination and receipt required')
    source=a.packet/'gate.py';raw=source.read_bytes()
    need(not source.is_symlink() and sha(raw)==a.expected_controller,'Unreviewed current controller')
    need(sha((a.packet/'input-manifest.json').read_bytes())==a.expected_manifest,'Unreviewed current manifest')
    spec=importlib.util.spec_from_file_location('remaining84_gate',source)
    gate=importlib.util.module_from_spec(spec);spec.loader.exec_module(gate)
    c=gate.packet(a,require_bound=True)
    need(c['activation_enabled'] is False,'Host DATA admission requires the reviewed inactive packet')
    adapter=gate.host_admission
    original=a.original83_host_admission.read_bytes()
    need(not a.original83_host_admission.is_symlink()
         and sha(original)==a.expected_original83_host_admission,'Original83 current-host receipt changed')
    old=json.loads(original)
    baseline=adapter.file_json(a.packet,c['original83_baseline_manifest_record'])
    adapter.base.validate_receipt(old,baseline)
    need(c['accepted_imports'][:83]==old['accepted_imports'],'Original83 rows changed before extension')
    adapter.checked_prefix(a.packet,c,require_bound=True)
    first=c['accepted_imports'][83];raw_first={}
    for kind,path in (('source',a.first_source),('object',a.first_object)):
        need(path.is_file() and not path.is_symlink(),'Missing regular original first '+kind)
        raw=path.read_bytes()
        need(len(raw)==first[kind+'_bytes'] and sha(raw)==first[kind+'_sha256'],
             'Original accepted first '+kind+' bytes changed')
        raw_first[kind]=raw
    a.destination.mkdir(parents=True)
    rows=c['accepted_imports'];records=[]
    for index,row in enumerate(rows):
        for kind in ('source','object'):
            raw=(raw_first[kind] if index==83 else
                 gate.read(gate.io.member(Path(old['inputs_root']),row[kind+'_path'])))
            need(len(raw)==row[kind+'_bytes'] and sha(raw)==row[kind+'_sha256'],
                 'Actual admitted source/object changed: '+row['module'])
            dest=gate.io.member(a.destination,row[kind+'_path']);gate.io.copy(raw,dest)
            actual=gate.read(dest);need(actual==raw,'New DATA destination readback differs')
            records.append({'path':row[kind+'_path'],'bytes':len(actual),'sha256':sha(actual)})
    h={'schema':'manager181-prefix84-current-host-admission-v1',
       'status':'EXACT84_ORIGINAL_PAIRS_READY_NO_NATIVE','native_calls':0,'old_compilations':0,'old_replays':0,
       'new_proof_acceptance':False,'canonical_keys_created':False,
       'inactive_manifest_sha256':a.expected_manifest,'controller_sha256':a.expected_controller,
       'native_scope_sha256':c['native_scope_sha256'],'accepted_imports':rows,'accepted_input_count':84,
       'host_identity':adapter.host_identity(),'actual_hosted_run':old['actual_hosted_run'],
       'inputs_root':str(a.destination),'source_object_files':sorted(records,key=lambda r:r['path']),
       'original83_host_admission':{'path':str(a.original83_host_admission),'bytes':len(original),
                                  'sha256':sha(original)},
       'original83_metadata_sha256':c['original83_metadata_sha256'],
       'accepted_prefix_handoff_sha256':adapter.HANDOFF_SHA,
       'checked_prefix_acceptance_sha256':c['accepted_prefix']['checked_acceptance_record']['sha256'],
       'first_original_pair':{'source':str(a.first_source),'object':str(a.first_object),
                              'source_sha256':first['source_sha256'],'object_sha256':first['object_sha256']},
       'runtime_root':old['runtime_root'],'runtime_receipt_sha256':old['runtime_receipt_sha256'],
       'runtime_validation':old['runtime_validation'],'selected_targets':c['targets'],
       'delta6_original_traces':old['delta6_original_traces'],'traces_inside_native_project':False}
    adapter.validate_receipt(h,c);gate.io.copy(adapter.canonical(h),a.receipt)
    need(a.receipt.read_bytes()==adapter.canonical(h),'Actual admission receipt readback differs')
    print(json.dumps({'status':h['status'],'receipt':str(a.receipt),'bytes':a.receipt.stat().st_size,
                      'sha256':sha(a.receipt.read_bytes()),'accepted_input_count':84,'native_calls':0},sort_keys=True),flush=True)
    return 0

if __name__=='__main__':raise SystemExit(main())
