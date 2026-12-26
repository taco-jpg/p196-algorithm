"""Inactive current90 DATA producer; requires genuine ZeroOne acceptance before host or pair access."""
import argparse,hashlib,importlib.util,json,sys
from pathlib import Path

def main():
    p=argparse.ArgumentParser()
    for name in ('packet','original89-host-admission','zeroone-directory','destination','receipt'):
        p.add_argument('--'+name,required=True,type=Path)
    for name in ('expected-manifest','expected-controller','expected-original89-host-admission'):
        p.add_argument('--'+name,required=True)
    a=p.parse_args()
    need=lambda x,m:None if x else (_ for _ in ()).throw(ValueError(m))
    read=lambda path:path.read_bytes()
    sha=lambda raw:hashlib.sha256(raw).hexdigest()
    canonical=lambda value:(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
    need(a.packet.is_absolute() and a.packet.is_dir() and not a.packet.is_symlink(),'Absolute packet required')
    gate_path=a.packet/'gate.py';raw=read(gate_path)
    need(not gate_path.is_symlink() and sha(raw)==a.expected_controller,'Exact inactive controller required')
    manifest_raw=read(a.packet/'input-manifest.json')
    need(sha(manifest_raw)==a.expected_manifest,'Exact inactive manifest required')
    need(a.destination.is_absolute() and a.receipt.is_absolute()
         and not a.destination.exists() and not a.receipt.exists(),
         'Fresh owned90 donor directory and receipt required')
    sys.path.insert(0,str(a.packet))
    spec=importlib.util.spec_from_file_location('remaining90_gate',gate_path)
    gate=importlib.util.module_from_spec(spec);spec.loader.exec_module(gate)
    c=gate.packet(a,require_bound=True)
    need(c['activation_enabled'] is False and c['accepted_input_count']==90,
         'Current90 source packet must remain inactive')
    adapter=gate.host_admission
    # gate.packet(require_bound=True) above rejects the current pending candidate.
    old_manifest,_=adapter.parent_view(a.packet,c)
    oldraw=gate.read(a.original89_host_admission)
    need(sha(oldraw)==a.expected_original89_host_admission,'Exact original89 host receipt required')
    old=json.loads(oldraw);adapter.parent.validate_receipt(old,old_manifest)
    adapter.zeroone_custody(c)
    need(c['accepted_imports'][:89]==old['accepted_imports'],
         'Original89 pairs changed before the one-pair extension')
    source89=Path(old['inputs_root']);source1=a.zeroone_directory
    need(source1.is_absolute() and source1.is_dir() and not source1.is_symlink(),
         'Exact already-materialized original ZeroOne pair directory required')
    a.destination.mkdir(parents=True,exist_ok=False)
    copied=[]
    for i,row in enumerate(c['accepted_imports']):
        donor=source89 if i<89 else source1
        for kind in ('source','object'):
            rel=row[kind+'_path'];raw=gate.read(gate.io.member(donor,rel))
            need(len(raw)==row[kind+'_bytes'] and sha(raw)==row[kind+'_sha256'],
                 'Original90 pair differs: '+rel)
            out=gate.io.member(a.destination,rel);gate.io.copy(raw,out)
            after=gate.read(out)
            need(after==raw,'Copied original pair readback differs: '+rel)
            copied.append({'path':rel,'bytes':len(after),'sha256':sha(after)})
    need(sorted(copied,key=lambda r:r['path'])==adapter.pair_inventory(c['accepted_imports']),
         'Exactly90 distinct original pairs required')
    h={'schema':adapter.HOST_SCHEMA,'status':adapter.HOST_STATUS,
       'native_calls':0,'old_compilations':0,'old_replays':0,
       'zeroone_native_rebuilds':0,'zeroone_native_replays':0,
       'new_proof_acceptance':False,'canonical_keys_created':False,
       'inactive_manifest_sha256':a.expected_manifest,'controller_sha256':a.expected_controller,
       'native_scope_sha256':c['native_scope_sha256'],'accepted_imports':c['accepted_imports'],
       'accepted_input_count':90,'host_identity':adapter.host_identity(),
       'actual_hosted_run':old['actual_hosted_run'],'inputs_root':str(a.destination),
       'source_object_files':sorted(copied,key=lambda r:r['path']),
       'original89_host_admission':{'path':str(a.original89_host_admission),'bytes':len(oldraw),'sha256':sha(oldraw)},
       'original89_manifest_sha256':adapter.BASE89_SHA,
       'original89_rows_sha256':adapter.ORIGINAL89_ROWS_SHA,
       'original89_selected_count':89,'zeroone_selected_count':1,
       'zeroone_original_custody_sha256':adapter.ZEROONE_CUSTODY_SHA,
       'zeroone_acceptance_binding_sha256':sha(adapter.canonical(c['accepted_zeroone'])),
       'zeroone_directory':str(source1),
       'runtime_root':old['runtime_root'],'runtime_receipt_sha256':old['runtime_receipt_sha256'],
       'runtime_validation':old['runtime_validation'],'selected_targets':c['targets'],
       'delta6_original_traces':old['delta6_original_traces'],'traces_inside_native_project':False}
    adapter.validate_receipt(h,c,packet=a.packet)
    a.receipt.parent.mkdir(parents=True,exist_ok=True)
    gate.io.copy(canonical(h),a.receipt)
    need(gate.read(a.receipt)==canonical(h),'Actual90 receipt literal readback differs')
    print(json.dumps({'status':h['status'],'receipt':str(a.receipt),'bytes':a.receipt.stat().st_size,
                      'sha256':sha(gate.read(a.receipt)),'native_calls':0,
                      'original89_pairs':89,'original_zeroone_pairs':1,'new_proof_acceptance':False},sort_keys=True))

if __name__=='__main__':main()
