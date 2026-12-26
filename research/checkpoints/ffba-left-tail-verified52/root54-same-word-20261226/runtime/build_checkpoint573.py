#!/usr/bin/env python3
"""Data-only new-original checkpoint; no compiler, checker or upload calls."""
from pathlib import Path
import argparse, importlib.util, json, os, zipfile
B=Path('/workspace/library-files/.p196-ffba-runtime39-private')
spec=importlib.util.spec_from_file_location('archive_helpers',B/'checkpoint565_preparation/build_checkpoint.py')
h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)

def main(target):
    assert target==573
    here=B/f'checkpoint{target}_preparation';here.mkdir(exist_ok=False)
    dest=here/f'P196_Original571_{target}_Checkpoint_2026-12-23.zip'
    d=B/f'accepted{target}_original_annex'
    core=json.loads((d/f'core{target}.json').read_text())
    origins=json.loads((d/f'accepted{target}_origins.json').read_text())
    rich=json.loads((d/f'accepted{target}.json').read_text())
    assert core['accepted_count']==len(core['pairs'])==len(origins)==len(rich)==target
    new=origins[570:];index=[];failures=[];seen=set()
    for n,o,a in zip(range(571,target+1),new,rich[570:]):
        root=Path(o['root']);rp=Path(o['receipt']);r=json.loads(rp.read_text());prefix='originals/'+root.name
        assert o['module']==a['module'] and r['passed'] and r['olean_sha256']==o['object_sha256']
        assert [(s['name'],s['exit_code']) for s in r['steps']]==[('compile',0),('official_kernel_replay',0)]
        assert all(set(x)<=set(['propext','Classical.choice','Quot.sound']) for x in r['axioms'].values())
        for key in ['source','object']:h.add_file(o[key],prefix+'/'+Path(o[key]).relative_to(root).as_posix(),o[key+'_sha256'])
        h.add_file(rp,prefix+'/verification/receipt.json',o['receipt_sha256'])
        h.add_file(rp.parent/'source.lean',prefix+'/verification/source.lean',o['source_sha256'])
        for step in r['steps']:h.add_file(step['log'],prefix+'/verification/'+Path(step['log']).name,step['log_sha256'])
        for name in ['accepted_context.json','original_result.json']:h.add_file(root/name,prefix+'/'+name)
        context=json.loads((root/'accepted_context.json').read_text())
        assert context['accepted_compilations']==context['accepted_replays']==0
        h.add_bytes(prefix+'/origin.json',h.encode(o),'Exact current origin')
        h.add_bytes(prefix+'/accepted_authority.json',h.encode(a['acceptance_authority']),'Exact current authority')
        index.append({'accepted_number':n,'module':o['module'],'source_sha256':o['source_sha256'],'object_sha256':o['object_sha256'],'receipt_sha256':o['receipt_sha256'],'actual_execution_accepted_count':context['count'],'archive_prefix':prefix,'axioms':r['axioms']})
    for n in range(571,target+1):
        root=B/f'accepted{n}_original_annex';h.add_directory(root,f'annexes/{n}')
        report=json.loads((root/'review.json').read_text())
        assert report['status']=='PASS_ORIGINAL_EVIDENCE_ONLY' and report['original544_whole_gate_passed'] is False
        h.add_file(B/'source_repairs54'/f'assess_original{n}.py',f'assessor_sources/assess_original{n}.py',report['validator_sha256'])
        for f in json.loads((root/'preserved_prior_failures.json').read_text()):
            if f['sha256'] not in seen:
                failures.append(h.add_failed(f['path'],f['sha256']));seen.add(f['sha256'])
    preserve_and_write(here,dest,target,new,index,failures)

def preserve_and_write(here,dest,target,new,index,failures):
    for folder in ['review_earlier_low_second','review_earlier_low_second_repair','review_boundary_control','review_boundary_control_repair','phase43_source_repair']:
        h.add_directory(B/'root53'/folder,'source_peer_and_history/root53/'+folder)
    h.add_directory(B/'root54','source_peer_and_history/root54')
    h.add_file(B/'checkpoint565_preparation/build_checkpoint.py','helpers/checkpoint565_build_utilities.py')
    h.add_file(B/'continuation40/trusted_build.py','runtime/trusted_build.py','28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00')
    h.add_file(B/'continuation40/runtime_binding.json','runtime/runtime_binding.json','fde0b6e598ef68297a32e2eda46392abb9f522718e72c0d842739486dc206ddd')
    for name in ['library_custody.json','archive_receipt.json','member_manifest.json','member_audit.json']:
        h.add_file(B/'checkpoint570_preparation'/name,'previous_checkpoint570/'+name)
    prior=json.loads((B/'checkpoint570_preparation/library_custody.json').read_text())
    assert prior['library_file_id']=='libfile_cc10f72f65c0819185a0b337cbe77cf8' and prior['sha256']=='cbeca941f26dc3d42d7a04a062f7fa6dc1220c33c1a2964284cf9eae411823e2'
    h.add_bytes('originals_index.json',h.encode(index),'Exact qualified originals')
    h.add_bytes('failed_originals_index.json',h.encode(failures),'Exact failed originals')
    h.add_bytes('READ_FIRST.json',h.encode({'schema':'p196-new-originals-after570/v1','p196_status':'UNRESOLVED','accepted_count':target,'new_original_object_count':len(new),'old_object_copies':0,'proof_calls_by_packager':0,'original544_status':'INCOMPLETE','prior_library570':prior,'publication':'e7f4e808f4d8ba70f06b2c1ed4eb6da4d49d1d04','scope':'Three new originals571-573: earlier obstruction, rejected local boundary control, phase43 upper source. Root1543 and Tail54485 source files are retained with NO acceptance claim in this checkpoint. No ReturningLeftCap realization, original entry, First228 witness or decimal196 proof.','source_labels':'Historical source-only labels remain verbatim. Only originals_index plus exact original receipts confer current acceptance.'}),'Scope and exact authority')
    objects=[x for x in h.records if x['path'].endswith('.olean')]
    assert len(objects)==len(new)==target-570 and {x['sha256'] for x in objects}=={x['object_sha256'] for x in new}
    assert not any(x['path'].endswith('.ilean') for x in h.records)
    manifest={'schema':'p196-checkpoint-member-manifest/v1','members':sorted(h.records,key=lambda r:r['path']),'payload_count':len(h.records),'original_objects':len(objects),'old_object_copies':0,'manifest_self_not_listed':True}
    mb=h.encode(manifest);h.payload['MANIFEST.json']=mb
    assert sum(map(len,h.payload.values()))<40*1024*1024
    with zipfile.ZipFile(dest,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for name,data in sorted(h.payload.items()):
            zi=zipfile.ZipInfo(name,date_time=(2026,12,23,0,0,0));zi.create_system=3;zi.external_attr=0o100644<<16;zi.compress_type=zipfile.ZIP_DEFLATED
            z.writestr(zi,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=6)
    audited=[]
    with zipfile.ZipFile(dest) as z:
        assert len(z.namelist())==len(set(z.namelist()))==len(h.payload) and set(z.namelist())==set(h.payload)
        for name in z.namelist():
            data=z.read(name);assert data==h.payload[name]
            audited.append({'path':name,'bytes':len(data),'sha256':h.sha(data)})
    assert not os.listxattr(dest)
    audit={'status':'PASS_ALL_EXACT_MEMBERS_AND_NEW_ORIGINAL_OBJECTS','members':audited,'proof_calls':0,'old_object_copies':0}
    ab=h.encode(audit);(here/'member_manifest.json').write_bytes(mb);(here/'member_audit.json').write_bytes(ab)
    receipt={'status':'PREPARED_AND_VERIFIED_NOT_UPLOADED','path':str(dest),'sha256':h.sha(dest.read_bytes()),'bytes':dest.stat().st_size,'members':len(audited),'uncompressed_bytes':sum(x['bytes'] for x in audited),'original_objects':len(objects),'failed_originals':len(failures),'member_manifest_sha256':h.sha(mb),'member_audit_sha256':h.sha(ab),'prior_library_file_id':prior['library_file_id'],'old_object_copies':0,'original_mutations':0,'proof_calls':0,'upload_calls':0}
    (here/'archive_receipt.json').write_bytes(h.encode(receipt));print(json.dumps(receipt))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--target',type=int,required=True);main(ap.parse_args().target)
