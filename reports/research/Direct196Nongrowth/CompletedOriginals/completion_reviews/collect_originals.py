#!/usr/bin/env python3
"""Read existing originals, copied objects and runtime bytes. No native or network."""
import argparse, hashlib, json, stat, sys, zipfile
from pathlib import Path, PurePosixPath
ROOT=Path('/workspace/scratch/ab208c869d0b')
def pin(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def guard(event,args):
    if event in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect','socket.getaddrinfo'}:raise RuntimeError('Data-only collector blocks '+event)
sys.addaudithook(guard)
parser=argparse.ArgumentParser();parser.add_argument('--output',required=True);args=parser.parse_args()
blobs={}
def read(p,body=None):
    p=Path(p);b=p.read_bytes();v={'local_path':str(p),**pin(b),'whole_body_actually_read':True}
    if body is None:body=p.suffix!='.olean'
    if body:
        s=b.decode('utf-8');blobs[v['git_blob']]=s;v['text_blob']=v['git_blob']
    return v
def tree(p):return {q.relative_to(p).as_posix():read(q) for q in sorted(p.rglob('*')) if q.is_file()}
odd=ROOT/'research_cache/odd_four_four_nine_native/attempt2'
odd_files=tree(odd);odd_reuse=json.loads((odd/'evidence/dependency-reuse.json').read_bytes())
odd_origins={p:read(v['source']) for p,v in odd_reuse['files'].items()}
old=ROOT/'research_cache/actual_suffix13_native/attempt1'
prep=ROOT/'research_cache/actual_suffix13_local/build_v1/prepared'
control=json.loads((old/'control.json').read_bytes())
after_original={p:read(old/p) for p in ['ROOT_LOCAL_ACTIVATION.json','control.json','result.json']}
for prefix in ['work','modules/00-ElevenSixFourteenAfterFirstFour']:
    after_original.update({prefix+'/'+p:v for p,v in tree(old/prefix).items()})
old_paths=[]
for module in control['old_order']:
    rel=module.replace('.','/')
    old_paths += [rel+'.lean',rel+'.olean']
    if 'work/'+rel+'.trace' in control['files']:old_paths.append(rel+'.trace')
after_origins={p:read(prep/'work'/p) for p in old_paths}
common_paths={'helper':'original_artifacts/generic_six_original_full/r91-mirrored-boundary-six-prepare/packet/successor_gate.py','runtime_control':'original_artifacts/generic_six_original_full/r91-mirrored-boundary-six-prepare/packet/control.json','runtime_receipt':'original_artifacts/actual20_r1_original_full/runtime-provenance/export_receipt.json','runtime_manifest':'original_artifacts/actual20_r1_original_full/runtime-provenance/runtime_manifest.json','runtime_restoration':'runtime_recovery/replacement36/RESTORATION.json','compiler':'runtime_recovery/runtime36/lean4/bin/lean','checker':'runtime_recovery/runtime36/checker/.lake/build/bin/lean4checker','odd_driver':'recovery/run_bound_local_original.py','audit_driver_v1':'recovery/run_existing_object_audit.py','audit_driver_v2':'recovery/run_existing_object_audit_v2.py','suffix_driver':'research_cache/actual_suffix13_local/build_v1/prepared/actual_paired_gate.py','suffix_helper':'research_cache/actual_suffix13_local/build_v1/prepared/successor_gate.py','suffix_metadata':'research_cache/actual_suffix13_local/build_v1/prepared/targets/ElevenSixFourteenAfterFirstFour/ENDPOINTS.json'}
common={k:read(ROOT/p,k not in {'compiler','checker'}) for k,p in common_paths.items()}
authority_paths={'odd_review':'research_cache/odd_four_four_nine_independent/REVIEW.json','odd_packet':'research_cache/odd_four_four_nine_v2/SOURCE_PACKET.json','odd_parent_admission':'research_cache/odd_four_four_nine_independent/PARENT_ADMISSION.json','r4_review':'research_cache/after_first_four_r4_independent/REVIEW.json','r4_packet':'research_cache/after_first_four_observed_r4/frozen/SOURCE_PACKET.json','controller_review':'research_cache/suffix13_independent/REVIEW.json','audit_packet':'research_cache/after_first_four_audit_namespace_r1/completed/SOURCE_PACKET.json','audit_author':'research_cache/after_first_four_audit_namespace_r1/completed/AUTHOR_CHECKS.json','audit_delta':'research_cache/after_first_four_audit_namespace_r1/completed/AUDIT_DELTA.json'}
authorities={k:read(ROOT/p) for k,p in authority_paths.items()}
zp=ROOT/'recovery/advance_original_archive/P196_OneLow_Advance_and_Audit_Originals_2026-12-24.zip'
archive={'archive':read(zp,False),'library_file_id':'libfile_12d0d00fd1e88191857eff27585ba515','library_version':0,'entries':{}}
with zipfile.ZipFile(zp) as z:
    names=z.namelist();assert len(set(names))==len(names)
    for info in z.infolist():
        pp=PurePosixPath(info.filename);assert not pp.is_absolute() and '..' not in pp.parts and '\\' not in info.filename and not stat.S_ISLNK(info.external_attr>>16)
        b=z.read(info);entry={**pin(b),'crc_verified_by_zipfile_read':True,'archive_crc32':info.CRC}
        p=ROOT/'research_cache'/info.filename
        if info.filename.startswith('root/run_'):p=ROOT/'recovery'/pp.name
        if p.is_file():entry['existing_local_path']=str(p);entry['actual_local_whole_body_equal']=p.read_bytes()==b;assert entry['actual_local_whole_body_equal']
        if info.filename=='MANIFEST.json':blobs[entry['git_blob']]=b.decode();entry['text_blob']=entry['git_blob']
        archive['entries'][info.filename]=entry
out={'schema':'p196-two-original-completion-inputs-v1','odd':{'original':odd_files,'prior_original':tree(ROOT/'research_cache/odd_four_four_nine_native/attempt1'),'dependency_origins':odd_origins},'after':{'original':after_original,'prepared_old_origins':after_origins,'audit_v1':tree(ROOT/'research_cache/after_first_four_audit_native/attempt1'),'audit_v2':tree(ROOT/'research_cache/after_first_four_audit_native/attempt2')},'common':common,'authorities':authorities,'archive':archive,'text_blobs':blobs,'execution':{'python_version':sys.version.split()[0],'all_original_objects_and_copied_objects_read_whole':True,'runtime_binaries_read_whole':True,'new_native':0,'old_native':0,'provider_original_acquisitions':0,'ref_actions':0}}
raw=(json.dumps(out,ensure_ascii=False,indent=2)+'\n').encode();p=Path(args.output);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw)
print(json.dumps({'inputs':pin(raw),'odd_original_files':len(odd_files),'old_after_files':len(after_origins),'after_original_files':len(after_original),'archive_entries':len(archive['entries']),'new_native':0}))
