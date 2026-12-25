#!/usr/bin/env python3
"""Preserve original native9 evidence; no proof, intake, query, or ZIP repack."""
from pathlib import Path
import hashlib
import json
import stat

N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
R=N/'recovery/hosted_native9_51683027811'
O=R/'original_output'
G=O/'history/e8-native-0009-51683027811'
P=Path('/workspace/library-files/.scratch-e8-public-native9-results')
D=P/'reports/research/EightPrefixCertificateNative/e8-native-0009-51683027811'
T=N/'tooling/native9_result_publication_v1'
PARENT='2e89751b231486774e99660635bfc7f1844f06df'
AUDIT_SHA='c3787ed487b32dc0e0825aa293098e5fb7299163483af9d0ba66653dbb71e296'

def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()

def save(p,v):
    p.parent.mkdir(parents=True,exist_ok=True)
    b=(json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
    with p.open('xb') as f:f.write(b)
    return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}

assert not D.exists()
assert json.loads((T/'CHECKOUT_RECEIPT.json').read_text())['status']=='EXACT_CLEAN_DETACHED_PARENT_READY'
master=json.loads((G/'execution.json').read_bytes())
assert digest(G/'execution.json')=='2f8cea10fdc3e27b90a3e18bf15c49d9779a867e0f17016bc24d0f3561c61fbe'
assert master['status']=='passed' and len(master['completed_targets'])==200
assert master['new_endpoint_count']==200 and master['reused_source_object_pairs']==316
assert master['source_commit']=='d55ca0a6bb53d8a209c21dda06c2162e14dba06f'
assert master['source_tree']=='8bf8ba5de49d21de66a90533af22d440cbd40c33'
assert master['source_plan_sha256']=='a569a0c9d534558e5f684df8a459d20b6ed85a4f0ec3c54c07d3d11bf30dadfc'
index=json.loads((R/'ORIGINAL_FILES_17812326512.json').read_bytes())
by={x['path']:x for x in index['files']}
audit_path=N/'tooling/native9_result_audit_v1/ORIGINAL_RESULT_AUDIT.json'
assert digest(audit_path)==AUDIT_SHA
audit=json.loads(audit_path.read_bytes())
assert audit['status']=='PASS_ORIGINAL_200_TARGET_600_STAGE_EVIDENCE_AUDIT_NO_EXECUTION'
assert audit['master_sha256']==digest(G/'execution.json')
assert audit['accepted_new_modules']==audit['accepted_new_endpoints']==200
assert audit['successful_stages']==600
packer=json.loads((O/'result_packet/PACKER_RECEIPT.json').read_bytes())
assert packer['omitted_parent_members']==632 and packer['omitted_parent_bytes']==146652746
assert packer['original_gate_manifest_unchanged'] and packer['all_current_target_and_failure_evidence_retained']
D.mkdir(parents=True)
copies=[]

def copy(src,rel,expected=None):
    src=Path(src)
    assert src.is_file() and not src.is_symlink(),str(src)
    dst=D/rel
    assert not dst.exists(),str(dst)
    if src.is_relative_to(O):
        item=by[src.relative_to(O).as_posix()]
        expected=expected or item['sha256']
        assert expected==item['sha256']
    dst.parent.mkdir(parents=True,exist_ok=True)
    h=hashlib.sha256();git=hashlib.sha1(b'blob '+str(src.stat().st_size).encode()+b'\0');size=0
    with src.open('rb') as inp,dst.open('xb') as out:
        for b in iter(lambda:inp.read(1024*1024),b''):
            h.update(b);git.update(b);size+=len(b);out.write(b)
    assert expected is None or h.hexdigest()==expected,(str(src),h.hexdigest(),expected)
    assert size==src.stat().st_size
    dst.chmod(stat.S_IMODE(src.stat().st_mode)&0o777)
    copies.append({'source':str(src),'path':str(rel),'bytes':size,'sha256':h.hexdigest(),'git_blob':git.hexdigest(),'mode':oct(stat.S_IMODE(dst.stat().st_mode))})

for src in sorted(G.iterdir()):
    if src.is_file():copy(src,Path('gate')/src.name)
for name in master['completed_targets']:
    target=master['targets'][name]
    for key in ['source','object']:
        rel=Path(target[key]).relative_to(Path(master['native_history_root'])/master['native_run_id'])
        copy(G/rel,Path('gate')/rel,target[key+'_sha256'])
for name in ['evidence','receipts']:
    for src in sorted((O/name).rglob('*')):
        if src.is_file():copy(src,src.relative_to(O))
copy(O/'accepted316/RESTORATION_ACTION.json',Path('baseline316/RESTORATION_ACTION.json'))
for name in ['PACKER_RECEIPT.json','PACKET_FILES.json','transport_artifact.json']:
    copy(O/'result_packet'/name,Path('result_packet')/name)
for src in sorted((O/'result_packet/native_source').iterdir()):
    if src.is_file():copy(src,src.relative_to(O))
copy(audit_path,Path('reviews/ORIGINAL_RESULT_AUDIT.json'),AUDIT_SHA)
for name in ['audit_original_result.py','EXPECTED_BINDINGS.json','REQUIRED_ACTUAL_BINDINGS.json','SOURCE_PACKET.json','CONTRACT.json','EXACT_INVERSE.json','PUBLIC_SIGNATURE_REPAIR.json','PUBLIC_SIGNATURE_REPAIR.diff','CLOUD_PRESERVATION.json']:
    copy(N/'tooling/native9_result_audit_v1'/name,Path('reviews/original_reader')/name)
for src in sorted((N/'tooling/native9_result_audit_invocation_v1').iterdir()):
    if src.is_file():copy(src,Path('reviews/actual_reader_invocation')/src.name)
for name in ['RECOVERY_RECEIPT.json','RECOVERY_HANDOFF.json','RECOVERY_STARTED.json','DOWNLOAD_STARTED_17812326512.json','DOWNLOAD_STARTED_17811961764.json','DOWNLOAD_RECEIPT_17812326512.json','DOWNLOAD_RECEIPT_17811961764.json','ORIGINAL_FILES_17812326512.json','ORIGINAL_FILES_17811961764.json','terminal_run.json','terminal_jobs.json','terminal_artifacts.json','terminal_job.log','recover_original_artifacts.py']:
    copy(R/name,Path('recovery')/name)
copy(R/'original_upload_receipt/ACTUAL_UPLOAD.json',Path('recovery/ACTUAL_UPLOAD.json'))
copy(O/'native_context.json',Path('native_context.json'),master['native_context_sha256'])
for src in sorted((N/'tooling/native9_activation_v1').iterdir()):
    if src.is_file():copy(src,Path('activation')/src.name)
for name in ['PUBLICATION_RECEIPT.json','FINAL_RECEIPT.json','CANDIDATE_TREE.json']:
    copy(N/'tooling/native9_candidate_publication_v1'/name,Path('source_publication')/name)
for src in sorted((N/'tooling/native9_source_freeze_v1').iterdir()):
    if src.is_file():copy(src,Path('source_freeze_execution')/src.name)
for name in ['freeze_receipt.json','changed_paths.json','CLOUD_PRESERVATION.json']:
    copy(N/'source-freezes/e8-native-0009'/name,Path('source_freeze')/name)
copy(N/'tooling/native10_d2_assembly_v1/expected_leaves.json',Path('coverage/original_expected277_source_inventory.json'),'aaa9f57869522897c5cb10dde7676f919d0367d0c7cfeb5c052737b0e8e6ed378')
save(D/'coverage/ACTUAL_REVIEWED_COVERAGE.json',{'schema':'native9-coverage-copy-from-actual-reader-v1','source_audit_sha256':AUDIT_SHA,'coverage':audit['coverage'],'no_predicate_evaluation_or_reaudit':True,'typed_full_range_assembly_status':'PENDING_SEPARATE_ORIGINAL_87FF_ASSEMBLY_AND_KERNEL_GATE','head_rigid7_status':'NOT_DISCHARGED','p196_status':'UNRESOLVED'})
for name in ['CHECKOUT_STARTED.json','CHECKOUT_RECEIPT.json','prepare_payload.py','PREPARE_SOURCE_COMPARISON.json','native8_to_native9_prepare.diff']:
    copy(T/name,Path('publication_preparation')/name)
copy(T/'baseline/prepare_payload.native8.py',Path('publication_preparation/prepare_payload.native8.py'))
for p in sorted(T.glob('checkout_*.log')):copy(p,Path('publication_preparation')/p.name)
archive=O/'result_packet/native_result.zip'
expected='ef3fd85fdccee8f80f0de13f3069a44892f680c0541db0c162b0a3a1d9eaadc0'
assert archive.stat().st_size==13638560 and digest(archive)==expected
parts=[];whole=hashlib.sha256()
with archive.open('rb') as inp:
    i=0
    while True:
        b=inp.read(4*1024*1024)
        if not b:break
        whole.update(b);name=f'native_result.zip.part{i:03d}';p=D/'result_packet/native_result.parts'/name;p.parent.mkdir(parents=True,exist_ok=True)
        with p.open('xb') as out:out.write(b)
        parts.append({'path':name,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()});i+=1
assert len(parts)==4 and sum(x['bytes'] for x in parts)==13638560 and whole.hexdigest()==expected
assert digest(archive)==expected
part_pin=save(D/'result_packet/native_result.parts/PARTS.json',{'schema':'opaque-original-zip-parts-v1','original_name':'native_result.zip','bytes':13638560,'sha256':expected,'part_size_bytes':4194304,'parts':parts,'reconstruction':'Concatenate listed parts in order into a fresh output; require exact total size and SHA256 before opening. No ZIP recompression or receipt alteration.'})
copy_pin=save(D/'INITIAL_COPY_INVENTORY.json',{'schema':'unchanged-native9-evidence-copy-v1','source_root':str(O),'parent_commit':PARENT,'copied_files':copies,'original_packet_unchanged':True,'original_packet_parts_manifest':part_pin,'external_parent_boundary':{'original_gate_manifest_entries_preserved':3070,'omitted_parent_members':632,'omitted_parent_bytes':146652746,'exact_external_parent_intake_pairs':316,'new_target_and_failure_evidence_retained':True},'excluded_private_material':['artifact materialization download URLs'],'proof_or_intake_execution':False})
status={'schema':'native9-result-publication-preparation-v1','status':'ORIGINAL_200_TARGET_AUDIT_PASS_SEPARATE_516_INTAKE_PENDING','public_repo':str(P),'prefix':str(D.relative_to(P)),'parent_commit':PARENT,'parent_tree':'2b23ba62357993383cb39e3c3c8d54b428b335ca','copied_files':len(copies),'copy_inventory':copy_pin,'parts_manifest':part_pin,'parts':parts,'actual_original_audit_sha256':AUDIT_SHA,'accepted_original_targets':200,'accepted_original_endpoints':200,'actual_516_intake':'PENDING_ROOT_HANDOFF','typed_D2_full_range_assembly':'PENDING','inherited_maintenance_validation':'INCOMPLETE_ORIGINAL_CHECKPOINT_FAILURE_PRESERVED','catalog_current_for_this_packet_claimed':False,'maintenance_tests_repeated':False,'proofs_executed':0,'intakes_executed':0,'ref_updates':0}
save(D/'PREPARATION_STATUS.json',status)
pin=save(T/'PREPARED_BASE_PAYLOAD.json',status)
print(json.dumps({'status':status['status'],'copied_files':len(copies),'copied_bytes':sum(x['bytes'] for x in copies),'parts':parts,'receipt':pin}))
