#!/usr/bin/env python3
"""Append actual native516 metadata to unchanged native9 result evidence."""
from pathlib import Path
import hashlib,json,stat
N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
T=N/'tooling/native9_result_publication_v1'
P=Path('/workspace/library-files/.scratch-e8-public-native9-results')
D=P/'reports/research/EightPrefixCertificateNative/e8-native-0009-51683027811'
PARENT='2e89751b231486774e99660635bfc7f1844f06df'

def pin(p):
    h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(p.stat().st_size).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b);g.update(b)
    return {'bytes':p.stat().st_size,'sha256':h.hexdigest(),'git_blob':g.hexdigest()}

def save(p,obj):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('x') as f:json.dump(obj,f,indent=2,sort_keys=True);f.write('\n')

def copy(src,rel,expected=None):
    src=Path(src);assert src.is_file() and not src.is_symlink()
    dst=D/rel;assert not dst.exists();dst.parent.mkdir(parents=True,exist_ok=True)
    before=pin(src)
    assert expected is None or before['sha256']==expected
    with src.open('rb') as a,dst.open('xb') as b:
        for chunk in iter(lambda:a.read(1024*1024),b''):b.write(chunk)
    dst.chmod(stat.S_IMODE(src.stat().st_mode));assert pin(dst)==before
    return {'path':str(rel),**before}

assert not (D/'FILES.json').exists()
intake=N/'intakes/native516'
required={'source_pins.json':'ec849aabd1eeef05340178c89dc7ed0b8e1377136042071fad1f757a9dd47d60','intake_receipt.json':'5e65faf6bc2ce0336850aecc3ff13dcc35c936cc0748d50ccf0b49148ae9210a','modules.json':'03e388f1fa5d8c6830b74e3102ed4964116dff6fcc319d6b1f41e7106bdd3bd9'}
appended=[]
for name,h in required.items():appended.append(copy(intake/name,Path('accepted516')/name,h))
r=json.loads((intake/'intake_receipt.json').read_text())
assert r['status']=='EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION'
assert r['pairs']==516 and r['accepted_target_count']==200 and r['reused_existing_pair_count']==316
assert r['all_original_bytes_unchanged'] and r['compilers_invoked']==r['checkers_invoked']==r['graph_queries_invoked']==0
assert r['parent_intake_receipt_sha256']=='4ad88619ed2060557bc2d9581ba8f8128b0fda772c07ab208bb56215a7635a06'
assert len(json.loads((intake/'modules.json').read_text()))==516
for src in sorted((N/'tooling/native516_intake_v1').rglob('*')):
    if src.is_file():appended.append(copy(src,Path('accepted516/execution')/src.relative_to(N/'tooling/native516_intake_v1')))
appended.append(copy(N/'tooling/native516_intake_review_v1/source_review.spatial_cap_search.json',Path('accepted516/reviews/source_review.spatial_cap_search.json'),'20ed6bf23fff9dcd1c6c85a67995dca79c68b665b07c8cc285c064e49f5f092e'))
assert pin(D/'reviews/ORIGINAL_RESULT_AUDIT.json')['sha256']=='c3787ed487b32dc0e0825aa293098e5fb7299163483af9d0ba66653dbb71e296'
for name in ['COPY_INVOCATION_STARTED.json','COPY_INVOCATION.json','copy.stdout.log','copy.stderr.log','PREPARED_BASE_PAYLOAD.json','finalize_payload.py','ORIGINAL_TRANSPORT_UPLOADS.json','ORIGINAL_LARGE_TEXT_UPLOADS.json']:
    appended.append(copy(T/name,Path('publication_preparation')/name))
for src in sorted((T/'history').rglob('*')):
    if src.is_file():appended.append(copy(src,Path('publication_preparation/history')/src.relative_to(T/'history')))
save(D/'FINAL_APPEND_INVENTORY.json',{'schema':'native9-actual516-evidence-append-v1','status':'ACTUAL_516_METADATA_INTAKE_APPENDED','files':appended,'original200_target_evidence_and_archives_unchanged':True,'publication_lane_proof_intake_query_calls':0})
readme='''# Native9 verified result checkpoint

Original workflow: run 51683027811, job 159762819859, attempt 1. Its public activation commit is `f656df641a3ac774213c07ae742d928c9f52dd0b`; its separately frozen proof source is `d55ca0a6bb53d8a209c21dda06c2162e14dba06f`, tree `8bf8ba5de49d21de66a90533af22d440cbd40c33`, source plan `a569a0c9d534558e5f684df8a459d20b6ed85a4f0ec3c54c07d3d11bf30dadfc`.

## Verified scope

The original batch passed 200 new source-interval modules, 200 endpoints and 600 strict-build, official same-object replay and imported-axiom stages. The original 316 accepted input pairs were reused. The exact independent reader report is retained in `reviews/ORIGINAL_RESULT_AUDIT.json`, SHA256 `c3787ed487b32dc0e0825aa293098e5fb7299163483af9d0ba66653dbb71e296`; its actual invocation is preserved beside it.

The 200 new intervals cover 202400 D2 source indices. Together with the 77 previously accepted intervals covering 17088 indices, the 277 checked intervals cover `[0,219488)` exactly. Their actual reviewed ranges are copied verbatim into `coverage/ACTUAL_REVIEWED_COVERAGE.json`. The original expected source inventory retains its historical pre-run pending labels under its own identity.

**The typed full-range D2 assembly is still a separate pending obligation.** Complete checked interval coverage is not represented as an already accepted aggregate Lean theorem. D3 remains at the same three conditional intervals, 576 of 78964 indices, retaining `hI : D2Inverse`. No new D3, HeadRigid7, family exclusion, or P196 conclusion is asserted.

## Actual metadata intake

The unchanged b00 metadata intake completed separately, restoring 516 pairs: 316 reused plus 200 newly accepted. Complete original plan, receipt and module map are in `accepted516/`, with actual invocation, preparation and independent plan review. The receipt SHA256 is `5e65faf6bc2ce0336850aecc3ff13dcc35c936cc0748d50ccf0b49148ae9210a`; the module-map SHA256 is `03e388f1fa5d8c6830b74e3102ed4964116dff6fcc319d6b1f41e7106bdd3bd9`. This intake invoked no compiler, checker or graph query and preserved the original bytes. Earlier pending labels in preparation and reader records remain original observations.

## Original evidence and external-parent boundary

`gate/` contains the original master, unchanged 3070-entry gate manifest, direct target/stage receipts, logs, source-plan/control records and all 200 new source/object pairs. It is a selected loose copy. The original compact result packet is preserved as four opaque, contiguous parts in `result_packet/native_result.parts/`; concatenate the exact listed order into a fresh file and verify 13638560 bytes with SHA256 `ef3fd85fdccee8f80f0de13f3069a44892f680c0541db0c162b0a3a1d9eaadc0` before opening. No ZIP recompression or repack occurred.

The original packer retains the full original gate manifest but omits 632 inherited parent members totaling 146652746 bytes. Exact restoration therefore requires the external 316-pair parent intake. This checkpoint does not claim that every gate-manifest entry is inside the compact ZIP or loose gate directory. Original current-target evidence, source provenance and failure/history records remain retained. Actual parent metadata is preserved in the gate records and the unchanged prior publication ancestry.

The original native source bundle has SHA256 `fe50601d56921a787f3fba7d60131cdd502cf57b4adb58e6cfbb848676f57cdd`; the original source delta ZIP has SHA256 `10db924c2c2180ff7b12561787dffbc3d9da41a1022924d7bffd761bfc2b0939`. Original runtime/source restoration, native context, activation, source-freeze, source-publication and recovery records are copied unchanged. Private materialization download URLs are excluded.

The original GitHub output artifact 17812326512 is 75227322 bytes with SHA256 `1359c30788dcd241972632d09fa13c461719f949f6342c01ce83291745a4e80d`. The separate upload-receipt artifact 17811961764 is 359 bytes with SHA256 `2036a43f165b83c7a3dd3e955f4c00657979a22a370da05b14790c739549b60c`.

## Publication-maintenance boundary

This immutable evidence publication descends from candidate `2e89751b231486774e99660635bfc7f1844f06df`, whose maintenance validation is explicitly incomplete. That original candidate passed 580 tests, catalog write/check and the reference audit, then failed the checkpoint audit; preservation and canonical changed-only checks were not reached. Those failures remain unchanged in the inherited evidence.

No new 580-test run, proof, replay, intake, graph query, main/ref update or workflow activation is performed by this publication. Generated repository catalogs are not claimed current for this evidence addition. This commit preserves verified mathematical evidence but is not a main-ready maintenance candidate. `FILES.json` inventories this report payload; `SHA256SUMS` covers that payload plus FILES.json, excluding only itself.
'''
with (D/'README.md').open('x') as f:f.write(readme)
status={'schema':'native9-result-status-v1','mathematical_evidence':'ORIGINAL_200_TARGETS_600_STAGES_PASSED_AND_INDEPENDENTLY_REVIEWED','actual_metadata_intake_pairs':516,'D2_checked_intervals':277,'D2_checked_indices':219488,'typed_D2_full_range_assembly':'PENDING_SEPARATE_KERNEL_GATE','D3_new_acceptances':0,'P196':'UNRESOLVED','inherited_maintenance_status':'INCOMPLETE_CHECKPOINT_AUDIT_FAILED','new_metadata_maintenance_run':False,'main_ready':False,'ref_updates':0,'publication_lane_proof_checker_intake_query_calls':0}
save(D/'FINAL_STATUS.json',status)
rows=[]
for p in sorted(D.rglob('*')):
    if p.is_file():
        assert not p.is_symlink();rows.append({'path':p.relative_to(D).as_posix(),**pin(p),'mode':oct(stat.S_IMODE(p.stat().st_mode))})
manifest={'schema':'p196-native9-immutable-result-publication-v1','status':'VERIFIED_RESULTS_MAINTENANCE_INCOMPLETE','parent_commit':PARENT,'workflow_publication_commit':'f656df641a3ac774213c07ae742d928c9f52dd0b','proof_source_commit':'d55ca0a6bb53d8a209c21dda06c2162e14dba06f','proof_source_tree':'8bf8ba5de49d21de66a90533af22d440cbd40c33','run_id':51683027811,'run_attempt':1,'accepted_input_pairs':316,'accepted_new_modules':200,'accepted_new_endpoints':200,'successful_original_stages':600,'actual_intake_pairs':516,'D2_checked_interval_count':277,'D2_checked_index_count':219488,'typed_D2_aggregate_pending':True,'D3_unchanged':True,'p196_status':'UNRESOLVED','external_parent_boundary':{'exact_input_pairs':316,'original_gate_manifest_entries':3070,'original_packet_omitted_parent_members':632,'original_packet_omitted_parent_bytes':146652746,'all_current_target_and_failure_evidence_retained':True},'original_native_result_zip':{'bytes':13638560,'sha256':'ef3fd85fdccee8f80f0de13f3069a44892f680c0541db0c162b0a3a1d9eaadc0','representation':'Four opaque parts, no recompression or repack','parts_manifest':'result_packet/native_result.parts/PARTS.json'},'original_audit_sha256':'c3787ed487b32dc0e0825aa293098e5fb7299163483af9d0ba66653dbb71e296','original_516_intake_receipt_sha256':required['intake_receipt.json'],'inherited_maintenance_incomplete':True,'generated_catalog_current_claimed':False,'manifest_and_checksums_excluded_from_files':True,'payload_file_count':len(rows),'payload_bytes':sum(x['bytes'] for x in rows),'files':rows}
save(D/'FILES.json',manifest)
sums={x['path']:x['sha256'] for x in rows};sums['FILES.json']=pin(D/'FILES.json')['sha256']
with (D/'SHA256SUMS').open('x') as f:
    for path,h in sorted(sums.items()):f.write(h+'  '+path+'\n')
ready={'schema':'native9-result-payload-final-handoff-v1','status':'EXACT_RESULT_PAYLOAD_READY_IMMUTABLE_PUBLICATION_ONLY','public_repo':str(P),'prefix':D.relative_to(P).as_posix(),'parent_commit':PARENT,'payload_files':len(rows)+2,'payload_bytes':manifest['payload_bytes']+(D/'FILES.json').stat().st_size+(D/'SHA256SUMS').stat().st_size,'FILES.json':pin(D/'FILES.json'),'SHA256SUMS':pin(D/'SHA256SUMS'),'audit':pin(D/'reviews/ORIGINAL_RESULT_AUDIT.json'),'actual516_receipt':pin(D/'accepted516/intake_receipt.json'),'main_ready':False,'proof_intake_query_calls':0,'ref_updates':0}
save(T/'FINAL_PAYLOAD_READY.json',ready)
print(json.dumps(ready))
