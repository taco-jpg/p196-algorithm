from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent
BASE=HERE.parent
ROOT=BASE.parent
PREFIX='research/checkpoints/serotine5-prior11-firsthit'
DEST=PREFIX+'/padded-cache-export/retained-main60f-recovery'
def pin(path,remote):
    data=path.read_bytes()
    return {'local_path':str(path),'path':remote,'bytes':len(data),
            'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'encoding':'base64' if path.suffix=='.zip' else 'utf-8'}
checkpoint=json.loads((BASE/'post_miss_checkpoint.json').read_text())
checkpoint['schema']='p196-prior11-continuation-v5'
checkpoint['parent']='4e51711ea03a502fcf5eb65c3a48f33531045920'
checkpoint['pending_native']['preparation']='copy-gate/preparation'
checkpoint['pending_native']['status']='HOLD_ACTUAL_ACCEPTED_TRANSPORT_MISSING'
checkpoint['pending_native']['held_adapter_review_sha256']='887eff895ce0426db27175b103c9ece1f439e88b784b8a7badb2e62774d62078'
checkpoint['pending_native']['binder_repair_sha256']='6b9c0cc918aefbfa14c31a09ccdf97f6d890a00865cfaeebd4599f69a78381a0'
checkpoint['pending_native']['binder_review_sha256']='9b79312f3fc38555aff1d9288ecda84bbc2b65314efb3da73dc333e69e1842e0'
checkpoint['inactive_previous_transport']=checkpoint.pop('transport_candidate')
checkpoint['inactive_previous_transport'].update(state='EXACT_KEY_ABSENT_IN_LIVE_UI_NOT_ACTIVATED',candidate_commit='4e51711ea03a502fcf5eb65c3a48f33531045920',execution_delta_review_git_blob='180f53d9e4cf2250b41f88d223b38920f83d4643')
checkpoint['transport_candidate']={
 'source':'60f846f71b8d872c2ae59fbd8968ee9ae3860442','run':51680675507,'job':159755072149,'branch':'main','attempt':1,
 'cache_key':'lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-60f846f71b8d872c2ae59fbd8968ee9ae3860442-51680675507-1',
 'state':'RETAINED_KEY_OBSERVED_COPY_CANDIDATE_NOT_ACTIVATED',
 'origin_run_conclusion':'failure','origin_verify_job_conclusion':'success',
 'origin_save_step_conclusion':'success','report_old_key_count':0,'report_original_source_matches':11,
 'proof_acceptance_source_unchanged':'92af573a93dc23479019fd189ca711318fb086a1',
 'require_all_eleven_original_keys':True,'no_build_or_replay_fallback':True,
 'controls':'padded-cache-export/retained-main60f-recovery',
 'execution_delta_review':'PENDING_CURRENT60F_REVIEW','objects_recovered':0}
checkpoint['canonical255']['last_observed_utc']='2026-12-24T23:16:25Z'
checkpoint['canonical255']['same_branch_workflow_run_count']=1
checkpoint['coordination']['next_actual196_ownership_question']=8049211218
checkpoint['publication']='Immutable prepared candidate only; activation requires actual exact-ref check and current narrow execution review. No new theorem acceptance.'
cp=HERE/'gate_checkpoint.json'
cp.write_text(json.dumps(checkpoint,indent=2)+'\n')
rows=[]
for name in ('prepare_profile.py','exporter.patch','inputs.patch','workflow.patch','intake.patch','preparation_receipt.json','preparation_evidence.json','publication_files.json','packet_tree_entries.json','intake/export_intake.py','intake/binding.pending.json','assemble_publication.py','independent_reader_delta_review.json'):
    rows.append(pin(HERE/name,DEST+'/'+name))
for name,row in json.loads((HERE/'preparation_evidence.json').read_text()).items():
    rows.append(pin(Path(row['local_path']),DEST+'/'+name))
rows.append(pin(cp,PREFIX+'/gate_checkpoint.json'))
rows+=json.loads((ROOT/'copy-gate/additive_publication_files.json').read_text())
for name in ('additive_publication_files.json','additive_publication_receipt.json'):
    rows.append(pin(ROOT/'copy-gate'/name,PREFIX+'/copy-gate/preparation/'+name))
for name in ('manager83_execution_delta_review.json','independent_provenance_delta_review.json'):
    rows.append(pin(BASE/'later-main-recovery'/name,PREFIX+'/padded-cache-export/later-main-recovery/'+name))
assert len({r['path'] for r in rows})==len(rows)
assert not any('private_download' in r['path'] or 'private_download' in r['local_path'] for r in rows)
out=HERE/'root_publication_extras.json'
out.write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'files':len(rows),'bytes':sum(r['bytes'] for r in rows),'map':str(out)}))
