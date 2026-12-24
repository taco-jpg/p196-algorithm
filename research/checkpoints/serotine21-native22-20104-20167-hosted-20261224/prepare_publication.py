#!/usr/bin/env python3
"""Inventory actual reviewed source files for one unattached checkpoint."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
PREFIX = 'research/checkpoints/serotine21-native22-20104-20167-hosted-20261224'
def rec(path):
    b = path.read_bytes()
    return {'path': path.relative_to(HERE).as_posix(), 'bytes': len(b),
        'sha256': hashlib.sha256(b).hexdigest(),
        'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
        'utf8': bool(b.decode('utf-8') is not None)}

paths = list((HERE/'controls').rglob('*'))
paths += [HERE/n for n in ['README.md','STATIC_CHECK.json','EXACT_RECOVERY.json',
                           'build_metadata.py','freeze_controls.py','prepare_publication.py']]
for directory in ['history','diffs','independent_review']:
    paths += list((HERE/directory).rglob('*'))
paths = sorted({p for p in paths if p.is_file()})
assert not any(p.is_symlink() or p.name.endswith(('.olean','.ilean','.trace')) for p in paths)
rows = [rec(p) for p in paths]
assert rec(HERE/'controls/controls_manifest.json')['sha256'] == '38ebee2614cee868814144c86eac8d6f31d5339ff1b36b1777cd9cdc905d2702'
assert rec(HERE/'independent_review/final_review.json')['sha256'] == '082d58554f6f952e6a2c472762eacd2afb51a949173dcc0410e8abbdd0f1c221'
report = json.loads((HERE/'independent_review/final_review.json').read_text())
assert report['status'] == 'PASSED_STATIC_REVIEW_NO_NEW_PROOF_ACCEPTANCE'
assert report['blockers_found_in_final_static_review'] == []
manifest = {
    'schema':'p196-r21-existing836-recovery-v2-source-checkpoint',
    'status':'REVIEWED_SOURCE_ONLY_UNLAUNCHED',
    'repository_prefix':PREFIX,
    'parent_commit':'60274c91cd80979837bbf213e45ce6839bcfc0ef',
    'parent_tree':'d0d2c29150434bbea12aaa4487e1aa6a3b56cd03',
    'publication_kind':'UNATTACHED_COMMIT_NO_BRANCH_REF_OR_WORKFLOW_ACTIVATION',
    'target_count':3,'target_endpoints':836,'target_source_status':'UNCOMPILED_NO_TARGET_OBJECT',
    'target_source_changes':0,'target_audit_body_changes':0,
    'accepted_input_pairs':107,'inherited_proof_rebuilds':0,'inherited_proof_replays':0,
    'native_invocations_in_preparation':0,'new_mathematical_acceptance':False,
    'old_generated_control_bodies_not_claimed_recovered':True,
    'old_exact_control_payloads':12,
    'original_old_manifest_sha256':'aa7393b654102a346ba5d889aa9e4109902e0a95cedf416430165d2a50475791',
    'reviewed_controls_manifest_sha256':'38ebee2614cee868814144c86eac8d6f31d5339ff1b36b1777cd9cdc905d2702',
    'fresh_static_review_sha256':'082d58554f6f952e6a2c472762eacd2afb51a949173dcc0410e8abbdd0f1c221',
    'payload_count':len(rows),'payload_bytes':sum(r['bytes'] for r in rows),'payloads':rows,
    'publication_excludes': ['temporary duplicate JSON transports','downloaded binary archives',
        'any new .github/workflows file','branch or ref writes','native execution'],
}
(HERE/'SOURCE_CHECKPOINT.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
listing = rows + [rec(HERE/'SOURCE_CHECKPOINT.json')]
(HERE/'PUBLICATION_LIST.json').write_text(json.dumps(listing,indent=2,sort_keys=True)+'\n')
print(json.dumps({'payloads':len(rows),'publication_files':len(listing),'payload_bytes':manifest['payload_bytes'],
    'source_checkpoint':rec(HERE/'SOURCE_CHECKPOINT.json')}))
