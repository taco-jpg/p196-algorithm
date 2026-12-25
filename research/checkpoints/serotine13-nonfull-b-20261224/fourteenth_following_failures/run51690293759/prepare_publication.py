from pathlib import Path
import hashlib, json

ROOT = Path(__file__).resolve().parent
PREFIX = 'research/checkpoints/serotine13-nonfull-b-20261224/fourteenth_following_failures/run51690293759'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
review = json.loads((ROOT / 'evidence_review.json').read_text())
assert review['original_new_native_processes'] == review['original_accepted_new_modules'] == 0
readme = '''# Original following-gate restoration failure

Actual run51690293759/job159786819805 at16c3ddecb825b3534a20c0d815f51cbe5ee95480 failed during accepted_dependency_identity. The reviewed packet materialized successfully. The old accepted_objects helper required exactly two provenance-only records, although both records are now genuine imports inside the required93-module closure 和 the exception list is empty.

The original receipt records zero native processes, zero compilations, zero replays, zero imported audits, empty module/stage lists, 和 no newly accepted module. No mathematical proof was attempted or disproved. The full original artifactZIP, metadata, workflow log, exact raw receipt/pins/runner/helper, all-member extraction hashes 和 reproducible data-only review are preserved here. The21 mathematical sources 和43 full-type audits remain exactly as frozen in the release ancestry 和 in the ZIP.

Any correction requires a separate reviewed continuation. This immutable failure is not relabelled as success. No accepted proof stage is repeated, no branch/ref is changed by this checkpoint, 和 P196 remains unresolved.
'''
(ROOT / 'README.md').write_text(readme)
names = ['README.md', 'artifact17810309575.zip', 'run_metadata.json', 'jobs_metadata.json',
    'artifact_metadata.json', 'initial_observed_metadata.json', 'workflow_job.log',
    'extraction_receipt.json', 'evidence_review.json', 'audit_original_failure.py',
    'intake_actual_artifact.py', 'prepare_publication.py', 'evidence/receipt.json',
    'evidence/pins.json', 'evidence/packet_intake.json', 'evidence/frozen_packet/runner.py',
    'evidence/frozen_packet/accepted_objects.py']
names.extend(str(p.relative_to(ROOT)) for p in sorted(ROOT.glob('root*review*.json')))
names.extend(str(p.relative_to(ROOT)) for p in sorted(ROOT.glob('root*review*.py')))
assert len(names) == len(set(names))
rows = []
for name in names:
    local = ROOT / name
    raw = local.read_bytes()
    row = dict(path=PREFIX + '/' + name, relative_path=name, local=str(local), bytes=len(raw),
        sha256=sha(raw), git_blob=hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest())
    if name.endswith('.zip'):
        row['encoding'] = 'base64'
    else:
        row.update(encoding='utf-8', content=raw.decode())
    rows.append(row)
packet = dict(repository='taco-jpg/p196-algorithm', prefix=PREFIX,
    parent_sha='16c3ddecb825b3534a20c0d815f51cbe5ee95480',
    base_tree_sha='e6aeb5c23df21885d4fd8538fb2c1fd2404915b9',
    original_native_processes=0, original_accepted_new_modules=0,
    new_native_processes=0, ref_mutations=0, rows=rows)
(ROOT / 'publication_input.json').write_text(json.dumps(packet, sort_keys=True) + '\n')
print(json.dumps(dict(files=len(rows), text_input_bytes=(ROOT / 'publication_input.json').stat().st_size,
    input_sha256=sha((ROOT / 'publication_input.json').read_bytes()))))
