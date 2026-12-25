"""Preserve verified original artifacts without proof execution or source mutation."""
from pathlib import Path
import hashlib
import json
import os
import errno
import shutil

R = Path('/workspace/scratch/41adaf5a294f/post_v13_defect_delta/saved20282_binding')
O = R/'result_artifact'
P = O/'publication'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sh(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def retain(source, name):
    target = P/name
    need(source.is_file() and not source.is_symlink(), 'Exact regular input required')
    target.parent.mkdir(parents=True, exist_ok=True)
    need(not target.exists(), 'Preserve an existing publication payload')
    try:
        os.link(source, target)
    except OSError as error:
        if error.errno != errno.EXDEV:
            raise
        with source.open('rb') as incoming, target.open('xb') as outgoing:
            shutil.copyfileobj(incoming, outgoing)
    need(sh(source) == sh(target), 'Retained payload identity')


need(not P.exists(), 'Publication has already been prepared')
need(sh(O/'readback.json') == 'db06346d637a35a54cc120ff80b8049d6ca3fd22311f4464f8e0ca2d6e69cf37',
     'Exact actual readback')
rb = json.loads((O/'readback.json').read_bytes())
need(rb['status'] == 'PASS_ORIGINAL_TWO_MODULE_SIX_ENDPOINT_ACCEPTANCE' and
     rb['new_modules'] == 2 and rb['new_endpoint_audits'] == 6 and rb['new_saved_ids'] == [20282],
     'Actual new proof scope')
need(sh(O/'verified_evidence/primary_receipt.json') == rb['primary_receipt_sha256'] ==
     '157bf216f9e6afb3f8e07f627d0bb6bd438323f69a2468ff191ab41f59ba371c', 'Exact primary receipt')
v = O/'verified_evidence'
for row in rb['modules']:
    module = row['module']
    short = module.rsplit('.', 1)[1]
    source = v/'workspace/scratch/41adaf5a294f/post_v13_defect_delta/local_lean'/Path(*module.split('.'))
    retain(source.with_suffix('.lean'), short+'/source.lean')
    retain(source.with_suffix('.olean'), short+'/module.olean')
    for kind in ['compile', 'official']:
        path = v/row[kind+'_receipt'].lstrip('/')
        need(sh(path) == row[kind+'_receipt_sha256'], 'Original stage receipt')
        for file in sorted(path.parent.iterdir()):
            if file.is_file() and file.name != 'module.olean':
                retain(file, short+'/'+kind+'/'+file.name)
retain(O/'verified_evidence/primary_receipt.json', 'primary_receipt.json')
for name in ['readback.json', 'artifact_inventory.json', 'artifact_metadata.json',
             'run_metadata.completed.json', 'job_metadata.completed.json', 'original_job.log',
             'verify_original_artifact.py', 'readback_derivation.json', 'library_receipt.json',
             'library_metadata_readback.json', 'library_metadata_readback.tool.json',
             'original_download_receipt.json', 'metadata_write_failure.json']:
    retain(O/name, name)
for name in ['prepare_result_publication.py', 'first_activation.json',
             'final_dispatch_readback.json', 'dispatch.json']:
    retain(R/name, 'preparation/'+name)
retain(R/'reviews/operational_independent_review.json', 'reviews/operational_review.json')
retain(R/'packet/reviews/source_independent_review.json', 'reviews/source_review.json')
retain(O/'publication_preparer_derivation.json', 'preparation/publication_preparer_derivation.json')
for directory in ['history', 'intake_history']:
    for file in sorted((O/directory).rglob('*')):
        if file.is_file():
            retain(file, directory+'/'+str(file.relative_to(O/directory)))
readme = '''# Original saved action 20282 — first verification accepted

Two new Lean modules 和 six exact endpoint audits passed in original run
51711968200, job159858006504, attempt1, source89b580ee60a0edba0cf4f66d0bb48f3a79fee2a1.
Both strict compiles, same-object official kernel replays, 和 imported axiom
audits returned0. Only propext 和 Quot.sound occur in the six endpoint audits.

The original action20282, learned index819, keeps clause[-5773,-3837,5020],
all183 original ordered initial hints, 和 separate deletion 20282 d 18212 0.
SavedRup20282Literal reuses accepted SavedRup20279Literal through the fixed
zero-based variable map3770→3836,5283→5772,5338→5772. One additional mapped
donor clause is a proved tautology. This is application-specific transport
of the accepted literal theorem; no new RUP or solver calculation occurred.
SavedRup20282Original binds the exact saved local formula 和 original
compactCore consequence.

Exported namespaces:
- Agent104.DFASafety.Native22Refutation.SavedRup20282Literal: literal_unsat
- Agent104.DFASafety.Native22Refutation.SavedRup20282Original:
  formula_exact, local_unsat, hint_indices_exact, hint_indices_initial,
  compactCore_entails

All46 protected accepted pairs remain unchanged. The literal replay has
exactly two P196 modules; the original binding has the exact38-module
source/object closure, including36 prior imports 和 the two new modules.

Original ZIP: P196_Saved20282_First_Gate_51711968200.zip,9893220B,
SHA256 d5fe53f20358dd83b00abaa60c69ebe70a126ee8e3c0bc0bb34921364aff36a0.
Library libfile_5097b832fae08191b8732b13e97b06f4 version0 retains the
unchanged original artifact. The sole artifact intake read bytes, receipts,
hashes 和 logs only. The prior metadata write failed before its first file
because workspace storage was full; that incident is preserved. The
result directory is backed by /tmp with its original workspace path retained.

The full original saved Native22 refutation remains UNPROVED. P196 remains
UNRESOLVED. This isolated result makes no new generic state bound or
canonical-main publication claim. No accepted proof was repeated.
'''
(P/'README.md').write_text(readme)
files = []
for p in sorted(P.rglob('*')):
    if p.is_file():
        raw = p.read_bytes()
        files.append({'path': str(p.relative_to(P)), 'bytes': len(raw), 'sha256': sh(p),
                      'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
                      'encoding': 'base64' if p.suffix == '.olean' else 'utf-8'})
manifest = {'schema': 'p196-saved20282-accepted-result-publication-v1',
            'status': 'FULL_PASS_TWO_MODULES_SIX_ENDPOINTS',
            'verification_source': rb['source_commit'], 'original_run_id': rb['run_id'],
            'original_artifact_id': rb['artifact_id'], 'primary_receipt_sha256': rb['primary_receipt_sha256'],
            'readback_sha256': sh(O/'readback.json'), 'library': json.loads((O/'library_metadata_readback.json').read_bytes()),
            'files': files, 'full_saved_refutation': 'UNPROVED', 'p196_status': 'UNRESOLVED',
            'old_proof_replays': 0, 'new_RUP_checks': 0, 'local_proof_calls': 0}
with (O/'publication_manifest.json').open('x') as f:
    f.write(json.dumps(manifest, indent=2, sort_keys=True)+'\n')
retain(O/'publication_manifest.json', 'publication_manifest.json')
print(json.dumps({'status': manifest['status'], 'files': len(files)+1,
                  'payload_bytes': sum(x['bytes'] for x in files)+(P/'publication_manifest.json').stat().st_size,
                  'manifest_sha256': sh(O/'publication_manifest.json'), 'proof_calls': 0}))
