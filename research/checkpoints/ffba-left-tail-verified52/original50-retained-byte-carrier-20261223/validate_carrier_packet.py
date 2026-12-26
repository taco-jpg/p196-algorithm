#!/usr/bin/env python3
"""Data validation only; no proof execution or acceptance assessment."""
from pathlib import Path
import ast
import hashlib
import json

root = Path(__file__).parent
checks = []
def sha(b): return hashlib.sha256(b).hexdigest()
def read(p): return json.loads((root / p).read_bytes())
def check(n, ok):
    checks.append({'name': n, 'pass': bool(ok)})
    assert ok, n

spec = read('carrier_spec.json')
core = read('packet/authority/core613.json')
manifest = read('packet/MANIFEST.json')
request = read('packet/authority/original50_request.json')
check('fixed spec', sha((root / 'carrier_spec.json').read_bytes()) == '57c1b34a317e35c9388ece49c9cba6697555638a90f07c0ad3ec9d0cb9e25e5e')
for p, key in [('packet/authority/core613.json', 'core613_sha256'), ('packet/authority/original50_request.json', 'request_sha256'), ('packet/MANIFEST.json', 'manifest_sha256')]:
    check('exact ' + p, sha((root / p).read_bytes()) == spec[key])
old = (root / 'history/copy_original38_227.py').read_text()
new = (root / 'copy_original50.py').read_text()
check('complete unchanged copy227', sha(old.encode()) == 'b36243fa9d78c4c996d7c1b1143c8b7b905be1de30ffbdb6d19f280ead1a5349')
def bodies(s):
    return {n.name: ast.get_source_segment(s, n) for n in ast.parse(s).body if isinstance(n, ast.FunctionDef)}
ob, nb = bodies(old), bodies(new)
reuse = []
for name in ['require', 'sha', 'encoded', 'file_sha', 'canonical_local', 'member_name', 'read_pinned_json']:
    check('complete unchanged utility ' + name, ob[name] == nb[name])
    reuse.append({'name': name, 'complete_function_sha256': sha(nb[name].encode())})
wanted = {r['module']: r for r in request['required_original_pairs']}
check('exact50 module set', set(wanted) == {r['module'] for r in manifest['pairs']} and len(manifest['pairs']) == 50)
for r in manifest['pairs']:
    c = core['pairs'][r['ordinal'] - 1]
    check('accepted/request tuple ' + str(r['ordinal']), all(r[k] == c[k] == wanted[r['module']][k] for k in ['module', 'imports', 'source_sha256', 'object_sha256']))
creations = read('part_creation_receipts.json')
check('all74 parts created', len(creations) == len(spec['parts']) == 74)
for a, e in zip(creations, spec['parts']):
    check('created blob ' + e['path'], all(a[k] == e[k] for k in ['path', 'bytes', 'sha256', 'git_blob']) and a['returned_git_blob'] == e['git_blob'])
receipt = read('validation/local_copy_receipt.json')
check('sole offline copy PASS', receipt['status'] == 'PASS_BYTE_COPY_50_ONLY')
check('50 pairs and100 files', receipt['copied_pairs'] == 50 and receipt['copied_source_files'] == receipt['copied_object_files'] == 50)
check('copied byte total', receipt['selected_bytes'] == 57389511)
check('zero proof/intake/network actions', all(receipt[k] == 0 for k in ['compiler_calls', 'checker_calls', 'accepted_replays', 'original_intake_calls', 'acceptance_assessments', 'network_calls', 'original_evidence_mutations']))
check('local selected members exact', sha((root / 'validation/local_copy_members.json').read_bytes()) == receipt['selected50_manifest_sha256'])
check('no premature acceptance/readiness', receipt['new_acceptance_claim'] is False and receipt['ready_for_new_proof_gate'] is False)
check('saved Library ZIP exact', read('library_custody.json')['sha256'] == spec['archive']['sha256'])
check('literal614 authority prefix', read('current614_authority_check.json')['all_613_prior_tuples_literal'])
(root / 'reused_utility_bindings.json').write_text(json.dumps(reuse, indent=2) + '\n')
report = {'schema': 'p196-original50-author-validation/v1', 'status': 'PASS_DATA_ONLY', 'checks': checks, 'check_count': len(checks), 'provider_sha256': sha(new.encode()), 'provider_bytes': len(new.encode()), 'local_offline_copy_invocations': 1, 'accepted_proof_actions': 0}
(root / 'author_validation.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: v for k, v in report.items() if k != 'checks'}))
