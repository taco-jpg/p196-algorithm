from pathlib import Path
import hashlib, json

R = Path('/workspace/scratch/4b38b451f007')
BASE = R / 'nonfull_b_fourteenth_audit_continuation_v3'
GATE, CI = BASE / 'gate', BASE / 'ci'
PREFIX = 'research/checkpoints/serotine13-nonfull-b-20261224/fourteenth_audit_continuation_preparation_v3'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
known = set()
for path in ['nonfull_b_fourteenth_following_provenance_v2/ci/publication_input.json',
             'nonfull_b_fourteenth_following_provenance_release_v2/ci/publication_input.json',
             'nonfull_b_fourteenth_provenance_run51691883935/publication_input.json']:
    known.update(row['git_blob'] for row in json.loads((R / path).read_text())['rows'])

def row(path, local):
    raw = local.read_bytes()
    blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    result = dict(path=PREFIX + '/' + path, relative_path=path, local=str(local),
        bytes=len(raw), sha256=sha(raw), git_blob=blob)
    if blob in known:
        result['encoding'] = 'existing_git_blob'
    elif path.endswith('.tar.gz'):
        result['encoding'] = 'base64'
    else:
        result.update(encoding='utf-8', content=raw.decode())
    return result

p = json.loads((GATE / 'pins.json').read_text())
package = json.loads((CI / 'package_receipt.json').read_text())
identity = json.loads((CI / 'partial_identity_execution.json').read_text())
assert p['preparation_hold'] is True and package['source_preflight_exit'] == 0
assert identity['status'] == 'PASSED' and identity['actual_native_processes'] == 0
assert package['expected_fresh_native_stages'] == 61
(CI / 'README.md').write_text('''# Selective continuation after original imported-audit failure

The original run51691883935 remains FAILED. Its first mathematical module strictly compiled and its exact203224-byte object8be391d6 passed the official checker. The separate imported audit failed on three unused Pi binder labels. No new module completed all three gates in that run.

This held packet preserves all21 mathematical sources and43 complete theorem types. It changes only six unused binder labels across the first two audit files: the observed Profiles failure and the same-pattern unrun Clock audit. Warnings-as-errors stays enabled.

The new helper binds the exact original failed receipt, pins, runner, source, both audits, three logs and original saved object. It requires the genuine0/0/1 native exits, preserves the absent post-failed-audit object hash, and restores the original object by byte identity. An actual data-only exercise against the complete original ZIP passed without native processes, network calls or old dependency copies.

The first target runs only its corrected imported audit. The remaining20 targets retain the original compile/replay/audit code. Exactly61 fresh native processes are required:20 compilations,20 official replays and21 imported audits. The new first-module status explicitly attributes compilation/replay to the original run and the audit to the continuation. The169 accepted prerequisites are unchanged and receive no native repeats.

The exact152-member archive was extracted into a fresh directory and its source preflight passed with native0. Native acceptance remains pending, the packet is held, no ref is changed, and P196 remains unresolved.
''')
rows = [row('gate/' + name, GATE / name) for name in sorted(list(p['prepared_files']) + ['pins.json'])]
rows.append(row('packet.tar.gz', CI / 'packet.tar.gz'))
for local in sorted(CI.iterdir()):
    if local.is_file() and local.name not in ['packet.tar.gz', 'publication_input.json', 'publication_readback.json']:
        rows.append(row('ci/' + local.name, local))
for name in ['archive_preflight/receipt.json', 'partial_identity_evidence/receipt.json']:
    rows.append(row('ci/' + name, CI / name))
for local in sorted((BASE / 'preparation').glob('*.py')):
    rows.append(row('preparation/' + local.name, local))
assert len(rows) == len({r['path'] for r in rows})
packet = dict(repository='taco-jpg/p196-algorithm', prefix=PREFIX,
    parent_sha='1b8aa5330a1ba0b329b0334bf6ab7367d61a6b3b',
    additional_parent_shas=['9970e5ce4cee00a28454362b74408379ed610031'],
    base_tree_sha='bba80b2caad0dcd7a32146dac8329a365c7a017e',
    status='HELD_SELECTIVE_COMPILE_REPLAY_REUSE_WITH_FRESH_AUDIT', scope=[21, 43],
    fresh_native_stages=61, accepted_closure=[93, 68, 7, 1], native_processes=0, ref_mutations=0, rows=rows)
(CI / 'publication_input.json').write_text(json.dumps(packet, sort_keys=True) + '\n')
print(json.dumps(dict(files=len(rows), reachable_blobs=sum(r['encoding']=='existing_git_blob' for r in rows),
    input_bytes=(CI / 'publication_input.json').stat().st_size,
    input_sha256=sha((CI / 'publication_input.json').read_bytes()))))
