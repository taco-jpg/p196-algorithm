from pathlib import Path
import hashlib, json

R = Path('/workspace/scratch/4b38b451f007')
BASE = R / 'nonfull_b_fourteenth_control_continuation_v4'
GATE, CI = BASE / 'gate', BASE / 'ci'
PREFIX = 'research/checkpoints/serotine13-nonfull-b-20261224/fourteenth_control_continuation_preparation_v4'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
known = set()
for path in ['nonfull_b_fourteenth_audit_continuation_v3/ci/publication_input.json',
             'nonfull_b_fourteenth_audit_continuation_release_v3/ci/publication_input.json',
             'nonfull_b_fourteenth_selective_run51693959393/publication_input.json']:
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
identity = json.loads((CI / 'accepted_three_identity_execution.json').read_text())
assert p['preparation_hold'] is True and package['source_preflight_exit'] == 0
assert identity['status'] == 'PASSED' and identity['actual_native_processes'] == 0
assert package['expected_fresh_native_stages'] == 54
(CI / 'README.md').write_text('# Remaining eighteen-module verification continuation\n\nOriginal run51693959393 remains FAILED after three interfaces completed all required verification. Profiles retains the genuine earlier compilation/replay and the current successful imported audit; Clock and GrowthDefs retain their actual three-stage passes. Their nine successful stages are not repeated.\n\nThis held packet contains only the eighteen remaining modules and35 complete-type endpoints. It changes two proof bodies by exposing initial, nextState and emit during simplification. The NongrowthPrefixControl repair addresses the observed Decidable synthesis failure; the byte-identical pattern in the unreached ComplementaryGrowthPrefix is a separately reviewed preventive repair. Statements, constants, physical ports, source coupling and all audits remain unchanged.\n\nThe accepted-three restoration helper checks the complete original receipt/source/object/audit identities, all seven successful current logs and both original historical compile/replay logs. The original failed audit and missing historical post-failed-audit object hash remain explicitly preserved. A data-only exercise against the genuine original ZIP restored exactly those three objects, with no native process, network request or other prerequisite materialization.\n\nThe original native per-target loop is unchanged. The eighteen targets require54 fresh native stages. The exact prerequisite closure is93 P196,68 established research,7 phase,1 guard and3 completed fourteenth interfaces. All159 members of the exact held archive were extracted into a fresh directory and source-preflighted successfully. This is preparation evidence, not new native acceptance. P196 remains unresolved.\n')
rows = [row('gate/' + name, GATE / name) for name in sorted(list(p['prepared_files']) + ['pins.json'])]
rows.append(row('packet.tar.gz', CI / 'packet.tar.gz'))
for local in sorted(CI.iterdir()):
    if local.is_file() and local.name not in ['packet.tar.gz', 'publication_input.json', 'publication_readback.json']:
        rows.append(row('ci/' + local.name, local))
for name in ['archive_preflight/receipt.json', 'accepted_three_identity_evidence/receipt.json']:
    rows.append(row('ci/' + name, CI / name))
for local in sorted((BASE / 'preparation').glob('*.py')):
    rows.append(row('preparation/' + local.name, local))
assert len(rows) == len({r['path'] for r in rows})
packet = dict(repository='taco-jpg/p196-algorithm', prefix=PREFIX,
    parent_sha='273116dbf2629efe1aa576d544d54a822eb23e1b',
    base_tree_sha='630158e470f51d7e6f56bc7165db60b744ec97f1',
    status='HELD_REMAINING18_WITH_THREE_ACCEPTED_INTERFACES', scope=[18, 35],
    fresh_native_stages=54, accepted_closure=[93, 68, 7, 1, 3], native_processes=0, ref_mutations=0, rows=rows)
(CI / 'publication_input.json').write_text(json.dumps(packet, sort_keys=True) + '\n')
print(json.dumps(dict(files=len(rows), reachable_blobs=sum(r['encoding']=='existing_git_blob' for r in rows),
    input_bytes=(CI / 'publication_input.json').stat().st_size,
    input_sha256=sha((CI / 'publication_input.json').read_bytes()))))
