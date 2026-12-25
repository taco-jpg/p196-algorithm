#!/usr/bin/env python3
"""Apply only the three independently reviewed predictive source deltas."""
import difflib, hashlib, json
from datetime import datetime, timezone
from pathlib import Path
here = Path(__file__).resolve().parent
gate = here.parent / 'gate'
payload = json.loads((here / 'approved_membership_deltas.json').read_bytes())
pins = json.loads((gate / 'pins.json').read_bytes())
sha = lambda data: hashlib.sha256(data).hexdigest()
records = []
for change in payload['rows']:
    row = next(r for r in pins['modules'] if r['module'] == change['module'])
    path = gate / row['source_file']
    before = path.read_bytes()
    after = change['candidate'].encode()
    assert sha(before) == row['source_sha256'] == change['original_source_sha256']
    assert before.decode().count(change['old_line']) == 1
    assert before.decode().replace(change['old_line'], change['new_line'], 1).encode() == after
    assert after.decode().replace(change['new_line'], change['old_line'], 1).encode() == before
    assert sha(after) == change['repaired_source_sha256']
    assert sha((gate / row['audit_file']).read_bytes()) == row['audit_sha256'] == change['current_audit_sha256']
    name = change['module'].split('.')[-1]
    original = gate / 'source_reviews/predictive_membership/original' / (name + '.lean.txt')
    original.parent.mkdir(parents=True, exist_ok=True)
    assert not original.exists()
    original.write_bytes(before)
    diff = ''.join(difflib.unified_diff(before.decode().splitlines(True), after.decode().splitlines(True),
        fromfile='original/' + name + '.lean.txt', tofile='repaired/' + name + '.lean.txt'))
    diff_path = gate / 'source_reviews/predictive_membership' / (name + '.diff')
    diff_path.write_text(diff)
    path.write_bytes(after)
    row['source_bytes'], row['source_sha256'] = len(after), sha(after)
    row['predictive_source_repair'] = {k: change[k] for k in [
        'carrier', 'original_source_sha256', 'repaired_source_sha256', 'old_line', 'new_line']}
    row['predictive_source_repair']['observed_native_failure_of_this_module'] = False
    for f in [original, diff_path, path]:
        pins['prepared_files'][str(f.relative_to(gate))] = sha(f.read_bytes())
    records.append({'module': row['module'], 'old_sha256': sha(before), 'new_sha256': sha(after),
        'audit_sha256': row['audit_sha256'], 'all_other_bytes_unchanged': True,
        'observed_native_failure_of_this_module': False, 'carrier': change['carrier']})
receipt = {'status': 'EXACT_THREE_REVIEWED_DELTAS_APPLIED_NATIVE_PENDING',
    'finished_at_utc': datetime.now(timezone.utc).isoformat(), 'records': records,
    'new_modules': 15, 'new_endpoints': 35, 'proof_native_processes': 0}
rp = gate / 'source_reviews/predictive_membership/applied_receipt.json'
rp.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
pins['prepared_files'][str(rp.relative_to(gate))] = sha(rp.read_bytes())
pins['scope']['predictive_membership_source_corrections'] = 3
pins['scope']['candidate_previous_native_failure_claimed'] = False
(gate / 'pins.json').write_text(json.dumps(pins, indent=2, sort_keys=True) + '\n')
(here / 'source_delta_application_receipt.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
print(json.dumps({'status': receipt['status'], 'source_hashes': [r['new_sha256'] for r in records]}))
