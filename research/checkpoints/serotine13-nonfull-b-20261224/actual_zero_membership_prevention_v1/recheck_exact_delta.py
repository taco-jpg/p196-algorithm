"""Recheck the two exact proof-only replacements; no Lean or physical imports."""
from pathlib import Path
import hashlib, json
p = Path(__file__).resolve().parent
r = json.loads((p / 'repair_receipt.json').read_text())
for row in r['rows']:
 name = row['module'].split('.')[-1]
 old = (p / 'historical' / (name + '.lean.txt')).read_bytes()
 new = (p / 'repaired' / (name + '.lean.txt')).read_bytes()
 assert hashlib.sha256(old).hexdigest() == row['original_source_sha256']
 assert hashlib.sha256(new).hexdigest() == row['repaired_source_sha256']
 a, b = row['old_line'].encode(), row['new_line'].encode()
 assert old.count(a) == 1 and new == old.replace(a, b, 1)
 for directory, key in [('historical','original_audit_sha256'), ('audits','current_audit_sha256')]:
  audit = (p / directory / (name + '.ImportedAudit.lean.txt')).read_bytes()
  assert hashlib.sha256(audit).hexdigest() == row[key]
print('Exact two single-site source replacements and unchanged full audits verified.')
