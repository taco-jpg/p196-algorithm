import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path.cwd() / 'tools'))
import migration_reference_rewrite as references
import research_catalog

def git(*args):
    return subprocess.check_output(['git', *args])

base = sys.argv[1]
rows = json.loads(Path(sys.argv[2]).read_text())
moves = {old: new for old, new, _, _ in rows}
known = frozenset(git('ls-tree', '-r', '--name-only', '-z', base).decode().split('\0')) - {''}
paths = frozenset(git('ls-files', '-z').decode().split('\0')) - {''}
ledger_path = Path('docs/audit/preservation_changes.json')
ledger = json.loads(ledger_path.read_bytes())
reviews = {entry['path']: entry for entry in ledger['changes']}
with Path('docs/audit/original-tree.tsv').open(newline='') as source:
    baseline = {entry['original_path']: entry for entry in csv.DictReader(source, delimiter='\t')}

def baseline_original(current):
    matches = []
    for mapping in ledger['path_mappings']:
        prefix = mapping['current_prefix']
        if current.startswith(prefix):
            original = mapping['original_prefix'] + current[len(prefix):]
            if original in baseline:
                matches.append(original)
    if current in baseline:
        matches.append(current)
    if len(set(matches)) > 1:
        raise ValueError('Ambiguous baseline provenance for ' + current)
    return matches[0] if matches else None

def blob(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()

def replace(path, old, new):
    if old == new:
        return
    name = path.as_posix()
    original = baseline_original(name)
    if original:
        entry = reviews.get(original)
        old_digest = hashlib.sha256(old).hexdigest()
        old_blob = blob(old)
        original_blob = baseline[original]['git_blob_sha1']
        if entry is None:
            if old_blob != original_blob:
                raise ValueError('Unreviewed earlier edit of ' + name)
            entry = {'path': original, 'original_git_blob': original_blob}
            ledger['changes'].append(entry)
            reviews[original] = entry
        elif entry.get('current_path', original) != name or entry['current_sha256'] != old_digest:
            raise ValueError('Existing preservation entry mismatch for ' + name)
        prior = dict(current_path=name, current_sha256=old_digest, retained_snapshot=base,
                     retained_git_blob=old_blob, reason='Retain exact pre-relocation text in the parent tree.')
        entry.setdefault('review_history', []).append(prior)
        entry['current_path'] = name
        entry['current_sha256'] = hashlib.sha256(new).hexdigest()
        reason = 'Update navigation to byte-identical report and result sources after subject relocation.'
        entry['reason'] = (entry.get('reason', '') + ' ' + reason).strip()
    path.write_bytes(new)
    print('Reference update', name)

table = references.MoveTable(moves)
generated = {str(path) for path in research_catalog.OUTPUTS} | {
    'docs/audit/reference_audit.json', 'docs/audit/external_links.tsv',
    'docs/audit/checkpoint_inventory.tsv', 'docs/audit/checkpoint_audit.json',
    'docs/audit/frozen_source_map.tsv',
}
metadata = 'docs/catalog/coverage_annotations.json'
by_destination = {new: old for old, new in moves.items()}
needles = tuple(Path(name).name.encode() for name in moves)
for name in sorted(paths - generated):
    original = by_destination.get(name, name)
    if name == metadata:
        path = Path(name)
        old = path.read_bytes()
        new = old
        for before, after in moves.items():
            new = new.replace(json.dumps(before).encode(), json.dumps(after).encode())
        json.loads(new)
        replace(path, old, new)
        continue
    if references.skip_reason(original, name):
        continue
    path = Path(name)
    if not path.is_file() or path.is_symlink():
        continue
    old = path.read_bytes()
    if name not in by_destination and not any(needle in old for needle in needles):
        continue
    rewritten, hunks = references.rewrite_bytes(old, original, name, table, known)
    if name in by_destination and hunks:
        raise ValueError('Reviewed document must move byte-for-byte: ' + name)
    if hunks:
        replace(path, old, rewritten)
ledger_path.write_text(json.dumps(ledger, indent=2, ensure_ascii=True) + '\n')
for old, new, expected, mode in rows:
    row = git('ls-tree', base, '--', old).decode().split()
    assert row[:3] == [mode, 'blob', expected], (old, row)
    assert not Path(old).exists()
    assert blob(Path(new).read_bytes()) == expected
    assert ('100755' if Path(new).stat().st_mode & 0o100 else '100644') == mode
print('Verified', len(rows), 'exact moves with original blob and mode')

