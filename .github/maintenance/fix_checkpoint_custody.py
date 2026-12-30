"""Keep checkpoint audits bound to original bytes after subject and duplicate moves."""
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys

base = sys.argv[1]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest()


def write_record(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


navigation = 'calculation/new_structures/X07RenewalSearch20261221/README.md'
record_path = Path('docs/audit/documentation_translation_provenance.json')
record = json.loads(record_path.read_bytes())
document = record['documents'][navigation]
old = subprocess.check_output(['git', 'show', f'{base}:{navigation}'])
new = Path(navigation).read_bytes()
assert document['current'] == dict(bytes=len(old), sha256=digest(old))
assert old.count(b'../../../reports/X07RenewalSearch20261221.md') == 1
assert new == old.replace(b'../../../reports/X07RenewalSearch20261221.md',
                          b'../../../reports/dynamics/repunit-quotients/repeatability-searches-2026-12-21.md')
document['current'] = dict(bytes=len(new), sha256=digest(new))
write_record(record_path, record)

tool = Path('tools/audit_checkpoints.py')
before = tool.read_bytes()
body = before.decode()
anchor = '    def check(manifest, target, expected=None, expected_bytes=None, historical=None, role="file", snapshot=None,\n'
startup = '''    restored_controls = {}
    control_archive = ROOT / "docs/history/research/orbit196/first-palindrome/native-runtime-controls.json"
    if control_archive.is_file():
        archived = json.loads(control_archive.read_bytes())
        if archived.get("schema") != "p196-git-restoration-v1" or not _digest(archived.get("source_commit"), 40):
            raise ValueError("Invalid archived runtime control declaration")
        for group in archived["files"]:
            retained = group["canonical"]
            if not _safe_relative(retained):
                raise ValueError("Unsafe retained runtime control path")
            provider = ROOT / retained
            if not provider.is_file() or provider.is_symlink() or not provider.resolve().is_relative_to(ROOT):
                raise ValueError("Missing original runtime control provider: " + retained)
            retained_bytes = provider.read_bytes()
            header = b"blob " + str(len(retained_bytes)).encode() + bytes(1)
            retained_blob = hashlib.sha1(header + retained_bytes).hexdigest()
            retained_mode = "100755" if provider.stat().st_mode & 0o100 else "100644"
            if (retained_blob, len(retained_bytes), retained_mode) != (group["git_blob"], group["bytes"], group["mode"]):
                raise ValueError("Exact retained runtime control identity differs: " + retained)
            for path in group["restore_paths"]:
                if not _safe_relative(path) or path in restored_controls or path == retained:
                    raise ValueError("Invalid duplicate restoration path: " + path)
                restored_controls[path] = (provider, archived["source_commit"])

'''
lookup = '        row = {"manifest": manifest, "declared_path": historical or target, "role": role}\n'
resolution = '''        if candidate.is_relative_to(ROOT) and not candidate.exists():
            original = candidate.relative_to(ROOT).as_posix()
            archived_control = restored_controls.get(original)
            if archived_control is not None:
                candidate, original_snapshot = archived_control
                historical = historical or target
                row["restoration_source_commit"] = original_snapshot
                row["historical_restore_path"] = original
'''
assert body.count(anchor) == body.count(lookup) == 1
body = body.replace(anchor, startup + anchor).replace(lookup, lookup + resolution)
compile(body, str(tool), 'exec')
tool.write_text(body)

with Path('docs/audit/original-tree.tsv').open(newline='') as stream:
    originals = {row['original_path']: row for row in csv.DictReader(stream, delimiter='\t')}
if str(tool) in originals:
    ledger_path = Path('docs/audit/preservation_changes.json')
    ledger = json.loads(ledger_path.read_bytes())
    original = originals[str(tool)]['git_blob_sha1']
    reviewed = next((row for row in ledger['changes'] if row['path'] == str(tool)), None)
    if reviewed is None:
        assert blob(before) == original
        reviewed = {'path': str(tool), 'original_git_blob': original}
        ledger['changes'].append(reviewed)
    else:
        assert reviewed.get('current_path', str(tool)) == str(tool)
        assert reviewed['current_sha256'] == digest(before)
    reviewed['current_path'] = str(tool)
    reviewed['current_sha256'] = digest(tool.read_bytes())
    reviewed['reason'] = (reviewed.get('reason', '') +
        ' Audit retired duplicate runtime files through their byte-identical retained providers.').strip()
    write_record(ledger_path, ledger)
