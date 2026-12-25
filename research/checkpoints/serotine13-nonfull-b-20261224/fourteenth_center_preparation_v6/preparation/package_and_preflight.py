from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import gzip, hashlib, io, json, os, subprocess, sys, tarfile

R = Path('/workspace/scratch/4b38b451f007')
BASE = R / 'nonfull_b_fourteenth_center_continuation_v6'
GATE, CI = BASE / 'gate', BASE / 'ci'
OLD = R / 'nonfull_b_fourteenth_remaining_release_v5'
sha = lambda data: hashlib.sha256(data).hexdigest()
utc = lambda: datetime.now(timezone.utc).isoformat()

def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')

p = json.loads((GATE / 'pins.json').read_text())
assert p['preparation_hold'] is True
assert not (CI / 'packet.tar.gz').exists(), 'preserve earlier packaging attempts'
files = []
for name in sorted(list(p['prepared_files']) + ['pins.json']):
    raw = (GATE / name).read_bytes()
    if name != 'pins.json':
        assert sha(raw) == p['prepared_files'][name]
    files.append(dict(path=name, bytes=len(raw), sha256=sha(raw)))
assert {row['path'] for row in files} == {
    f.relative_to(GATE).as_posix() for f in GATE.rglob('*')
    if f.is_file() and '__pycache__' not in f.parts
}
manifest = dict(schema='p196-r13-fourteenth-center-continuation-packet-v6',
    scope=p['scope'], status='PREPARED_NATIVE_PENDING', files=files)
raw_manifest = (json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode()
(CI / 'MANIFEST.json').write_bytes(raw_manifest)
out = io.BytesIO()
with gzip.GzipFile(fileobj=out, mode='wb', mtime=0, filename='') as gz:
    with tarfile.open(fileobj=gz, mode='w') as tar:
        for row in files + [dict(path='MANIFEST.json')]:
            raw = raw_manifest if row['path'] == 'MANIFEST.json' else (GATE / row['path']).read_bytes()
            info = tarfile.TarInfo(row['path'])
            info.size = len(raw)
            info.mode = 0o644
            info.mtime = 0
            info.uid = info.gid = 0
            info.uname = info.gname = ''
            tar.addfile(info, io.BytesIO(raw))
archive = out.getvalue()
(CI / 'packet.tar.gz').write_bytes(archive)
old_record = json.loads((OLD / 'ci/release_binding.json').read_text())
workflow = (OLD / 'ci/serotine13-fourteenth-remaining-v5.yml').read_text()
for before, after in [
    ('Serotine13 remaining fourteenth interfaces', 'Serotine13 remaining fourteenth center interfaces'),
    ('fourteenth-remaining-v5', 'fourteenth-center-continuation-v6'),
    ('fourteenth_remaining_v5', 'fourteenth_center_continuation_v6'),
    ('Verify ten remaining modules 和 21 public endpoints', 'Verify seven remaining modules 和 13 public endpoints'),
    (old_record['archive_sha256'], sha(archive)),
    (old_record['manifest_sha256'], sha(raw_manifest)),
    ('archive.stat().st_size == ' + str(old_record['archive_bytes']),
     'archive.stat().st_size == ' + str(len(archive)))
]:
    assert before in workflow, before
    workflow = workflow.replace(before, after)
(CI / 'serotine13-fourteenth-center-continuation-v6.yml.txt').write_text(workflow)
package = dict(status='HELD_REMAINING_SEVEN_NATIVE_PENDING', scope=[7, 13],
    archive_bytes=len(archive), archive_sha256=sha(archive),
    manifest_sha256=sha(raw_manifest), members=len(files) + 1,
    prepared_files=len(p['prepared_files']), pins_sha256=sha((GATE / 'pins.json').read_bytes()),
    runner_sha256=sha((GATE / 'runner.py').read_bytes()), workflow_sha256=sha(workflow.encode()),
    current_accepted_closure=[93, 73, 7, 1, 3], expected_fresh_native_stages=21,
    prior_completed_dependency_stages_reused=21, newly_completed_unused_interfaces=3, earlier_fourteenth_interfaces_reused=3, new_native_processes=0, ref_mutations=0)
save(CI / 'package_receipt.json', package)

# Validate the exact tar bytes from a fresh directory, with no source-tree fallback.
packet = CI / 'materialized_packet'
packet.mkdir(exist_ok=False)
with tarfile.open(CI / 'packet.tar.gz', 'r:gz') as incoming:
    members = incoming.getmembers()
    assert len(members) == len({m.name for m in members})
    assert {m.name for m in members} == {r['path'] for r in files} | {'MANIFEST.json'}
    for member in members:
        relative = PurePosixPath(member.name)
        assert member.isfile() and not relative.is_absolute() and '..' not in relative.parts and '\\' not in member.name
        target = packet / Path(*relative.parts)
        target.parent.mkdir(parents=True, exist_ok=True)
        raw = incoming.extractfile(member).read()
        target.write_bytes(raw)
assert (packet / 'MANIFEST.json').read_bytes() == raw_manifest
for row in files:
    raw = (packet / row['path']).read_bytes()
    assert len(raw) == row['bytes'] and sha(raw) == row['sha256']
save(CI / 'archive_materialization.json', dict(status='EXACT_ARCHIVE_MATERIALIZED',
    archive_sha256=sha(archive), manifest_sha256=sha(raw_manifest), members=len(members),
    all_member_identities_match=True, external_source_fallback=False, native_processes=0))
command = [sys.executable, '-B', str(packet / 'runner.py'), '--pins', str(packet / 'pins.json'),
    '--work', str(CI / 'archive_preflight_work'), '--output', str(CI / 'archive_preflight'), '--validate-only']
env = os.environ.copy()
env.pop('GITHUB_TOKEN', None)
env['PYTHONDONTWRITEBYTECODE'] = '1'
started = utc()
result = subprocess.run(command, cwd=packet, env=env, capture_output=True, timeout=90)
finished = utc()
(CI / 'archive_preflight.stdout').write_bytes(result.stdout)
(CI / 'archive_preflight.stderr').write_bytes(result.stderr)
save(CI / 'archive_preflight_execution.json', dict(command=command, cwd=str(packet),
    started_at_utc=started, finished_at_utc=finished, exit=result.returncode,
    stdout_sha256=sha(result.stdout), stderr_sha256=sha(result.stderr),
    environment=dict(PYTHONDONTWRITEBYTECODE='1', GITHUB_TOKEN='omitted'),
    actual_native_processes=0, source_packet=str(packet)))
if result.returncode:
    print(result.stderr.decode(), file=sys.stderr)
    raise SystemExit(result.returncode)
receipt = json.loads((CI / 'archive_preflight/receipt.json').read_text())
assert receipt['status'] == 'SOURCE_PREFLIGHT_ONLY_NO_NATIVE'
assert receipt['native_processes_started'] == 0 and receipt['modules'] == receipt['steps'] == []
assert receipt['pins_sha256'] == package['pins_sha256'] and receipt['runner_sha256'] == package['runner_sha256']
assert receipt['candidate_module_count'] == 7 and receipt['audited_declaration_count'] == 13
assert receipt['exact_transitive_dependency_count'] == 177
package.update(exact_archive_source_preflight='PASSED', source_preflight_exit=0,
    source_preflight_receipt_sha256=sha((CI / 'archive_preflight/receipt.json').read_bytes()))
save(CI / 'package_receipt.json', package)
print(json.dumps(package))
