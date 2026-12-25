"""Prepare an immutable hold-only release after the owner's exact source review."""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import argparse, copy, gzip, hashlib, io, json, os, shutil, subprocess, sys, tarfile

ap = argparse.ArgumentParser()
ap.add_argument('--review-sha256', required=True)
args = ap.parse_args()
R = Path('/workspace/scratch/4b38b451f007')
HELD = R / 'nonfull_b_fourteenth_following_provenance_v2'
BASE = R / 'nonfull_b_fourteenth_following_provenance_release_v2'
GATE, CI = BASE / 'gate', BASE / 'ci'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
utc = lambda: datetime.now(timezone.utc).isoformat()

def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')

review = HELD / 'ci/root_original93_repair_review.json'
assert review.is_file() and sha(review.read_bytes()) == args.review_sha256
assert not BASE.exists(), 'preserve any earlier release attempt'
old = json.loads((HELD / 'gate/pins.json').read_text())
held_package = json.loads((HELD / 'ci/package_receipt.json').read_text())
assert old['preparation_hold'] is True and held_package['source_preflight_exit'] == 0
assert held_package['scope'] == [21, 43] and held_package['current_accepted_closure'] == [93, 68, 7, 1]
GATE.parent.mkdir()
shutil.copytree(HELD / 'gate', GATE, ignore=shutil.ignore_patterns('__pycache__'))
CI.mkdir()
p = copy.deepcopy(old)
p['preparation_hold'] = False
save(GATE / 'pins.json', p)
assert {k for k in p if p[k] != old[k]} == {'preparation_hold'}
shutil.copyfile(review, CI / 'root_original93_repair_review.json')
shutil.copyfile(HELD / 'ci/root_original93_repair_review.py', CI / 'root_original93_repair_review.py')
shutil.copyfile(HELD / 'ci/publication_readback.json', CI / 'held_publication_readback.json')
for name in ['package_receipt.json', 'archive_materialization.json',
             'archive_preflight_execution.json', 'archive_preflight.stdout', 'archive_preflight.stderr']:
    shutil.copyfile(HELD / 'ci' / name, CI / ('held_' + name))
shutil.copyfile(HELD / 'ci/archive_preflight/receipt.json', CI / 'held_archive_preflight_receipt.json')

files = []
for name in sorted(list(p['prepared_files']) + ['pins.json']):
    raw = (GATE / name).read_bytes()
    if name != 'pins.json':
        assert raw == (HELD / 'gate' / name).read_bytes() and sha(raw) == p['prepared_files'][name]
    files.append(dict(path=name, bytes=len(raw), sha256=sha(raw)))
old_manifest = json.loads((HELD / 'ci/MANIFEST.json').read_text())
manifest = copy.deepcopy(old_manifest)
manifest['files'] = files
for before, after in zip(old_manifest['files'], files):
    assert before['path'] == after['path']
    assert before == after or before['path'] == 'pins.json'
raw_manifest = (json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode()
(CI / 'MANIFEST.json').write_bytes(raw_manifest)
out = io.BytesIO()
with gzip.GzipFile(fileobj=out, mode='wb', mtime=0, filename='') as gz:
    with tarfile.open(fileobj=gz, mode='w') as tar:
        for row in files + [dict(path='MANIFEST.json')]:
            raw = raw_manifest if row['path'] == 'MANIFEST.json' else (GATE / row['path']).read_bytes()
            info = tarfile.TarInfo(row['path'])
            info.size, info.mode, info.mtime = len(raw), 0o644, 0
            info.uid = info.gid = 0
            info.uname = info.gname = ''
            tar.addfile(info, io.BytesIO(raw))
archive = out.getvalue()
(CI / 'packet.tar.gz').write_bytes(archive)
workflow = (HELD / 'ci/serotine13-fourteenth-following-provenance.yml.txt').read_text()
for before, after in [(held_package['archive_sha256'], sha(archive)),
    (held_package['manifest_sha256'], sha(raw_manifest)),
    ('archive.stat().st_size == ' + str(held_package['archive_bytes']),
     'archive.stat().st_size == ' + str(len(archive)))]:
    assert before in workflow
    workflow = workflow.replace(before, after)
(CI / 'serotine13-fourteenth-following-provenance.yml').write_text(workflow)
packet = CI / 'materialized_packet'
packet.mkdir()
with tarfile.open(CI / 'packet.tar.gz', 'r:gz') as incoming:
    members = incoming.getmembers()
    assert len(members) == len({m.name for m in members})
    assert {m.name for m in members} == {r['path'] for r in files} | {'MANIFEST.json'}
    for member in members:
        relative = PurePosixPath(member.name)
        assert member.isfile() and not relative.is_absolute() and '..' not in relative.parts and '\\' not in member.name
        target = packet / Path(*relative.parts)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(incoming.extractfile(member).read())
assert (packet / 'MANIFEST.json').read_bytes() == raw_manifest
for row in files:
    raw = (packet / row['path']).read_bytes()
    assert len(raw) == row['bytes'] and sha(raw) == row['sha256']
save(CI / 'archive_materialization.json', dict(status='EXACT_RELEASE_ARCHIVE_MATERIALIZED',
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
    environment=dict(PYTHONDONTWRITEBYTECODE='1', GITHUB_TOKEN='omitted'), actual_native_processes=0))
if result.returncode:
    print(result.stderr.decode(), file=sys.stderr)
    raise SystemExit(result.returncode)
receipt = json.loads((CI / 'archive_preflight/receipt.json').read_text())
assert receipt['status'] == 'SOURCE_PREFLIGHT_ONLY_NO_NATIVE' and receipt['native_processes_started'] == 0
assert receipt['modules'] == receipt['steps'] == [] and receipt['preparation_hold'] is False
assert receipt['candidate_module_count'] == 21 and receipt['audited_declaration_count'] == 43
assert receipt['exact_transitive_dependency_count'] == 169
binding = dict(status='REVIEWED_HOLD_ONLY_RELEASE_NATIVE_PENDING', scope=[21, 43],
    current_accepted_closure=[93, 68, 7, 1], root_review_sha256=args.review_sha256,
    held_parent=json.loads((CI / 'held_publication_readback.json').read_text())['commit'],
    held_pins_sha256=sha((HELD / 'gate/pins.json').read_bytes()),
    release_pins_sha256=sha((GATE / 'pins.json').read_bytes()),
    unchanged_prepared_inputs=len(p['prepared_files']), source_and_operational_delta='preparation_hold true to false only',
    archive_bytes=len(archive), archive_sha256=sha(archive), manifest_sha256=sha(raw_manifest),
    members=len(members), runner_sha256=sha((GATE / 'runner.py').read_bytes()),
    workflow_sha256=sha(workflow.encode()), source_preflight_exit=0,
    source_preflight_receipt_sha256=sha((CI / 'archive_preflight/receipt.json').read_bytes()),
    new_native_processes=0, ref_mutations=0)
save(CI / 'release_binding.json', binding)
print(json.dumps(binding))
