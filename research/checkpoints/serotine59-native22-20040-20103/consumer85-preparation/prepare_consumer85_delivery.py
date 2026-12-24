#!/usr/bin/env python3
"""Freeze the exact Consumer85 packet and unlaunched workflow."""
from pathlib import Path
import ast
import copy
import gzip
import hashlib
import io
import json
import tarfile
import yaml
BASE = Path(__file__).resolve().parents[1]
ROOT = BASE / 'consumer85_ci'
OUT = BASE / 'consumer85_delivery'
OUT.mkdir(exist_ok=True)
REPO = 'research/checkpoints/serotine59-native22-20040-20103'
WORKFLOW_PATH = '.github/workflows/research-serotine59-native22-consumer85.yml'
BRANCH = 'research/serotine59-native22-verify-20261224'


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def row(path):
    raw = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'bytes': len(raw), 'sha256': sha(raw)}


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


excluded = {'intake.json', 'CONTENTS.json', 'SOURCE_REVIEW.json', 'programs/run_consumer85_ci.py'}
files = [row(path) for path in sorted(ROOT.rglob('*'))
         if path.is_file() and str(path.relative_to(ROOT)) not in excluded]
assert len({x['path'] for x in files}) == len(files)
plan = {'schema': 'p196-r59-consumer85-intake-v1',
    'status': 'SOURCE_ONLY_ACTUAL_PREREQUISITES_BOUND_NOT_NATIVE_EXECUTED',
    'new_modules': 3, 'public_endpoints': 85, 'foundation_module_count': 45,
    'foundation_file_count': 114, 'per_target_import_file_counts': [114, 116, 118],
    'frozen_files': files,
    'external_intakes': {
        'support': {'repository_path': REPO + '/portable_local37_ci.tar.gz',
            'sha256': '6260bf8fb231143cebe62b71745b14f36405c1f6f3b500ce16513a84cb7a586b',
            'bytes': 1060138, 'members': 74,
            'contents_sha256': '6306a288c1f554a35253522afb02bb2a9a1e78d0e66d7345e6bd9cf0de7a409e'},
        'remaining27': {'repository_path': REPO + '/remaining27_accepted_ci.tar.gz',
            'sha256': '519ac66a063a7c127f2bbf8b1a25e0bc630fecb6758399d9f550e91d49455be8',
            'bytes': 324692, 'members': 25,
            'contents_sha256': '4e238ee36c46d1ac945b7dad54c97f1cb79eec27ef1ab1e0d8442e41a03c5f87'}},
    'accepted_originalbindings37_package': {
        'repository_path': REPO + '/accepted-originalbindings37/P196_Serotine59_OriginalBindings37_Accepted_51658666579.tar.gz',
        'bytes': 1031638, 'sha256': 'bc27ab91db4ff4130e2d212b8a6239fda7da38c9fbbbbf3fde005963aff60dcc'},
    'limits': {'address_space_bytes': 8 * 1024**3, 'wall_seconds_per_stage': 1200,
               'cpu_seconds_per_stage': 1200, 'threads': 1, 'cpu_affinity_count': 1,
               'stack_bytes': 64 * 1024**2},
    'source_permission': 'Only the three frozen consumers may receive new native gates; accepted dependencies remain unchanged.',
    'retirement_precondition': 'Old Local37, OriginalBindings37, Core37 and Remaining27 push triggers must be retired before activation.',
    'publication_or_native_execution_by_this_preparation': False}
write_json(ROOT / 'intake.json', plan)
intake_pin = sha((ROOT / 'intake.json').read_bytes())
driver = (ROOT / 'programs/run_consumer85_ci.py.in').read_text().replace('@@INTAKE_SHA256@@', intake_pin)
assert '@@' not in driver
ast.parse(driver)
(ROOT / 'programs/run_consumer85_ci.py').write_text(driver)
for path in ROOT.rglob('*.py'):
    ast.parse(path.read_text())
write_json(ROOT / 'SOURCE_REVIEW.json', {'status': 'SOURCE_ONLY_PARSING_COMPLETE',
    'new_modules': 3, 'public_endpoints': 85, 'original_source_hashes': [
        'abd8007c0580b4a768d9af0999f6f2ab96d113d8516149567a78214bc6e93873',
        'a74c9551cf1c6fcfe45a9b2030a59f3ba5f35d39bcde4ce6150364fef4607cc9',
        '3eb9b34bf785d876796213e83536a230c00293de654488e9ddabaf86cb101b1f'],
    'engine_derivation': json.loads((ROOT / 'engine_derivation.json').read_bytes()),
    'source_permissions': 'No new source generation, native process, ref action, or dispatch.',
    'native_executions': 0, 'source_review_only': True})
write_json(ROOT / 'CONTENTS.json', {'schema': 'p196-r59-consumer85-package-contents-v1',
    'files': [row(path) for path in sorted(ROOT.rglob('*'))
              if path.is_file() and str(path.relative_to(ROOT)) != 'CONTENTS.json']})
payload = io.BytesIO()
with gzip.GzipFile(fileobj=payload, mode='wb', mtime=0, filename='') as compressed:
    with tarfile.open(fileobj=compressed, mode='w') as archive:
        for path in sorted(ROOT.rglob('*')):
            if path.is_file():
                raw = path.read_bytes()
                member = tarfile.TarInfo(str(path.relative_to(ROOT)))
                member.size, member.mode, member.mtime = len(raw), 0o444, 0
                archive.addfile(member, io.BytesIO(raw))
archive_raw = payload.getvalue()
(OUT / 'consumer85_ci.tar.gz').write_bytes(archive_raw)
archive_pin = sha(archive_raw)
contents_pin = sha((ROOT / 'CONTENTS.json').read_bytes())
member_count = len([p for p in ROOT.rglob('*') if p.is_file()])

old = yaml.safe_load((BASE / 'original_bindings37_delivery/original_bindings37_standalone.yml').read_text())
old_steps = old['jobs']['originalbindings37']['steps']
workflow = copy.deepcopy(old)
workflow['name'] = 'research-serotine59-native22-consumer85'
workflow['on']['push'] = {'branches': [BRANCH], 'paths': [REPO + '/consumer85_ci.tar.gz', WORKFLOW_PATH]}
workflow['on']['workflow_dispatch']['inputs']['authorization_reference']['description'] = 'Root coordination reference for this reviewed three-consumer continuation'
workflow['on']['workflow_dispatch']['inputs']['reuse_artifact_id']['description'] = 'Optional previous exact Consumer85 chain artifact ID'
workflow['concurrency'] = {'group': 'p196-serotine59-native22-consumer85-abd8007c-3eb9b34b', 'cancel-in-progress': False}
job = {'runs-on': 'ubuntu-24.04', 'timeout-minutes': 225,
    'env': {'LEAN_NUM_THREADS': '1', 'PYTHONDONTWRITEBYTECODE': '1',
        'P196_ARCHIVE_REL': REPO + '/consumer85_ci.tar.gz', 'P196_ARCHIVE_SHA256': archive_pin,
        'P196_ARCHIVE_BYTES': len(archive_raw), 'P196_CONTENTS_SHA256': contents_pin,
        'P196_MEMBER_COUNT': member_count, 'P196_INTAKE_SHA256': intake_pin,
        'P196_AUTHORIZATION_REFERENCE': "${{ inputs.authorization_reference || format('root-coordinated reviewed Consumer85 continuation {0}', github.sha) }}",
        'P196_REUSE_ARTIFACT_ID': '${{ inputs.reuse_artifact_id }}', 'P196_REUSE_RUN_ID': '${{ inputs.reuse_run_id }}'},
    'steps': []}
steps = job['steps']
init = copy.deepcopy(old_steps[0])
init['name'] = 'Initialize retained three-consumer evidence'
init['run'] = init['run'].replace('p196-originalbindings37', 'p196-consumer85')
steps.append(init)
checkout = copy.deepcopy(old_steps[1])
checkout['name'] = 'Checkout only frozen intakes accepted packages and the owned workflow'
core_binding = json.loads((ROOT / 'Core37_ACCEPTED.json').read_bytes())
checkout['with']['sparse-checkout'] = '\n'.join('/' + p for p in [
    REPO + '/consumer85_ci.tar.gz', plan['external_intakes']['support']['repository_path'],
    plan['external_intakes']['remaining27']['repository_path'],
    plan['accepted_originalbindings37_package']['repository_path'], core_binding['repository_path'], WORKFLOW_PATH]) + '\n'
steps.append(checkout)
extract = copy.deepcopy(old_steps[2])
extract['name'] = 'Verify three pinned intakes and both accepted compact packages'
code = extract['run'].replace('p196-originalbindings37', 'p196-consumer85')
lines = code.splitlines()
spec_line = "specs=[(Path(os.environ['P196_ARCHIVE_REL']),os.environ['P196_ARCHIVE_SHA256'],int(os.environ['P196_ARCHIVE_BYTES']),os.environ['P196_CONTENTS_SHA256'],int(os.environ['P196_MEMBER_COUNT']),tmp/'p196-consumer85-intake')"
for name, destination in [('support', 'p196-local37-intake'), ('remaining27', 'p196-remaining27-intake')]:
    x = plan['external_intakes'][name]
    spec_line += f",(Path({x['repository_path']!r}),{x['sha256']!r},{x['bytes']},{x['contents_sha256']!r},{x['members']},tmp/{destination!r})"
spec_line += ']'
lines = [spec_line if line.startswith('specs=') else line for line in lines]
code = '\n'.join(lines) + '\n'
code = code[:code.index("binding=Path(os.environ['P196_BINDING_REL'])")]
code += """intake=tmp/'p196-consumer85-intake'
if hashlib.sha256((intake/'intake.json').read_bytes()).hexdigest()!=os.environ['P196_INTAKE_SHA256']:raise SystemExit('Frozen Consumer85 intake differs')
plan=json.loads((intake/'intake.json').read_bytes())
remaining=json.loads((intake/'Remaining27_ACCEPTED.json').read_bytes())
core=json.loads((intake/'Core37_ACCEPTED.json').read_bytes())
if remaining['status']!='ACTUAL_ACCEPTED_ARTIFACT' or core['status']!='ACTUAL_ACCEPTED':raise SystemExit('Actual accepted prerequisites are required')
for row in [plan['accepted_originalbindings37_package'],{'repository_path':core['repository_path'],'sha256':core['package_sha256'],'bytes':core['package_bytes']}]:
    path=Path(row['repository_path'])
    if path.stat().st_size!=row['bytes'] or hashlib.file_digest(path.open('rb'),'sha256').hexdigest()!=row['sha256']:raise SystemExit('Accepted compact package differs')
(out/'CONTENTS.json').write_bytes((intake/'CONTENTS.json').read_bytes())
for name in ['Remaining27_ACCEPTED.json','Remaining27_REQUIRED.json','Core37_ACCEPTED.json','Local37_ACCEPTED.json']:
    (out/name).write_bytes((intake/name).read_bytes())
(out/'intake_extraction.json').write_text(json.dumps({'status':'PASS','archives':records,'intake_sha256':os.environ['P196_INTAKE_SHA256'],'actual_remaining27_artifact':remaining['artifact_id']},indent=2)+'\\n')
PYCODE
"""
extract['run'] = code
steps.append(extract)
download = copy.deepcopy(old_steps[3])
download['name'] = 'Download only exact accepted proof archives and actual artifact metadata'
code = download['run'].replace('p196-originalbindings37', 'p196-consumer85')
code = code.replace("p196-consumer85-intake/provenance/portable_restoration_recipe.json",
                    "p196-consumer85-intake/foundation39/provenance/portable_restoration_recipe.json")
code = code.replace("(out/'Local37_ACCEPTED.json')", "(tmp/'p196-consumer85-intake/Local37_ACCEPTED.json')")
marker = "action_archive('local37',binding['artifact_id'],binding['workflow_run_id'],binding['workflow_head_sha'],binding['artifact_name'],binding['artifact_zip_sha256'],binding['artifact_zip_bytes'])\n"
assert marker in code
extra = """donor=json.loads((tmp/'p196-remaining27-intake/provenance/donor19963_actual.json').read_bytes())
meta=donor['artifact']
action_archive('donor19963',meta['id'],meta['workflow_run']['id'],meta['workflow_run']['head_sha'],meta['name'],donor['archive_sha256'],donor['archive_bytes'])
for name,path in [('grouped',tmp/'p196-remaining27-intake/Grouped_ACCEPTED.json'),('remaining27',tmp/'p196-consumer85-intake/Remaining27_ACCEPTED.json')]:
    value=json.loads(path.read_bytes())
    if value['status']!='ACTUAL_ACCEPTED_ARTIFACT':raise RuntimeError('Actual accepted prerequisite is required')
    action_archive(name,value['artifact_id'],value['workflow_run_id'],value['workflow_head_sha'],value['artifact_name'],value['artifact_zip_sha256'],value['artifact_zip_bytes'])
"""
download['run'] = code.replace(marker, marker + extra)
steps.append(download)
reuse = copy.deepcopy(old_steps[5])
reuse['name'] = 'Restore one selected previous exact Consumer85 chain attempt'
reuse['with']['path'] = '${{ runner.temp }}/p196-consumer85-reuse'
steps.append(reuse)
install = copy.deepcopy(old_steps[6])
install['run'] = install['run'].replace('p196-originalbindings37', 'p196-consumer85')
steps.append(install)
native = {'name': 'Run only81 then2 then2 exact consumer gates with same-object continuity',
    'timeout-minutes': 195, 'shell': 'bash', 'run': """set -euo pipefail
P196_REUSE_ARGS=()
if [[ -n "$P196_REUSE_ARTIFACT_ID" ]]; then
  P196_REUSE_ARGS=(--reuse-from "$RUNNER_TEMP/p196-consumer85-reuse/chain")
fi
python3 -B "$RUNNER_TEMP/p196-consumer85-intake/programs/run_consumer85_ci.py" \\
  --execute-authorized --authorization-reference "$P196_AUTHORIZATION_REFERENCE" \\
  --support-intake "$RUNNER_TEMP/p196-local37-intake" \\
  --remaining27-intake "$RUNNER_TEMP/p196-remaining27-intake" \\
  --lean-root "$RUNNER_TEMP/p196-consumer85-tools/lean-4.19.0-linux" \\
  --archives-dir "$RUNNER_TEMP/p196-consumer85-archives" \\
  --originalbindings37-package "@@BINDINGS_PACKAGE@@" \\
  --core37-package "@@CORE_PACKAGE@@" \\
  --local37-artifact "$RUNNER_TEMP/p196-consumer85-archives/local37.zip" \\
  --local37-artifact-metadata "$RUNNER_TEMP/p196-consumer85-output/downloads/local37.metadata.json" \\
  --donor19963-artifact "$RUNNER_TEMP/p196-consumer85-archives/donor19963.zip" \\
  --donor19963-artifact-metadata "$RUNNER_TEMP/p196-consumer85-output/downloads/donor19963.metadata.json" \\
  --grouped-artifact "$RUNNER_TEMP/p196-consumer85-archives/grouped.zip" \\
  --grouped-artifact-metadata "$RUNNER_TEMP/p196-consumer85-output/downloads/grouped.metadata.json" \\
  --remaining27-artifact "$RUNNER_TEMP/p196-consumer85-archives/remaining27.zip" \\
  --remaining27-artifact-metadata "$RUNNER_TEMP/p196-consumer85-output/downloads/remaining27.metadata.json" \\
  --work-dir "$RUNNER_TEMP/p196-consumer85-output/chain" \\
  "${P196_REUSE_ARGS[@]}"
"""}
native['run'] = native['run'].replace('@@BINDINGS_PACKAGE@@', plan['accepted_originalbindings37_package']['repository_path']).replace('@@CORE_PACKAGE@@', core_binding['repository_path'])
steps.append(native)
upload = copy.deepcopy(old_steps[8])
upload['name'] = 'Always preserve the three new proof pairs and all actual receipts and raw logs'
upload['with']['name'] = 'native22-consumer85-abd8007c-3eb9b34b-${{ github.run_id }}-${{ github.run_attempt }}'
outbase = '${{ runner.temp }}/p196-consumer85-output/'
paths = ['workflow_intake.json', 'CONTENTS.json', 'intake_extraction.json', 'downloads/',
         'release_receipt.json', 'Remaining27_ACCEPTED.json', 'Remaining27_REQUIRED.json',
         'Core37_ACCEPTED.json', 'Local37_ACCEPTED.json', 'chain/receipt.json', 'chain/.chain.lock',
         'chain/previous_chain_receipt.json', 'chain/restoration-evidence/', 'chain/prerequisite/',
         'chain/checker_reuse/', 'chain/gates/*/receipt.json', 'chain/gates/*/.runner.lock',
         'chain/gates/*/*.log', 'chain/gates/*/ImportedAudit.lean', 'chain/gates/*/reused_receipt.json',
         'chain/gates/*/previous_failed_receipt.json']
profiles = json.loads((ROOT / 'profiles.json').read_bytes())['targets']
for target in profiles:
    for suffix in ['.lean', '.olean']:
        paths.append('chain/gates/*/lean_env/' + target['module'].replace('.', '/') + suffix)
upload['with']['path'] = '\n'.join(outbase + p for p in paths) + '\n'
steps.append(upload)
workflow['jobs'] = {'consumer85': job}
workflow_raw = yaml.safe_dump(workflow, sort_keys=False, width=120).encode()
(OUT / 'consumer85_standalone.yml').write_bytes(workflow_raw)
write_json(OUT / 'delivery.json', {'status': 'FROZEN_SOURCE_ONLY_REQUIRES_INDEPENDENT_CONTROLLER_REVIEW',
    'archive': {'path': str(OUT / 'consumer85_ci.tar.gz'), 'bytes': len(archive_raw),
                'sha256': archive_pin, 'members': member_count, 'repository_path': REPO + '/consumer85_ci.tar.gz'},
    'contents_sha256': contents_pin, 'intake_sha256': intake_pin,
    'workflow': {'path': str(OUT / 'consumer85_standalone.yml'), 'bytes': len(workflow_raw),
                 'sha256': sha(workflow_raw), 'repository_path': WORKFLOW_PATH},
    'branch': BRANCH, 'new_modules': 3, 'public_endpoints': 85,
    'files': {name: row(ROOT / name) for name in ['programs/run_consumer85_ci.py', 'programs/module_gate.py',
        'programs/consumer85_inputs.py', 'programs/accepted_remaining27.py', 'Remaining27_ACCEPTED.json', 'Core37_ACCEPTED.json']},
    'new_native_runs': 0, 'publication_or_dispatch': False})
print((OUT / 'delivery.json').read_text())
