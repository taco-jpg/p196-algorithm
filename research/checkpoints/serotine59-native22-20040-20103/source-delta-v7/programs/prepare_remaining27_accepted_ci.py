#!/usr/bin/env python3
"""Freeze the actual-donor Remaining27 continuation without native execution."""
from pathlib import Path
import ast
import copy
import gzip
import hashlib
import io
import json
import re
import tarfile
import yaml

BASE = Path(__file__).resolve().parents[1]
OLD = BASE / 'remaining27_ci'
OUT = BASE / 'remaining27_accepted_ci'
DELIVERY = BASE / 'remaining27_accepted_delivery'
CHECKPOINT = 'research/checkpoints/serotine59-native22-20040-20103/'
ARCHIVE_REL = CHECKPOINT + 'remaining27_accepted_ci.tar.gz'
WORKFLOW_REL = '.github/workflows/research-serotine59-native22-remaining27.yml'
SOURCE_PIN = '0d0d3cb2b4481cdcaf23006698b4b3b39d3bea4a9e886a53c65d63221a6544a0'
OLD_INTAKE_PIN = '162305b2f9261ccd44682dd5fad6e5f091ce6c28a0f56abe0520ea2b1104acbc'
OLD_HELPER_PIN = '6b1949f48290c58aa400b71812a08d284942ea3b71c56a2f3f56f2dba70dcec0'
OLD_RUNNER_PIN = '8d6a239ab92525dc893013da4151975afe8a4244496575238551127d90bac7f7'
CHECKER_TRANSPORT_PIN = 'f64a52d13e805a81e19d00d32db1d56efb94c35df0e7ba4f2c924a5e60b7d46d'
CHECKER_BINDING_PIN = 'c22fc1c0a917a1782e83538cfbfdc68735868f06005f8607d38b3bdbb9f5753e'
GROUPED_RESULT_PIN = 'c0c4dacf6dc5e1bb80aef8485a19cf6035cb8a0848eab5b9045cdf74bbce1f0b'

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def sha(path):
    return digest(Path(path).read_bytes())

def pinned(path, pin):
    raw = path.read_bytes()
    assert digest(raw) == pin, str(path)
    return raw

def write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw.encode() if isinstance(raw, str) else raw)

def write_json(path, value):
    write(path, json.dumps(value, indent=2) + '\n')

def row(path, root=None):
    return {'path': str(path.relative_to(root)) if root else str(path),
            'bytes': path.stat().st_size, 'sha256': sha(path)}

def replace_once(text, before, after):
    assert text.count(before) == 1, (before[:100], text.count(before))
    return text.replace(before, after, 1)

def native_tail(text):
    return text[text.index('        env = tool_environment(lean_root, envroot)'):
                text.rindex('\n    finally:\n')]

CHECKER_VALIDATOR = '''

def validate_accepted_checker(archive_path, metadata_path, intake, support):
    """Read the already accepted Local37 tool provenance; import no Local37 module."""
    binding_path = pin_file(ROOT, intake['accepted_checker_binding'])
    binding_raw = binding_path.read_bytes()
    binding = json.loads(binding_raw)
    require(binding['status'] == 'ACTUAL_ACCEPTED_ARTIFACT'
            and binding['artifact_id'] == 17796199487
            and binding['workflow_run_id'] == 51655661840
            and binding['artifact_zip_sha256'] == '61e2a6cfe419e45604f7fedb0ea90478fb2cd49068bcf24cda0f1a76757bc5b8'
            and binding['receipt_sha256'] == 'cd4921af36a4a313d173dabaaaf52e1fa7e1a65e16630cb07e38f5fa58683f83',
            'Accepted checker artifact binding differs')
    artifact_metadata(binding, metadata_path)
    archive = PinnedArchive(archive_path, binding['artifact_zip_sha256'], binding['artifact_zip_bytes'], 'zip')
    try:
        receipt_raw = archive.read(binding['receipt_member'], binding['receipt_sha256'])
        receipt = json.loads(receipt_raw)
        require(receipt['schema'] == 'p196-serotine59-portable-local37-gate-v1'
                and receipt['status'] == 'PASS' and receipt['phase'] == 'complete'
                and receipt['source_sha256'] == 'b90164d8f265c04db94ef14e383333101bd30246681c302c198ab26ee08b257e'
                and receipt['tools']['lean_sha256'] == support.LEAN_PIN,
                'Accepted checker parent receipt differs')
        return {'binding': binding, 'receipt': receipt, 'archive': archive,
                'preserved': {'binding.json': binding_raw, 'receipt.json': receipt_raw,
                              'artifact_metadata.json': Path(metadata_path).read_bytes()}}
    except BaseException:
        archive.close()
        raise
'''

def prepare_controller():
    OUT.mkdir(exist_ok=True)
    DELIVERY.mkdir(exist_ok=True)
    intake = json.loads(pinned(OLD / 'intake.json', OLD_INTAKE_PIN))
    old_helper = pinned(OLD / 'programs/remaining27_inputs.py', OLD_HELPER_PIN).decode()
    old_runner = pinned(OLD / 'programs/run_remaining27_ci.py', OLD_RUNNER_PIN).decode()
    source = pinned(OLD / intake['source']['path'], SOURCE_PIN)
    assert len(source) == 560991 and intake['endpoint_count'] == 81
    actual_raw = pinned(BASE / 'donor63_retry_actual/accepted_grouped63_result.json', GROUPED_RESULT_PIN)
    actual = json.loads(actual_raw)
    binding_path = OUT / 'Grouped_ACCEPTED.json'
    binding = json.loads(binding_path.read_bytes())
    assert binding['workflow_run_id'] == 51663071231
    assert binding['workflow_head_sha'] == '950ff757ccd4faf63584c77ca063d7a44ed6da17'
    assert binding['artifact_id'] == 17800131497 and binding['artifact_zip_bytes'] == 4499068
    assert binding['artifact_zip_sha256'] == 'c72a1f16bf1c2698148840d5f68f3e3c4bd0a6a96f09059156e5e17b554fb8c3'
    assert binding['canonical_report']['sha256'] == '22692bc9f3814a776864029791ccf407d9322e2941d98573ad0e06f584b578a0'
    assert binding['bound_receipt']['sha256'] == 'e7e9528a817f149035b7b5f023b50aacc393639a5aa49eb12827c92bc23eba5a'
    for path in sorted(OLD.rglob('*')):
        if path.is_file() and str(path.relative_to(OLD)) not in {
                'CONTENTS.json', 'SOURCE_REVIEW.json', 'README.md', 'intake.json',
                'programs/remaining27_inputs.py', 'programs/run_remaining27_ci.py'}:
            write(OUT / path.relative_to(OLD), path.read_bytes())
    checker_transport = pinned(BASE / 'original_bindings37_ci/programs/continuation_inputs.py', CHECKER_TRANSPORT_PIN)
    write(OUT / 'programs/local37_checker_transport.py', checker_transport)
    checker_binding = pinned(BASE / 'original_bindings37_delivery/Local37_ACCEPTED.json', CHECKER_BINDING_PIN)
    write(OUT / 'Local37_ACCEPTED.json', checker_binding)
    write(OUT / 'provenance/grouped_retry_actual_result.json', actual_raw)
    intake.update({'schema': 'p196-r59-remaining27-hosted-intake-v2',
        'status': 'SOURCE_ONLY_EXACT_DONORS_ACTUALLY_ACCEPTED',
        'grouped_pending_run': 51663071231,
        'grouped_pending_head': '950ff757ccd4faf63584c77ca063d7a44ed6da17',
        'grouped_actual_binding': row(binding_path, OUT),
        'grouped_actual_result': row(OUT / 'provenance/grouped_retry_actual_result.json', OUT),
        'accepted_checker_binding': row(OUT / 'Local37_ACCEPTED.json', OUT),
        'accepted_checker_transport': row(OUT / 'programs/local37_checker_transport.py', OUT),
        'historical_pending_attempt': {'workflow_run_id': 51657557574,
            'workflow_head_sha': '477946d043c31ac1bc1cf90255901dec91d14136',
            'outcome': 'CANONICAL_TIMEOUT_EXIT124_NOT_ACCEPTED',
            'intake_sha256': OLD_INTAKE_PIN,
            'archive_sha256': '2a85114762871e9f7ad38d23bc46fcc79e7f58a093b2cd9c6e7f78cf8eca7efe'},
        'grouped_default_binding': 'Grouped_ACCEPTED.json'})
    write_json(OUT / 'intake.json', intake)
    helper = replace_once(old_helper, 'INTAKE_PIN = ' + repr(OLD_INTAKE_PIN),
                          'INTAKE_PIN = ' + repr(sha(OUT / 'intake.json')))
    helper = replace_once(helper,
        "['source', 'accepted19963_manifest', 'grouped_expected_controls', 'grouped_toolchain_closure']",
        "['source', 'accepted19963_manifest', 'grouped_expected_controls', 'grouped_toolchain_closure',\n"
        "                  'grouped_actual_binding', 'grouped_actual_result', 'accepted_checker_binding',\n"
        "                  'accepted_checker_transport']")
    helper = replace_once(helper,
        'def validate_grouped(binding_path, archive_path, metadata_path, intake, donor):\n',
        'def validate_grouped(binding_path, archive_path, metadata_path, intake, donor):\n'
        "    require(sha(binding_path) == intake['grouped_actual_binding']['sha256'],\n"
        "            'Actual grouped prerequisite binding differs from the frozen intake')\n")
    helper += CHECKER_VALIDATOR
    write(OUT / 'programs/remaining27_inputs.py', helper)
    runner = replace_once(old_runner, 'import remaining27_inputs as inputs\n',
                          'import remaining27_inputs as inputs\nimport local37_checker_transport as checker_transport\n')
    runner = replace_once(runner, "default=ROOT / 'Grouped_REQUIRED.json'", "default=ROOT / 'Grouped_ACCEPTED.json'")
    runner = replace_once(runner, "    parser.add_argument('--work-dir', type=Path, required=True)",
        "    parser.add_argument('--accepted-checker-artifact', type=Path, required=True)\n"
        "    parser.add_argument('--accepted-checker-artifact-metadata', type=Path, required=True)\n"
        "    parser.add_argument('--work-dir', type=Path, required=True)")
    runner = replace_once(runner, '    owns_run, process, donor, grouped = False, None, None, None',
                          '    owns_run, process, donor, grouped, checker_parent = False, None, None, None, None')
    old_bind = '        checker_binding, checker_evidence = support.bind_checker(checker, lean_root, args.checker_provenance)'
    new_bind = '''        receipt['phase'] = 'accepted_checker_restoration'
        require(args.checker_provenance is None,
                'Exact accepted checker restoration uses its retained original build provenance')
        require(checker == run / 'checker_reuse/lean4checker',
                'Accepted checker must occupy this attempt directory')
        require(sha(checker_transport.__file__) == intake['accepted_checker_transport']['sha256'],
                'Reviewed accepted-checker relocation code differs')
        checker_parent = inputs.validate_accepted_checker(args.accepted_checker_artifact,
            args.accepted_checker_artifact_metadata, intake, support)
        restored_checker, checker_binding, checker_evidence = checker_transport.restore_accepted_checker(
            checker_parent, support, lean_root, run / 'checker_reuse')
        require(restored_checker == checker, 'Restored accepted checker location differs')
        checker_proof = run / 'prerequisite/checker_parent'
        checker_proof.mkdir(parents=True, exist_ok=False)
        for name, raw in checker_parent['preserved'].items():
            path = checker_proof / name
            with path.open('xb') as stream:
                stream.write(raw)
            path.chmod(0o444)
            evidence_pins[str(path)] = hashlib.sha256(raw).hexdigest()
        receipt['actual_prerequisites']['checker_parent_artifact_sha256'] = checker_parent['binding']['artifact_zip_sha256']
        receipt['actual_prerequisites']['checker_parent_receipt_sha256'] = checker_parent['binding']['receipt_sha256']
        receipt['accepted_checker_transport_sha256'] = intake['accepted_checker_transport']['sha256']'''
    runner = replace_once(runner, old_bind, new_bind)
    split = runner.rindex('\n    finally:\n') + len('\n    finally:\n')
    runner = runner[:split] + "        if checker_parent is not None:\n            checker_parent['archive'].close()\n" + runner[split:]
    assert native_tail(runner) == native_tail(old_runner)
    write(OUT / 'programs/run_remaining27_ci.py', runner)
    return intake, old_helper, helper, old_runner, runner

EXTRACT = '''set -euo pipefail
python3 - <<'PYCODE'
import hashlib,io,json,os,tarfile
from pathlib import Path,PurePosixPath
tmp=Path(os.environ['RUNNER_TEMP']);out=tmp/'p196-remaining27-output'
specs=[(Path(os.environ['P196_ARCHIVE_REL']),os.environ['P196_ARCHIVE_SHA256'],int(os.environ['P196_ARCHIVE_BYTES']),os.environ['P196_CONTENTS_SHA256'],int(os.environ['P196_MEMBER_COUNT']),tmp/'p196-remaining27-intake'),(Path('research/checkpoints/serotine59-native22-20040-20103/portable_local37_ci.tar.gz'),'6260bf8fb231143cebe62b71745b14f36405c1f6f3b500ce16513a84cb7a586b',1060138,'6306a288c1f554a35253522afb02bb2a9a1e78d0e66d7345e6bd9cf0de7a409e',74,tmp/'p196-local37-intake')]
records=[]
for path,pin,size,inventory_pin,count,destination in specs:
    raw=path.read_bytes()
    if len(raw)!=size or hashlib.sha256(raw).hexdigest()!=pin:raise SystemExit('Frozen intake archive mismatch')
    destination.mkdir(exist_ok=False)
    with tarfile.open(fileobj=io.BytesIO(raw),mode='r:gz') as archive:
        members=archive.getmembers();names=[m.name for m in members]
        if len(names)!=count or len(names)!=len(set(names)):raise SystemExit('Wrong or duplicate archive member set')
        for member in members:
            name=PurePosixPath(member.name)
            if not member.isfile() or not name.parts or name.is_absolute() or '..' in name.parts or name.as_posix()!=member.name:raise SystemExit('Unsafe intake member')
        contents=archive.extractfile('CONTENTS.json').read()
        if hashlib.sha256(contents).hexdigest()!=inventory_pin:raise SystemExit('Content inventory mismatch')
        rows=json.loads(contents)['files'];expected={x['path']:x for x in rows}
        if len(expected)!=len(rows) or set(names)!=set(expected)|{'CONTENTS.json'}:raise SystemExit('Archive/inventory mismatch')
        for member in members:
            data=archive.extractfile(member).read()
            if member.name!='CONTENTS.json':
                row=expected[member.name]
                if len(data)!=row['bytes'] or hashlib.sha256(data).hexdigest()!=row['sha256']:raise SystemExit('Pinned intake member differs')
            dest=destination/member.name;dest.parent.mkdir(parents=True,exist_ok=True)
            with dest.open('xb') as stream:stream.write(data)
            dest.chmod(0o444)
    records.append({'archive_sha256':pin,'content_inventory_sha256':inventory_pin,'files':count,'destination':str(destination)})
(out/'CONTENTS.json').write_bytes((tmp/'p196-remaining27-intake/CONTENTS.json').read_bytes())
(out/'intake_extraction.json').write_text(json.dumps({'status':'PASS','archives':records},indent=2)+'\\n')
PYCODE
'''

def download_script(prior):
    old = prior['jobs']['originalbindings37']['steps'][3]['run']
    functions = old[old.index('class Redirect'):old.index("for name in ['trace_data','core_data']:")]
    prefix = '''set -euo pipefail
python3 - <<'PYCODE'
import base64,hashlib,json,os,urllib.parse,urllib.request
from pathlib import Path
tmp=Path(os.environ['RUNNER_TEMP']);intake=tmp/'p196-remaining27-intake';out=tmp/'p196-remaining27-output'
archives=tmp/'p196-remaining27-archives';archives.mkdir(exist_ok=False)
records=out/'downloads';records.mkdir()
api='https://api.github.com/repos/taco-jpg/p196-algorithm'
'''
    suffix = '''plan=json.loads((intake/'provenance/donor19963_actual.json').read_bytes());meta=plan['artifact']
donor={'artifact_id':meta['id'],'artifact_name':meta['name'],'artifact_zip_bytes':plan['archive_bytes'],'artifact_zip_sha256':plan['archive_sha256'],'workflow_run_id':meta['workflow_run']['id'],'workflow_head_sha':plan['source_commit']}
for name,binding in [('donor19963',donor),('grouped',json.loads((intake/'Grouped_ACCEPTED.json').read_bytes())),('accepted-checker',json.loads((intake/'Local37_ACCEPTED.json').read_bytes()))]:
    action_archive(name,binding['artifact_id'],binding['workflow_run_id'],binding['workflow_head_sha'],binding['artifact_name'],binding['artifact_zip_sha256'],binding['artifact_zip_bytes'])
PYCODE
'''
    return prefix + functions + suffix

def workflow_document(archive=None, contents=None, count=None):
    prior_path = BASE / 'original_bindings37_delivery/original_bindings37_standalone.yml'
    prior = yaml.safe_load(pinned(prior_path, 'b9cc06025e8774be2dd7da8c8b5c6928baef940412c0ffc8c49e7a33d4552308'))
    old = prior['jobs']['originalbindings37']['steps']
    env = {'LEAN_NUM_THREADS': '1', 'PYTHONDONTWRITEBYTECODE': '1',
        'P196_ARCHIVE_REL': ARCHIVE_REL,
        'P196_ARCHIVE_SHA256': archive['sha256'] if archive else '__ARCHIVE_SHA256__',
        'P196_ARCHIVE_BYTES': str(archive['bytes']) if archive else '__ARCHIVE_BYTES__',
        'P196_CONTENTS_SHA256': contents['sha256'] if contents else '__CONTENTS_SHA256__',
        'P196_MEMBER_COUNT': str(count) if count else '__MEMBER_COUNT__',
        'P196_AUTHORIZATION_REFERENCE': "${{ inputs.authorization_reference || format('root-coordinated reviewed Remaining27 gate {0}', github.sha) }}",
        'P196_REUSE_ARTIFACT_ID': '${{ inputs.reuse_artifact_id }}',
        'P196_REUSE_RUN_ID': '${{ inputs.reuse_run_id }}'}
    init = copy.deepcopy(old[0])
    init['run'] = init['run'].replace('p196-originalbindings37-output', 'p196-remaining27-output')
    checkout = copy.deepcopy(old[1])
    checkout['name'] = 'Checkout only frozen Remaining27 and reviewed tool-support intakes'
    checkout['with']['sparse-checkout'] = '\n'.join('/' + p for p in [
        CHECKPOINT + 'portable_local37_ci.tar.gz', ARCHIVE_REL, WORKFLOW_REL]) + '\n'
    previous = copy.deepcopy(old[5])
    previous['name'] = 'Restore one selected previous Remaining27 attempt'
    previous['with']['path'] = '${{ runner.temp }}/p196-remaining27-reuse'
    install = copy.deepcopy(old[6])
    install['run'] = install['run'].replace('p196-originalbindings37', 'p196-remaining27')
    args = [
        '--execute-authorized --authorization-reference "$P196_AUTHORIZATION_REFERENCE"',
        '--support-intake "$RUNNER_TEMP/p196-local37-intake"',
        '--lean-root "$RUNNER_TEMP/p196-remaining27-tools/lean-4.19.0-linux"',
        '--checker "$RUNNER_TEMP/p196-remaining27-output/gate/checker_reuse/lean4checker"',
        '--donor19963-artifact "$RUNNER_TEMP/p196-remaining27-archives/donor19963.zip"',
        '--donor19963-artifact-metadata "$RUNNER_TEMP/p196-remaining27-output/downloads/donor19963.metadata.json"',
        '--grouped-binding "$RUNNER_TEMP/p196-remaining27-intake/Grouped_ACCEPTED.json"',
        '--grouped-artifact "$RUNNER_TEMP/p196-remaining27-archives/grouped.zip"',
        '--grouped-artifact-metadata "$RUNNER_TEMP/p196-remaining27-output/downloads/grouped.metadata.json"',
        '--accepted-checker-artifact "$RUNNER_TEMP/p196-remaining27-archives/accepted-checker.zip"',
        '--accepted-checker-artifact-metadata "$RUNNER_TEMP/p196-remaining27-output/downloads/accepted-checker.metadata.json"',
        '--work-dir "$RUNNER_TEMP/p196-remaining27-output/gate"', '"${P196_REUSE_ARGS[@]}"']
    command = 'python3 -B "$RUNNER_TEMP/p196-remaining27-intake/programs/run_remaining27_ci.py"'
    run = '''set -euo pipefail
P196_REUSE_ARGS=()
if [[ -n "$P196_REUSE_ARTIFACT_ID" ]]; then
  P196_REUSE_ARGS=(--reuse-from "$RUNNER_TEMP/p196-remaining27-reuse/gate")
fi
''' + ' \\\n  '.join([command] + args) + '\n'
    native = {'name': 'Strict Remaining27 compile then same-object replay then 81 imported audits',
              'timeout-minutes': 65, 'shell': 'bash', 'run': run}
    upload = copy.deepcopy(old[-1])
    upload['name'] = 'Always retain target receipts logs exact object and accepted provenance'
    upload['with']['name'] = 'native22-remaining27-0d0d3cb2-${{ github.run_id }}-${{ github.run_attempt }}'
    retained = ['workflow_intake.json', 'CONTENTS.json', 'intake_extraction.json', 'downloads/',
        'release_receipt.json', 'gate/receipt.json', 'gate/.runner.lock', 'gate/*.log',
        'gate/ImportedAudit.lean', 'gate/reused_receipt.json', 'gate/prerequisite/', 'gate/checker_reuse/']
    retained += ['gate/lean_env/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20040_20103Remaining27.' + s
                 for s in ['lean', 'olean']]
    upload['with']['path'] = '\n'.join('${{ runner.temp }}/p196-remaining27-output/' + p for p in retained) + '\n'
    steps = [init, checkout, {'name': 'Verify and safely extract two exact frozen intakes',
        'shell': 'bash', 'run': EXTRACT}, {'name': 'Download only exact accepted donor and checker artifacts',
        'shell': 'bash', 'env': {'GH_TOKEN': '${{ github.token }}'}, 'run': download_script(prior)},
        previous, install, native, upload]
    dispatch = copy.deepcopy(prior['on']['workflow_dispatch'])
    dispatch['inputs']['authorization_reference']['description'] = 'Root coordination reference for this reviewed Remaining27 gate'
    dispatch['inputs']['reuse_artifact_id']['description'] = 'Optional previous exact Remaining27 gate artifact ID'
    return {'name': 'research-serotine59-native22-remaining27',
        'on': {'push': {'branches': ['research/serotine59-native22-verify-20261224'],
                       'paths': [ARCHIVE_REL, WORKFLOW_REL]}, 'workflow_dispatch': dispatch},
        'permissions': {'contents': 'read', 'actions': 'read'},
        'concurrency': {'group': 'p196-serotine59-native22-remaining27-0d0d3cb2', 'cancel-in-progress': False},
        'jobs': {'remaining27': {'runs-on': 'ubuntu-24.04', 'timeout-minutes': 100, 'env': env, 'steps': steps}}}

def main():
    intake, old_helper, helper, old_runner, runner = prepare_controller()
    write(OUT / 'README.md', '''# Remaining27 with actually accepted donors

Frozen source0d0d3cb2 and81 endpoints are unchanged. Exactly three accepted project
modules enter the Lean import tree: RupComposition, SavedRupDirect19963, and
SavedRupNewRepresentatives20024_20035. Their shared composition object must match.

Grouped acceptance is bound to run51663071231, head950ff757, artifact17800131497,
canonical report22692bc9, bound receipte7e9528a, and its existing canonical ledger.
The failed run51657557574 and its original unresolved descriptor remain history.

Official Lean4.19.0 uses the exact official release. The checker is restored from
accepted Local37 artifact17796199487 with original official source/build provenance.
No Local37 mathematical module is imported and no old mathematical gate is rerun.
Only Remaining27 receives strict compilation, same-object official replay, and81
imported audits, under1CPU/8GiB/1200seconds per stage and64MiB stack. The native loop,
atomic receipts, first-failure stopping, and exact successful-prefix reuse are retained.

Root owns publication and launch. This is source/controller preparation only.
OriginalBindingsRemaining27 and both64-case consumers remain separate targets.
''')
    for path in (OUT / 'programs').glob('*.py'):
        ast.parse(path.read_text(), filename=str(path))
    old_ast, new_ast = ast.parse(old_runner), ast.parse(runner)
    unchanged = ['limits', 'tool_environment', 'reuse_prefix', 'source_endpoints', 'parse_axioms']
    for name in unchanged:
        before = next(n for n in old_ast.body if isinstance(n, ast.FunctionDef) and n.name == name)
        after = next(n for n in new_ast.body if isinstance(n, ast.FunctionDef) and n.name == name)
        assert ast.dump(before) == ast.dump(after)
    draft = workflow_document()
    blocks = 0
    for step in draft['jobs']['remaining27']['steps']:
        for block in re.finditer(r"python3 - <<'([A-Z]+)'\n(.*?)\n\1", step.get('run', ''), re.S):
            ast.parse(block.group(2)); blocks += 1
    assert blocks == 5
    review = {'schema': 'p196-r59-remaining27-accepted-source-review-v1',
        'status': 'SOURCE_SELF_REVIEW_PASS_NATIVE_PENDING', 'source_sha256': SOURCE_PIN,
        'endpoint_count': 81, 'endpoint_sequence_sha256': intake['endpoint_sequence_sha256'],
        'old_packet_sha256': '2a85114762871e9f7ad38d23bc46fcc79e7f58a093b2cd9c6e7f78cf8eca7efe',
        'actual_grouped_binding_sha256': intake['grouped_actual_binding']['sha256'],
        'actual_grouped_result_sha256': GROUPED_RESULT_PIN,
        'accepted_project_imports': 3, 'accepted_project_source_object_files': 6,
        'standard_library_module_pairs_reconciled': 337,
        'native_and_failure_tail_unchanged': True, 'native_tail_sha256': digest(native_tail(runner).encode()),
        'unchanged_function_asts': unchanged, 'checker_transport_byte_identical': True,
        'python_ast': 'PASS', 'embedded_workflow_python_blocks_parsed': blocks,
        'actual_artifacts_recovered_or_downloaded_by_preparation': 0,
        'native_runs': 0, 'ref_mutations': 0, 'publications': 0}
    write_json(OUT / 'SOURCE_REVIEW.json', review)
    files = sorted(p for p in OUT.rglob('*') if p.is_file() and p.name != 'CONTENTS.json')
    assert not any('__pycache__' in p.parts for p in files)
    write_json(OUT / 'CONTENTS.json', {'schema': 'p196-r59-remaining27-accepted-contents-v1',
                                    'files': [row(p, OUT) for p in files]})
    files = sorted(files + [OUT / 'CONTENTS.json'])
    archive = DELIVERY / 'remaining27_accepted_ci.tar.gz'
    with archive.open('wb') as raw:
        with gzip.GzipFile(fileobj=raw, mode='wb', filename='', mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode='w', format=tarfile.PAX_FORMAT) as tar:
                for path in files:
                    data = path.read_bytes(); member = tarfile.TarInfo(str(path.relative_to(OUT)))
                    member.size, member.mode, member.mtime = len(data), 0o444, 0
                    tar.addfile(member, io.BytesIO(data))
    doc = workflow_document(row(archive), row(OUT / 'CONTENTS.json'), len(files))
    def string(dumper, value):
        return dumper.represent_scalar('tag:yaml.org,2002:str', value, style='|' if '\n' in value else None)
    yaml.SafeDumper.add_representer(str, string)
    workflow_path = DELIVERY / 'remaining27_standalone.yml'
    write(workflow_path, yaml.safe_dump(doc, sort_keys=False, width=120))
    assert yaml.safe_load(workflow_path.read_text()) == doc
    delivery = {'schema': 'p196-r59-remaining27-actual-delivery-v1',
        'status': 'FROZEN_SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_AUTHORIZED_GATE',
        'archive': row(archive), 'workflow': row(workflow_path),
        'runner': row(OUT / 'programs/run_remaining27_ci.py'),
        'input_controller': row(OUT / 'programs/remaining27_inputs.py'),
        'checker_transport': row(OUT / 'programs/local37_checker_transport.py'),
        'grouped_binding': row(OUT / 'Grouped_ACCEPTED.json'),
        'intake': row(OUT / 'intake.json'), 'contents': row(OUT / 'CONTENTS.json'),
        'source_review': row(OUT / 'SOURCE_REVIEW.json'),
        'archive_regular_members': len(files), 'endpoint_count': 81,
        'archive_repository_path': ARCHIVE_REL, 'workflow_repository_path': WORKFLOW_REL,
        'source_sha256': SOURCE_PIN, 'old_packet_preserved': True,
        'native_tail_sha256': review['native_tail_sha256'],
        'accepted_grouped_run_id': 51663071231, 'accepted_grouped_artifact_id': 17800131497,
        'accepted_project_imports': 3, 'accepted_project_source_object_files': 6,
        'source_permission_constraints': 'Root owns publishing and launch; no native/ref action during preparation.',
        'native_runs': 0, 'ref_mutations': 0, 'ci_dispatches': 0, 'publications': 0}
    write_json(DELIVERY / 'delivery.json', delivery)
    print(json.dumps(delivery, indent=2))

if __name__ == '__main__':
    main()
