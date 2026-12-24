#!/usr/bin/env python3
"""Prepare Core37 source/controller files without native, network, or ref actions."""
from pathlib import Path
import ast
import gzip
import hashlib
import io
import json
import re
import tarfile
import yaml

BASE = Path(__file__).resolve().parents[1]
OLD = BASE / 'original_bindings37_ci'
OUT = BASE / 'core37_ci'
DELIVERY = BASE / 'core37_delivery'
MODULE = 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103OriginalCore37'
SOURCE = 'sources/' + MODULE.replace('.', '/') + '.lean.txt'
SOURCE_PIN = '9bef19e3e24bb56ea5495e529ad2eb1d2cde9c9c95efd369b2c5f3d7b0e2b358'
HELPER_PIN = '5ef93b2e126cf0242b99a91fa07475ca29658040fb64be34b9167f9882859fc6'
PACKAGE_PIN = 'bc27ab91db4ff4130e2d212b8a6239fda7da38c9fbbbbf3fde005963aff60dcc'
PACKAGE_BYTES = 1031638
CHECKPOINT = 'research/checkpoints/serotine59-native22-20040-20103/'
PACKAGE_REL = CHECKPOINT + 'accepted-originalbindings37/P196_Serotine59_OriginalBindings37_Accepted_51658666579.tar.gz'
ARCHIVE_REL = CHECKPOINT + 'original_core37_ci.tar.gz'
WORKFLOW_REL = '.github/workflows/research-serotine59-native22-originalcore37.yml'

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def sha(path):
    return digest(Path(path).read_bytes())

def write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw.encode() if isinstance(raw, str) else raw)

def write_json(path, value):
    write(path, json.dumps(value, indent=2) + '\n')

def row(path, root=None):
    return {'path': str(path.relative_to(root)) if root else str(path),
            'bytes': path.stat().st_size, 'sha256': sha(path)}

def replace_once(text, old, new):
    assert text.count(old) == 1, (old[:100], text.count(old))
    return text.replace(old, new, 1)

def stage_loop(text):
    return text[text.index('        env = tool_environment(lean_root, envroot)'):
                text.index("        receipt['phase'] = 'final_acceptance'")]

def prepare_source_and_runner():
    OUT.mkdir(exist_ok=True)
    DELIVERY.mkdir(exist_ok=True)
    assert sha(OLD / 'programs/run_original_bindings37_ci.py') == '3c7383d24859cdc78ea511bb18b5aebc45a92980cd2a846b17015cdd732b58e6'
    assert sha(OLD / 'programs/continuation_inputs.py') == 'f64a52d13e805a81e19d00d32db1d56efb94c35df0e7ba4f2c924a5e60b7d46d'
    assert sha(OUT / 'programs/accepted_bindings37.py') == HELPER_PIN
    assert sha(BASE / SOURCE) == SOURCE_PIN and (BASE / SOURCE).stat().st_size == 17756
    for name in ['accepted_global_closure.json', 'portable_restoration_recipe.json', 'portable_local37_intake.json']:
        write(OUT / 'provenance' / name, (OLD / 'provenance' / name).read_bytes())
    for name in ['original_core37_source.json', 'original_core37_source_self_check.json']:
        write(OUT / 'provenance' / name, (BASE / 'provenance' / name).read_bytes())
    review = BASE / 'reviews/original_core37_independent_source_review.json'
    assert sha(review) == '3b69701e9e43a14984de7ddd293cfa6e11d5ca79435815004dc0526d87295488'
    write(OUT / 'provenance/original_core37_independent_source_review.json', review.read_bytes())
    write(OUT / SOURCE, (BASE / SOURCE).read_bytes())
    write(OUT / 'Local37_REQUIRED.json', (OLD / 'Local37_REQUIRED.json').read_bytes())
    manifest = json.loads((BASE / 'provenance/original_core37_source.json').read_bytes())
    endpoints = manifest['endpoints']
    assert len(endpoints) == len(set(endpoints)) == 3
    endpoint_pin = digest(json.dumps(endpoints, separators=(',', ':')).encode())
    intake = json.loads((OLD / 'intake.json').read_bytes())
    intake.update({'schema': 'p196-r59-originalcore37-hosted-intake-v1',
        'status': 'SOURCE_ONLY_REQUIRES_EXACT_ACCEPTED_IMPORTS', 'module': MODULE,
        'source': row(OUT / SOURCE, OUT),
        'source_manifest': row(OUT / 'provenance/original_core37_source.json', OUT),
        'endpoint_count': 3, 'endpoints': endpoints, 'endpoint_sequence_sha256': endpoint_pin,
        'accepted_bindings37_helper': row(OUT / 'programs/accepted_bindings37.py', OUT),
        'required_originalbindings37_package': {
            'repository_path': PACKAGE_REL, 'published_commit_prefix': '71a72258',
            'bytes': PACKAGE_BYTES, 'sha256': PACKAGE_PIN,
            'manifest_sha256': '5a1ba0039fb0d20a51657f04af08c21da161d33ba049c6113df14943dac42a16',
            'receipt_sha256': '93fb1c6bda7147a76e4dc719e1d1e3ad16988090afc5bb4554f749ca0f2a870b',
            'source_sha256': '63c40d94a99e07c2130615b3ed7a21a3fe23d4cdbee38dfc88417d2c31488cc3',
            'object_sha256': '30dc256def6a3b5d3ab890d1f84d8d291d1ff7690255f4250714bf157af48201',
            'endpoint_count': 111, 'original_run_id': 51658666579,
            'original_job_id': 159682212201, 'original_artifact_id': 17797312501},
        'accepted_local37_import_modules': 1, 'accepted_originalbindings37_import_modules': 1,
        'scope': 'Exactly three Core37 endpoints over the37 accepted original cases: initial hints, complete original local UNSAT, and direct compactCore entailments. No global refutation or P196 verdict.'})
    write_json(OUT / 'intake.json', intake)
    helper = (OLD / 'programs/continuation_inputs.py').read_text()
    helper = replace_once(helper, 'checks for OriginalBindings37.', 'checks for OriginalCore37.')
    helper = replace_once(helper, "INTAKE_PIN = 'e0f332ec30d9196595e82310b06eb1ce9f21fdb9a3694b452bfeca6254acf7fa'", 'INTAKE_PIN = ' + repr(sha(OUT / 'intake.json')))
    write(OUT / 'programs/continuation_inputs.py', helper)
    old = (OLD / 'programs/run_original_bindings37_ci.py').read_text()
    text = replace_once(old, 'Hosted continuation for exactly OriginalBindings37, pending actual Local37 acceptance.',
        'Hosted Core37 gate using accepted39, Local37, and OriginalBindings37 objects.')
    pairs = [
        ('import continuation_inputs as inputs\n', 'import continuation_inputs as inputs\nimport accepted_bindings37\n'),
        ("MOD = 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103OriginalBindings37'", 'MOD = ' + repr(MODULE)),
        ("PIN = '63c40d94a99e07c2130615b3ed7a21a3fe23d4cdbee38dfc88417d2c31488cc3'", 'PIN = ' + repr(SOURCE_PIN)),
        ("SOURCE_REL = 'sources/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20040_20103OriginalBindings37.lean.txt'", 'SOURCE_REL = ' + repr(SOURCE)),
        ('ENDPOINT_COUNT = 111', 'ENDPOINT_COUNT = 3'),
        ("ENDPOINTS_PIN = '0ef207a0fd87af4bcf5897607ae97c9d0b5d485f0102d373e2ccf56f1a0627a8'", 'ENDPOINTS_PIN = ' + repr(endpoint_pin)),
        ("PROTOCOL = 'p196-serotine59-originalbindings37-gate-v1'", "PROTOCOL = 'p196-serotine59-originalcore37-gate-v1'\nBINDINGS_HELPER_PIN = " + repr(HELPER_PIN)),
        ('Audit record count is not exactly 111', 'Audit record count is not exactly 3'),
        ("    parser.add_argument('--work-dir', type=Path, required=True)", "    parser.add_argument('--originalbindings37-package', type=Path, required=True)\n    parser.add_argument('--work-dir', type=Path, required=True)"),
        ("and intake['source']['bytes'] == 31576", "and intake['source']['bytes'] == 17756"),
        ('Frozen111 endpoint sequence differs', 'Frozen3 endpoint sequence differs'),
        ("require(declared == eps and printed == [], 'OriginalBindings37 declaration identity differs')", "require(declared == eps and printed == eps, 'Core37 declaration or source-print identity differs')")]
    for before, after in pairs:
        text = replace_once(text, before, after)
    insert = """        receipt['phase'] = 'accepted_originalbindings37_restoration_validation'
        bindings_helper = inputs.pin_file(ROOT, intake['accepted_bindings37_helper'])
        require(bindings_helper.resolve() == Path(accepted_bindings37.__file__).resolve()
                and sha(bindings_helper) == BINDINGS_HELPER_PIN,
                'Frozen accepted OriginalBindings37 restoration helper differs')
        bindings_package = args.originalbindings37_package.resolve()
        required_bindings = intake['required_originalbindings37_package']
        require(required_bindings['sha256'] == accepted_bindings37.PACKAGE_SHA256
                and required_bindings['bytes'] == accepted_bindings37.PACKAGE_BYTES
                and required_bindings['receipt_sha256'] == accepted_bindings37.RECEIPT_SHA256
                and required_bindings['source_sha256'] == accepted_bindings37.SOURCE_SHA256
                and required_bindings['object_sha256'] == accepted_bindings37.OBJECT_SHA256,
                'Frozen accepted OriginalBindings37 package specification differs')
        accepted111 = accepted_bindings37.restore(bindings_package, envroot, run,
                                                  dependencies, LIMITS, LEAN_PIN)
        require(len(dependencies) == 106, 'Exact accepted39 plus Local37 plus bindings111 closure differs')
        receipt['originalbindings37_prerequisite'] = accepted111['record']
        receipt['accepted_originalbindings37_import_modules'] = 1
        receipt['accepted_bindings37_controller_sha256'] = BINDINGS_HELPER_PIN
        prerequisite_pins.update(accepted111['evidence_pins'])
        save()
"""
    text = replace_once(text, "        receipt['phase'] = 'target_preflight'", insert + "        receipt['phase'] = 'target_preflight'")
    text = replace_once(text, "                                   'local37_receipt_sha256': binding['receipt_sha256'],",
        "                                   'accepted_bindings37_helper_sha256': BINDINGS_HELPER_PIN,\n"
        "                                   'originalbindings37_package_sha256': accepted_bindings37.PACKAGE_SHA256,\n"
        "                                   'originalbindings37_receipt_sha256': accepted_bindings37.RECEIPT_SHA256,\n"
        "                                   'originalbindings37_object_sha256': accepted_bindings37.OBJECT_SHA256,\n"
        "                                   'local37_receipt_sha256': binding['receipt_sha256'],")
    text = replace_once(text, "                    'Continuation controller changed at ' + boundary)",
        "                    'Continuation controller changed at ' + boundary)\n"
        "            require(sha(bindings_helper) == BINDINGS_HELPER_PIN\n"
        "                    and bindings_package.stat().st_size == accepted_bindings37.PACKAGE_BYTES\n"
        "                    and sha(bindings_package) == accepted_bindings37.PACKAGE_SHA256,\n"
        "                    'Accepted bindings prerequisite/controller changed at ' + boundary)")
    assert stage_loop(text) == stage_loop(old)
    write(OUT / 'programs/run_original_core37_ci.py', text)
    return intake, old, text

def adapt_workflow(archive=None, contents=None, members=None):
    prior = yaml.safe_load((BASE / 'original_bindings37_delivery/original_bindings37_standalone.yml').read_text())
    def strings(value):
        if isinstance(value, dict):
            return {strings(k): strings(v) for k, v in value.items()}
        if isinstance(value, list):
            return [strings(v) for v in value]
        if not isinstance(value, str):
            return value
        for a, b in [('OriginalBindings37', 'OriginalCore37'),
                     ('originalbindings37', 'originalcore37'),
                     ('original_bindings37', 'original_core37'), ('63c40d94', '9bef19e3')]:
            value = value.replace(a, b)
        return value
    doc = strings(prior)
    doc['on']['push']['paths'] = [ARCHIVE_REL, WORKFLOW_REL]
    job = doc['jobs']['originalcore37']
    job['env'].update({
        'P196_ARCHIVE_SHA256': archive['sha256'] if archive else '__ARCHIVE_SHA256__',
        'P196_ARCHIVE_BYTES': str(archive['bytes']) if archive else '__ARCHIVE_BYTES__',
        'P196_CONTENTS_SHA256': contents['sha256'] if contents else '__CONTENTS_SHA256__',
        'P196_MEMBER_COUNT': str(members) if members else '__MEMBER_COUNT__',
        'P196_BINDINGS37_PACKAGE_REL': PACKAGE_REL,
        'P196_BINDINGS37_PACKAGE_SHA256': PACKAGE_PIN,
        'P196_BINDINGS37_PACKAGE_BYTES': str(PACKAGE_BYTES)})
    steps = job['steps']
    steps[1]['name'] = 'Checkout frozen Core37 intake and accepted prerequisite packages'
    assert '/' + PACKAGE_REL not in steps[1]['with']['sparse-checkout']
    steps[1]['with']['sparse-checkout'] += '/' + PACKAGE_REL + '\n'
    steps[2]['name'] = 'Verify frozen intakes and actual accepted prerequisite packages'
    added = """bindings_path=Path(os.environ['P196_BINDINGS37_PACKAGE_REL'])
bindings_raw=bindings_path.read_bytes()
if len(bindings_raw)!=int(os.environ['P196_BINDINGS37_PACKAGE_BYTES']) or hashlib.sha256(bindings_raw).hexdigest()!=os.environ['P196_BINDINGS37_PACKAGE_SHA256']:raise SystemExit('Accepted OriginalBindings37 package identity differs')
(out/'OriginalBindings37_PACKAGE.json').write_text(json.dumps({'repository_path':os.environ['P196_BINDINGS37_PACKAGE_REL'],'sha256':os.environ['P196_BINDINGS37_PACKAGE_SHA256'],'bytes':len(bindings_raw)},indent=2)+'\\n')
"""
    steps[2]['run'] = replace_once(steps[2]['run'], "binding=Path(os.environ['P196_BINDING_REL']).read_bytes()", added + "binding=Path(os.environ['P196_BINDING_REL']).read_bytes()")
    steps[7]['name'] = 'Strict Core37 compile then same-object replay then 3 imported audits'
    old_arg = '  --work-dir "$RUNNER_TEMP/p196-originalcore37-output/gate" \\\n'
    new_arg = '  --originalbindings37-package "$GITHUB_WORKSPACE/$P196_BINDINGS37_PACKAGE_REL" \\\n' + old_arg
    steps[7]['run'] = replace_once(steps[7]['run'], old_arg, new_arg)
    steps[8]['with']['path'] += '${{ runner.temp }}/p196-originalcore37-output/OriginalBindings37_PACKAGE.json\n'
    return doc

def main():
    intake, old, runner = prepare_source_and_runner()
    write(OUT / 'README.md', """# OriginalCore37 hosted gate

This source-only packet contains exactly three Core37 endpoints over the37
accepted original cases. Native stages compile this target, replay that same object
with the official checker, and audit its three imported endpoints. Prior39 modules,
Local37, and OriginalBindings37 are restored from accepted bytes. Core37 remains
unverified until its own three stages pass.

The separately checked-in accepted111 package is bound by exact outer/member hashes,
its actual successful receipt,111 imported audits, and104 exact dependency pins.
Its source/object pair is restored only after validating this evidence. The accepted
Local37 binding is unchanged. Checker reuse retains original official source/build
provenance. Each target stage retains1CPU/8GiB/1200second limits and64MiB stack.
The native stage loop is byte-identical to the accepted111 controller, including
atomic receipts, stop-first-failure, and genuine successful-prefix reuse.

Root controls publication and CI launch. Preparation performs no native execution,
network publication, or ref mutation. Remaining27 and64-case consumers are excluded.
""")
    for program in (OUT / 'programs').glob('*.py'):
        ast.parse(program.read_text(), filename=str(program))
    old_ast, new_ast = ast.parse(old), ast.parse(runner)
    unchanged = ['require_compiled_object', 'limits', 'stop_process', 'interrupted', 'tool_environment', 'reuse_prefix']
    for name in unchanged:
        a = next(n for n in old_ast.body if isinstance(n, ast.FunctionDef) and n.name == name)
        b = next(n for n in new_ast.body if isinstance(n, ast.FunctionDef) and n.name == name)
        assert ast.dump(a) == ast.dump(b)
    draft = adapt_workflow()
    blocks = 0
    for step in draft['jobs']['originalcore37']['steps']:
        for block in re.finditer(r"python3 - <<'([A-Z]+)'\n(.*?)\n\1", step.get('run', ''), re.S):
            ast.parse(block.group(2))
            blocks += 1
    assert blocks == 5
    review = {
        'schema': 'p196-r59-originalcore37-controller-source-review-v1',
        'status': 'SOURCE_SELF_REVIEW_PASS_NATIVE_PENDING',
        'source_sha256': SOURCE_PIN, 'source_bytes': 17756,
        'endpoint_count': 3, 'endpoint_sequence_sha256': intake['endpoint_sequence_sha256'],
        'mathematical_source_independent_review_sha256': '3b69701e9e43a14984de7ddd293cfa6e11d5ca79435815004dc0526d87295488',
        'source_declarations_and_prints_must_equal_endpoints': True,
        'native_stage_loop_byte_identical_to_accepted111': True,
        'native_stage_loop_sha256': digest(stage_loop(runner).encode()),
        'unchanged_resource_and_prefix_function_asts': unchanged,
        'transport_helper_changes': ['module docstring', 'intake pin'],
        'accepted_import_modules': {'global': 39, 'Local37': 1, 'OriginalBindings37': 1},
        'accepted_originalbindings37_package_sha256': PACKAGE_PIN,
        'accepted_originalbindings37_helper_sha256': HELPER_PIN,
        'python_ast': 'PASS', 'embedded_workflow_python_blocks_parsed': blocks,
        'workflow_push_paths': draft['on']['push']['paths'],
        'original_local37_binding_unchanged': True,
        'native_runs': 0, 'ref_mutations': 0, 'ci_dispatches': 0, 'publications': 0}
    write_json(OUT / 'SOURCE_REVIEW.json', review)
    paths = sorted(p for p in OUT.rglob('*') if p.is_file() and p.name != 'CONTENTS.json')
    assert not any('__pycache__' in p.parts for p in paths)
    write_json(OUT / 'CONTENTS.json', {
        'schema': 'p196-r59-originalcore37-intake-contents-v1', 'files': [row(p, OUT) for p in paths]})
    paths = sorted([*paths, OUT / 'CONTENTS.json'])
    archive = DELIVERY / 'original_core37_ci.tar.gz'
    with archive.open('wb') as raw:
        with gzip.GzipFile(fileobj=raw, mode='wb', filename='', mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode='w', format=tarfile.PAX_FORMAT) as tar:
                for path in paths:
                    data = path.read_bytes()
                    member = tarfile.TarInfo(str(path.relative_to(OUT)))
                    member.size, member.mode, member.mtime = len(data), 0o444, 0
                    tar.addfile(member, io.BytesIO(data))
    workflow = adapt_workflow(row(archive), row(OUT / 'CONTENTS.json'), len(paths))
    def string(dumper, value):
        return dumper.represent_scalar('tag:yaml.org,2002:str', value, style='|' if '\n' in value else None)
    yaml.SafeDumper.add_representer(str, string)
    workflow_path = DELIVERY / 'original_core37_standalone.yml'
    write(workflow_path, yaml.safe_dump(workflow, sort_keys=False, width=120))
    assert yaml.safe_load(workflow_path.read_text()) == workflow
    delivery = {
        'schema': 'p196-r59-originalcore37-delivery-v1',
        'status': 'FROZEN_SOURCE_REVIEWED_PENDING_INDEPENDENT_CONTROLLER_REVIEW_AND_AUTHORIZED_GATE',
        'archive': row(archive), 'workflow': row(workflow_path),
        'runner': row(OUT / 'programs/run_original_core37_ci.py'),
        'input_controller': row(OUT / 'programs/continuation_inputs.py'),
        'accepted_bindings37_controller': row(OUT / 'programs/accepted_bindings37.py'),
        'intake': row(OUT / 'intake.json'), 'contents': row(OUT / 'CONTENTS.json'),
        'source_review': row(OUT / 'SOURCE_REVIEW.json'), 'lean_target': row(OUT / SOURCE),
        'archive_regular_members': len(paths), 'endpoint_count': 3,
        'accepted_global_modules': 39, 'accepted_local37_modules': 1, 'accepted_originalbindings37_modules': 1,
        'accepted_originalbindings37_package': intake['required_originalbindings37_package'],
        'actual_local37_binding_sha256': intake['actual_prerequisite_binding_sha256'],
        'archive_repository_path': ARCHIVE_REL, 'workflow_repository_path': WORKFLOW_REL,
        'native_stage_loop_sha256': review['native_stage_loop_sha256'],
        'old_workflow_paths_unchanged': True,
        'source_permission_constraints': 'Root controls publication/CI launch; preparation is source/hash work only. Accepted imports and checker bytes are reused without old native gates.',
        'native_runs': 0, 'ref_mutations': 0, 'ci_dispatches': 0, 'publications': 0}
    write_json(DELIVERY / 'delivery.json', delivery)
    print(json.dumps({k: delivery[k] for k in ['archive', 'workflow', 'runner', 'input_controller',
        'accepted_bindings37_controller', 'intake', 'contents', 'archive_regular_members', 'native_stage_loop_sha256']}, indent=2))

if __name__ == '__main__':
    main()
