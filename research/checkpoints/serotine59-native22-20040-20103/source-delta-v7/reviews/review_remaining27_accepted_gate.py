#!/usr/bin/env python3
"""Independent bounded source/API review. No Lean, checker, network, or restoration."""
from pathlib import Path, PurePosixPath
import ast
import collections
import datetime
import hashlib
import json
import re
import subprocess
import tarfile
import yaml

W = Path('/workspace/scratch/e7d374d77b0e/work59')
NEW = W / 'remaining27_accepted_ci'
OLD = W / 'remaining27_ci'
DELIVERY = W / 'remaining27_accepted_delivery'
checks = collections.Counter()

def check(value, label, category='source'):
    if not value:
        raise AssertionError(label)
    checks[category] += 1

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def read_json(path):
    return json.loads(path.read_bytes())

def record(path):
    raw = path.read_bytes()
    return {'path': str(path), 'bytes': len(raw), 'sha256': digest(raw)}

def functions(raw):
    tree = ast.parse(raw)
    return {n.name: n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}

def same_ast(a, b):
    return ast.dump(a, include_attributes=False) == ast.dump(b, include_attributes=False)

delivery = read_json(DELIVERY / 'delivery.json')
expected = {
    'archive': '519ac66a063a7c127f2bbf8b1a25e0bc630fecb6758399d9f550e91d49455be8',
    'workflow': 'e1b5cd01a03ef3aa77bd9a8dd9a4301c6b2b2ae83f3df7c07cc0ed6f76752e43',
    'runner': 'a5934259daace8b052e1bc9f6cbdb42f91ba5c658e4282a1fea1587cf026f588',
    'input_controller': '79180ba2928a2a69b70d95a5a55a3d5b4da1e506d7970d41c7bb31dce9749cc7',
    'checker_transport': 'f64a52d13e805a81e19d00d32db1d56efb94c35df0e7ba4f2c924a5e60b7d46d',
    'grouped_binding': 'f3bff19de9e34fdff4191ddabcdbf2e5ae84e45c8e8bf2d9c3559d12e5797e92',
    'intake': '8febf67288200c2ce6af1abd59fe2005c4b3c6ddd4951738debc566ced3d6805',
    'contents': '4e238ee36c46d1ac945b7dad54c97f1cb79eec27ef1ab1e0d8442e41a03c5f87',
}
for field, pin in expected.items():
    item = delivery[field]
    check(item['sha256'] == pin and record(Path(item['path'])) == item,
          'Exact delivery file: ' + field, 'pins')

contents = read_json(NEW / 'CONTENTS.json')
rows = {row['path']: row for row in contents['files']}
check(len(rows) == len(contents['files']) == 24, '24 distinct inventory rows', 'archive')
with tarfile.open(delivery['archive']['path'], 'r:gz') as archive:
    members = archive.getmembers()
    names = [member.name for member in members]
    check(len(names) == len(set(names)) == 25, '25 unique archive members', 'archive')
    check(set(names) == set(rows) | {'CONTENTS.json'}, 'Exact archive inventory', 'archive')
    for member in members:
        name = PurePosixPath(member.name)
        check(member.isfile() and name.parts and not name.is_absolute()
              and '..' not in name.parts and name.as_posix() == member.name,
              'Regular canonical member: ' + member.name, 'archive')
        raw = archive.extractfile(member).read()
        check(raw == (NEW / member.name).read_bytes(), 'Archive/directory identity: ' + member.name, 'archive')
        if member.name != 'CONTENTS.json':
            row = rows[member.name]
            check(len(raw) == row['bytes'] and digest(raw) == row['sha256'],
                  'Inventory pin: ' + member.name, 'archive')

intake, old_intake = read_json(NEW / 'intake.json'), read_json(OLD / 'intake.json')
new_fields = set(intake) - set(old_intake)
changed_fields = {key for key in set(intake) & set(old_intake) if intake[key] != old_intake[key]}
check(new_fields == {'accepted_checker_binding', 'accepted_checker_transport', 'grouped_actual_binding',
                     'grouped_actual_result', 'grouped_default_binding', 'historical_pending_attempt'},
      'Only declared actual donor/checker provenance fields added')
check(changed_fields == {'grouped_pending_head', 'grouped_pending_run', 'schema', 'status'}
      and not set(old_intake) - set(intake), 'Only declared intake identities changed')
for field in ['source', 'accepted19963_manifest', 'grouped_expected_controls', 'grouped_toolchain_closure',
              'grouped_actual_binding', 'grouped_actual_result', 'accepted_checker_binding', 'accepted_checker_transport']:
    item = intake[field]
    raw = (NEW / item['path']).read_bytes()
    check(digest(raw) == item['sha256'] and ('bytes' not in item or len(raw) == item['bytes']),
          'Intake transitive pin: ' + field, 'pins')
source = (NEW / intake['source']['path']).read_bytes()
check(source == (OLD / old_intake['source']['path']).read_bytes()
      and len(source) == 560991
      and digest(source) == '0d0d3cb2b4481cdcaf23006698b4b3b39d3bea4a9e886a53c65d63221a6544a0',
      'Unchanged original Remaining27 mathematical source')
namespaces, declarations, prints = [], [], []
for line in source.decode().splitlines():
    if re.fullmatch(r'namespace [A-Za-z0-9_.]+', line):
        namespaces.append(line.split()[1])
    elif re.fullmatch(r'end [A-Za-z0-9_.]+', line):
        check(namespaces.pop() == line.split()[1], 'Balanced source namespace', 'endpoints')
    else:
        theorem = re.match(r'theorem ([A-Za-z0-9_]+)\b', line)
        printed = re.fullmatch(r'#print axioms ([A-Za-z0-9_]+)', line)
        if theorem or printed:
            name = '.'.join(namespaces + [(theorem or printed).group(1)])
            (declarations if theorem else prints).append(name)
check(not namespaces and declarations == prints == intake['endpoints'], 'Exact declaration/audit sequence', 'endpoints')
check(len(declarations) == len(set(declarations)) == 81
      and digest(json.dumps(declarations, separators=(',', ':')).encode())
      == '1795fab9a920deab76d00301f3bb96dd808eda0c063b4327ad3f877eef9d2a36',
      '81 ordered endpoints', 'endpoints')
check(set(re.findall(r'SavedStep(\d+)Direct', '\n'.join(declarations)))
      == {str(n) for n in [*range(20053,20063),*range(20067,20071),*range(20073,20080),*range(20081,20087)]},
      'Exact 27 action IDs', 'endpoints')
direct_imports = [line.split()[1] for line in source.decode().splitlines() if line.startswith('import ')]
check(direct_imports == ['P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19963',
                         'P196.FoldedDFAMonitor.Native22Refutation.SavedRupNewRepresentatives20024_20035',
                         'Std.Sat.CNF.Relabel'], 'Unchanged direct imports')

old_runner = (OLD / 'programs/run_remaining27_ci.py').read_text()
new_runner = (NEW / 'programs/run_remaining27_ci.py').read_text()
old_helper = (OLD / 'programs/remaining27_inputs.py').read_text()
new_helper = (NEW / 'programs/remaining27_inputs.py').read_text()
check(digest(old_runner.encode()) == '8d6a239ab92525dc893013da4151975afe8a4244496575238551127d90bac7f7', 'Prior reviewed runner pin', 'pins')
check(digest(old_helper.encode()) == '6b1949f48290c58aa400b71812a08d284942ea3b71c56a2f3f56f2dba70dcec0', 'Prior reviewed helper pin', 'pins')
old_functions, new_functions = functions(old_runner), functions(new_runner)
check(set(old_functions) == set(new_functions), 'Runner declaration scope unchanged', 'ast')
unchanged_runner_functions = []
for name in old_functions:
    if name != 'main':
        check(same_ast(old_functions[name], new_functions[name]), 'Unchanged runner AST: ' + name, 'ast')
        unchanged_runner_functions.append(name)
old_functions, new_functions = functions(old_helper), functions(new_helper)
check(set(new_functions) - set(old_functions) == {'validate_accepted_checker'}, 'Single new checker-parent validator', 'ast')
unchanged_helper_functions = []
for name in old_functions:
    if name not in {'load_intake', 'validate_grouped'}:
        check(same_ast(old_functions[name], new_functions[name]), 'Unchanged helper AST: ' + name, 'ast')
        unchanged_helper_functions.append(name)
grouped_new = new_functions['validate_grouped']
check(len(grouped_new.body) == len(old_functions['validate_grouped'].body) + 1,
      'Only one binding guard added to grouped validator', 'ast')
check(all(same_ast(a,b) for a,b in zip(grouped_new.body[1:], old_functions['validate_grouped'].body, strict=True)),
      'Original grouped validator body unchanged', 'ast')
tail_start, tail_end = '        env = tool_environment(lean_root, envroot)', '\n    finally:\n'
tail = new_runner[new_runner.index(tail_start):new_runner.rindex(tail_end)]
old_tail = old_runner[old_runner.index(tail_start):old_runner.rindex(tail_end)]
check(tail == old_tail and digest(tail.encode()) == delivery['native_tail_sha256']
      == '29bb0da0b318931097e698a04211892ee6120d3f510147831f44b6ea52e33a44',
      'Unchanged native/failure tail at exact delivery boundaries', 'ast')
reuse_start = '        frozen, reused = None, []\n'
reuse_tail = new_runner[new_runner.index(reuse_start):new_runner.rindex('    finally:\n')]
check(reuse_tail == old_runner[old_runner.index(reuse_start):old_runner.rindex('    finally:\n')],
      'Unchanged full reuse/native/failure segment', 'ast')
original111 = W / 'original_bindings37_delivery/original_bindings37_ci.tar.gz'
check(digest(original111.read_bytes()) == '49795d160a38204df57e29475ef32804cfdb959fc05368875b4b9e73844768b9',
      'Original111 archive identity', 'pins')
with tarfile.open(original111, 'r:gz') as archive:
    check(archive.extractfile('programs/continuation_inputs.py').read()
          == (NEW / 'programs/local37_checker_transport.py').read_bytes(),
          'Checker transport byte-identical to reviewed Original111 helper', 'ast')
check((NEW/'Local37_ACCEPTED.json').read_bytes()
      == (W/'original_bindings37_delivery/Local37_ACCEPTED.json').read_bytes(),
      'Accepted Local37 checker descriptor unchanged', 'pins')

binding = read_json(NEW / 'Grouped_ACCEPTED.json')
actual = read_json(NEW / intake['grouped_actual_result']['path'])
check(binding['workflow_run_id'] == intake['grouped_pending_run'] == actual['run_id'] == 51663071231,
      'Actual accepted grouped run', 'donors')
check(binding['workflow_head_sha'] == intake['grouped_pending_head'] == actual['source_commit']
      == '950ff757ccd4faf63584c77ca063d7a44ed6da17', 'Actual grouped head', 'donors')
meta = actual['mathematical_artifact']
check(meta['id'] == binding['artifact_id'] == 17800131497
      and meta['name'] == binding['artifact_name'] and meta['size_in_bytes'] == binding['artifact_zip_bytes'] == 4499068
      and meta['digest'] == 'sha256:' + binding['artifact_zip_sha256'], 'Actual artifact metadata binding', 'donors')
for field, actual_field in [('canonical_report','actual_canonical_report'),('bound_receipt','actual_bound_receipt')]:
    a,b = binding[field],actual[actual_field]
    check(a['sha256'] == b['sha256'] and a['bytes'] == b['bytes'] and b['path'].endswith('/artifact/' + a['member']),
          'Actual grouped member: ' + field, 'donors')
for actual_field in ['grouped_donor','shared_composition']:
    row = actual[actual_field]
    for kind in ['source','object','trace']:
        a,b = binding['modules'][row['module']][kind], row[kind]
        check(a['sha256'] == b['sha256'] and a['bytes'] == b['bytes'] and b['path'].endswith('/artifact/'+a['member']),
              'Actual source/object/trace member: ' + actual_field + ':' + kind, 'donors')
check(actual['new_endpoint_count'] == 6 and actual['existing_dependency_endpoint_count'] == 5
      and actual['actual_official_kernel_replay']['status'] == actual['actual_imported_axiom_audit']['status'] == 'passed'
      and actual['actual_official_kernel_replay']['accepted_unchanged_count'] == 0,
      'Existing accepted grouped result has six new/five dependency audits and fresh replay', 'donors')
check(actual['strict_warning_as_error_configured'] is False,
      'Do not misstate canonical donor build as warningAsError compilation', 'donors')
rup = actual['shared_composition']
for kind in ['source','object']:
    check({k:rup[kind][k] for k in ['bytes','sha256']} == intake['shared_rupcomposition'][kind],
          'Shared RupComposition ' + kind, 'donors')

workflow_text = Path(delivery['workflow']['path']).read_text()
workflow = yaml.safe_load(workflow_text)
check(workflow['permissions'] == {'contents':'read','actions':'read'}, 'Read-only workflow permissions', 'workflow')
check(workflow['concurrency'] == {'group':'p196-serotine59-native22-remaining27-0d0d3cb2','cancel-in-progress':False},
      'Disjoint finite concurrency', 'workflow')
job = workflow['jobs']['remaining27']
check(len(workflow['jobs']) == 1 and job['runs-on'] == 'ubuntu-24.04' and job['timeout-minutes'] == 100,
      'Single bounded Remaining27 job', 'workflow')
check(job['env']['P196_ARCHIVE_SHA256'] == expected['archive']
      and int(job['env']['P196_ARCHIVE_BYTES']) == 324692
      and job['env']['P196_CONTENTS_SHA256'] == expected['contents']
      and int(job['env']['P196_MEMBER_COUNT']) == 25, 'Workflow pins match actual archive', 'workflow')
python_blocks, shell_blocks = 0,0
for step in job['steps']:
    if 'run' not in step:
        continue
    shell_blocks += 1
    run = step['run']
    completed = subprocess.run(['/bin/bash','-n'], input=run, text=True, capture_output=True)
    check(completed.returncode == 0, 'Bash parse: ' + step['name'] + ': ' + completed.stderr, 'workflow')
    for match in re.finditer(r"python3 - <<'([A-Z]+)'\n(.*?)\n\1(?:\n|$)", run, re.S):
        ast.parse(match.group(2)); python_blocks += 1
        check(True, 'Embedded Python parse: ' + step['name'], 'workflow')
check(shell_blocks == python_blocks == 5, 'All five shell and Python blocks parsed', 'workflow')
gate = next(step for step in job['steps'] if step['name'].startswith('Strict Remaining27'))
check(gate['timeout-minutes'] == 65, 'Bounded three-stage workflow step', 'workflow')
required_flags = {'--execute-authorized','--authorization-reference','--support-intake','--lean-root','--checker',
                  '--donor19963-artifact','--donor19963-artifact-metadata','--grouped-binding','--grouped-artifact',
                  '--grouped-artifact-metadata','--accepted-checker-artifact','--accepted-checker-artifact-metadata','--work-dir'}
flags = set(re.findall(r'--[a-z][a-z0-9-]*', gate['run']))
check(flags == required_flags | {'--reuse-from'}, 'Workflow/controller CLI boundary', 'workflow')
declared = set(re.findall(r"parser.add_argument\('(--[a-z0-9-]+)'", new_runner))
check(flags <= declared and '--checker-provenance' not in flags, 'Only declared CLI flags and accepted checker route', 'workflow')
upload = job['steps'][-1]
check(upload['if'] == 'always()' and upload['with']['include-hidden-files'] is True
      and upload['with']['overwrite'] is False and upload['with']['retention-days'] == 30,
      'Always retained immutable evidence', 'workflow')
for fragment in ['gate/receipt.json','gate/.runner.lock','gate/*.log','gate/ImportedAudit.lean',
                 'gate/reused_receipt.json','gate/prerequisite/','gate/checker_reuse/',
                 'SavedRup20040_20103Remaining27.lean','SavedRup20040_20103Remaining27.olean']:
    check(fragment in upload['with']['path'], 'Retained output: ' + fragment, 'workflow')

report = {
    'schema':'p196-r59-remaining27-accepted-independent-source-review-v1',
    'status':'SOURCE_API_REVIEW_PASS_ACTUAL_REMAINING27_NATIVE_GATE_PENDING',
    'reviewer':'root/bindings_closure',
    'reviewed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope':'Frozen actual-donor gate and exact diff against the previously reviewed Remaining27 gate. No target proof accepted by this review.',
    'frozen':{field:delivery[field] for field in expected},
    'checks_passed':sum(checks.values()),'checks_by_category':dict(checks),
    'archive_regular_members':25,'endpoint_count':81,'project_import_closure_modules':3,'project_source_object_files':6,
    'direct_imports':direct_imports,
    'unchanged_runner_functions':unchanged_runner_functions,
    'unchanged_helper_functions':unchanged_helper_functions,
    'unchanged_native_failure_segment':{'bytes':len(tail.encode()),'sha256':digest(tail.encode()),
        'start':'        env = tool_environment(lean_root, envroot)','end_exclusive':'newline before main finally cleanup'},
    'unchanged_reuse_native_failure_segment':{'bytes':len(reuse_tail.encode()),'sha256':digest(reuse_tail.encode())},
    'accepted_grouped_provenance':{'publication_commit':'aa69cd0f1d0de7a403908a2d85b4a3088e486442',
        'run_id':51663071231,'artifact_id':17800131497,'raw_zip_sha256':binding['artifact_zip_sha256'],
        'canonical_report':binding['canonical_report'],'bound_receipt':binding['bound_receipt'],
        'existing_ledger':binding['accepted_ledger'],'accepted_keys':actual['actual_official_kernel_replay']['accepted_module_keys']},
    'manual_source_findings':[
        'The exact accepted grouped descriptor adds a fail-closed hash guard. The original canonical report, verifier, frozen baseline, two-module/eleven-audit scope, same-object ledger checks and three-way RupComposition identity validator remain intact.',
        'validate_accepted_checker returns exactly the binding, receipt, archive and preserved-evidence API consumed by unchanged restore_accepted_checker. Only that restoration function is invoked; the old helper intake/restore39/main entry points are not invoked.',
        'Checker restoration requires accepted Local37 raw archive and receipt pins, official e11 commit/tree, original pinned compiler/release and preparer/runner identities, successful original build command, retained exact binary, build receipt/log and all 21 original official source files. It restores tool bytes without compiling or importing Local37 mathematics.',
        'Only RupComposition, SavedRupDirect19963 and SavedRupNewRepresentatives20024_20035 project source/object pairs enter lean_env. The new Remaining27 target and independent imported audit are written after exact source/endpoint checks.',
        'Fresh compilation requires absent target output. Official replay and imported audit retain the exact compiled object, every bound import/evidence/tool hash is checked at stage boundaries, and PASS requires all three stages plus exact ordered 81-endpoint permitted-axiom audit.',
        'Resource limits remain 8 GiB address space, 1200 wall/CPU seconds per stage, one thread/CPU and 64 MiB stack. Successful-prefix reuse still requires the same protocol/input identity/limits, uninterrupted stage order, exact retained object, log hashes and checker identity for replay/audit reuse.',
        'The workflow downloads only three exact prerequisite artifacts through pinned metadata/digests and authenticates GitHub API requests without forwarding authorization on a cross-host HTTPS redirect. Optional reuse selects one explicit prior attempt; current invocation supplies no reuse artifact by default.',
        'The workflow uses exact reviewed intake hashes and regular-file extraction; it retains atomic failure receipts, logs, same-object output, audit source, donor evidence and original checker provenance even on failure. No verifier/policy or accepted ledger is modified.'
    ],
    'source_repairs_required':[],
    'launch_source_review_pass':True,
    'remaining27_mathematical_acceptance':'PENDING_ACTUAL_STRICT_COMPILE_OFFICIAL_SAME_OBJECT_REPLAY_IMPORTED81_AUDIT',
    'review_limits':['Raw accepted donor archives were not downloaded or reopened during this review; exact already-published accepted result pins and the unchanged original validators were used.',
                    'The original canonical grouped build is not labeled warningAsError compilation. New Remaining27 compilation and imported audit do explicitly retain warningAsError=true.',
                    'This review does not execute Lean, the checker, the target controller, restoration, source compilation or a hosted workflow.'],
    'native_runs':0,'artifact_downloads':0,'restoration_runs':0,'ref_mutations':0,'new_mathematical_acceptance_claims':0,
    'review_script_sha256':digest(Path(__file__).read_bytes()),
}
destination = W / 'reviews/remaining27_accepted_gate_independent_review.json'
destination.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks_passed':report['checks_passed'],'report':record(destination)},indent=2))
