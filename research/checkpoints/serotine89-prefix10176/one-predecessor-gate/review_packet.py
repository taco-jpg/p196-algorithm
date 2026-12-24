#!/usr/bin/env python3
"""Narrow data-only review. Never calls preflight, archive loaders, Lean, or checker."""
from pathlib import Path
from collections import Counter
import ast, hashlib, json, re, types

PACKET = Path(__file__).resolve().parent
BASE = PACKET.parent
REPO = PACKET.parents[3]
checks = []

def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(path): return json.loads(path.read_text())
def check(name, condition, detail=None):
    assert condition, name
    checks.append({'name': name, 'status': 'PASS', **({'detail': detail} if detail is not None else {})})
def functions(text):
    tree = ast.parse(text)
    return {n.name: ast.dump(n, include_attributes=False) for n in tree.body if isinstance(n, ast.FunctionDef)}
def git_blob(raw): return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
def compact(text): return re.sub(r'\s+', '', text)
def forbidden(*args, **kwargs): raise AssertionError('Archive/preflight execution forbidden in this review')

plan = read(PACKET / 'plan.json')
delta = read(PACKET / 'transport-delta.json')
held = read(PACKET / 'HELD.json')
selection = read(PACKET / 'selected-inputs.json')
target = 'P196.Prefix10176.OnePredecessorSixHeads'
endpoint = target + '.physical_one_predecessor_six_heads'
foundation = 'P196.Foundations.LychrelDigitSums'
transport = 'P196.Prefix10171.Branch1279.PhysicalTransport'
check('held_single_target_contract', held['status'] == 'HELD' and plan['status'] == 'FROZEN_SOURCE_ONLY'
      and plan['target'] == target and plan['endpoints'] == [endpoint])
check('exact_two_object_closure', plan['direct_imports'] == [transport]
      and plan['accepted_project_modules'] == [foundation, transport]
      and plan['scope']['accepted_project_imports'] == 2)
check('one_module_one_endpoint_three_new_stages', all(plan['scope'][k] == 1 for k in (
    'new_target_modules', 'new_endpoints', 'new_target_compiles', 'new_target_same_object_replays',
    'explicit_imported_expected_type_audits', 'explicit_expected_type_examples')))
check('zero_old_proof_or_runtime_work', all(plan['scope'][k] == 0 for k in (
    'accepted_dependency_compiles', 'accepted_dependency_replays', 'runtime_rebuilds'))
      and plan['scope']['new_target_acceptance_claim'] is False)

before = (BASE / 'preflight_inputs.py').read_text()
after = (PACKET / 'preflight_inputs.py').read_text()
old_control = (BASE / 'verify_ninefourth.py').read_text()
new_control = (PACKET / 'verify_one_predecessor.py').read_text()
old_workflow = (BASE / 'sparse-seventeen-forward-gate/workflow.yml.txt').read_text()
workflow = (PACKET / 'workflow.yml.txt').read_text()
check('accepted_original_baseline_pins', sha(before.encode()) == 'd4f8fafcff278fdafacabb2d9f9f14f98966e7d15caa7f88fbb9c7a94e296dac'
      and sha(old_control.encode()) == 'a623f89a01d15f56547e113ab23b53ae9c40482dafa58687387fdab9e9542460'
      and sha(old_workflow.encode()) == '3076b712ee499e405ca55fb4c8d63c604f27e3bfb55e9e059090ef69a4e7157d')
for name in ('build_packet.py', 'review_packet.py', 'preflight_inputs.py', 'verify_one_predecessor.py'):
    ast.parse((PACKET / name).read_text(), filename=name)
check('all_packet_python_syntax', True)
old_functions, new_functions = functions(before), functions(after)
unchanged_functions = [n for n in old_functions if n != 'preflight']
check('original20_loader_and_helpers_ast_identity', set(old_functions) == set(new_functions)
      and all(old_functions[n] == new_functions[n] for n in unchanged_functions), unchanged_functions)
start, end = '    blobs = load_selected(intake, archives)', '    packet_bindings = {}'
check('original20_receipt_dependency_block_byte_identity', before[before.index(start):before.index(end)]
      == after[after.index(start):after.index(end)])
old_funcs, new_funcs = functions(old_control), functions(new_control)
runtime_names = ['write', 'now', 'modpath', 'check_frozen', 'axiom_output', 'stage', 'runtime', 'collect']
check('runtime_parser_limits_and_collection_ast_identity', all(old_funcs[n] == new_funcs[n] for n in runtime_names), runtime_names)
expected_control = old_control.replace('REPO=PACKET.parents[2]', 'REPO=PACKET.parents[3]')
expected_control = expected_control.replace("'accepted_import_count':2,'new_endpoint_count':3", "'accepted_import_count':2,'new_endpoint_count':1")
expected_control = expected_control.replace('ONE_MODULE_THREE_ENDPOINTS_STRICT_PASS', 'ONE_MODULE_ONE_ENDPOINT_STRICT_PASS')
expected_control = expected_control.replace('r89-ninefourth-evidence', 'r89-one-predecessor-evidence')
check('controller_only_four_approved_replacements', new_control == expected_control)
check('single_audit_interface_preserved', "shutil.copyfile(inputs['audit_path'],audit);assert sha(audit)==inputs['audit_sha256']" in new_control)
check('new_packet_and_external_paths_frozen', "for p in [*archives.values(), identity_path, rules_path, source, audit, intake_path]" in after
      and "for p in PACKET.rglob('*')" in after)
check('recorded_generated_code_pins', all(delta[key] == sha(text.encode()) for key, text in (
    ('preflight_sha256', after), ('controller_sha256', new_control), ('workflow_sha256', workflow))))

# In-memory lexical admission only. Native and archive entry points are replaced
# with fail-closed sentinels before any admission function is used.
module = types.ModuleType('one_predecessor_review_only')
module.__file__ = str(PACKET / 'preflight_inputs.py')
exec(compile(after, module.__file__, 'exec'), module.__dict__)
for name in ('preflight', 'load_selected', 'materialize_selected'):
    setattr(module, name, forbidden)
check('relocated_repo_and_single_target_bindings', module.REPO == REPO and module.TARGETS == [target]
      and module.ENDPOINTS == {target: ['physical_one_predecessor_six_heads']})
saved = read(Path('/tmp/r89-fourth-gate-review-inputs.json'))['small_inputs']
helper_path = 'research/checkpoints/serotine69-twozero-20261224/lean_source.py'
helper = saved[helper_path]['content']
check('original_lexical_helper_pin', sha(helper.encode()) == module.RULES_SHA256
      == '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
rules = types.ModuleType('pinned_lexical_rules_only')
exec(compile(helper, '<original-pinned-lexical-helper>', 'exec'), rules.__dict__)
source = module.bound(REPO, plan['source'])
audit = module.bound(REPO, plan['audit'])
for kind, path in (('source', source), ('audit', audit)):
    raw = path.read_bytes()
    check(kind + '_all_frozen_pins', len(raw) == plan[kind]['bytes'] and sha(raw) == plan[kind]['sha256']
          and git_blob(raw) == plan[kind]['git_blob'])
source_clean = module.validate_lean(rules, source, [transport])
audit_clean = module.validate_lean(rules, audit, [target])
check('new_source_and_audit_lexical_admission', True)
check('exact_public_namespace_endpoint', re.findall(r'^namespace\s+(\S+)', source_clean, re.M) == [target]
      and re.findall(r'^theorem\s+(\w+)', source_clean, re.M) == ['physical_one_predecessor_six_heads'])
check('one_source_and_audit_axiom_query', re.findall(r'^\s*#print axioms\s+(\S+)', source_clean, re.M)
      == ['physical_one_predecessor_six_heads']
      and re.findall(r'^\s*#print axioms\s+(\S+)', audit_clean, re.M) == [endpoint])
check('one_complete_expected_type_example', len(re.findall(r'^\s*example\b', audit_clean, re.M)) == 1)
source_header = re.search(r'^theorem\s+physical_one_predecessor_six_heads\b([\s\S]*?)\s*:=\s*by\b', source_clean, re.M).group(1)
audit_header = re.search(r'^example\b([\s\S]*?)\s*:=\s*by\b', audit_clean, re.M).group(1)
check('complete_public_type_equals_audit_type', compact(source_header) == compact(audit_header))
application = r':=\s*(?:@\s*|by\s+exact\s+@?)(' + re.escape(target) + r'\.[A-Za-z_][A-Za-z_0-9]*)\b'
check('original_admission_application_rule', re.findall(application, audit_clean) == [endpoint])
named_pairs = re.findall(r'\(([A-Za-z_][A-Za-z_0-9]*)\s*:=\s*([A-Za-z_][A-Za-z_0-9]*)\)', audit_clean)
binders = ['Z', 'A', 'V', 'L', 'hV', 'haZ', 'hZA', 'hHeads']
check('all_eight_audit_arguments_applied', named_pairs == [(name, name) for name in binders]
      and plan['scope']['named_expected_type_arguments'] == 8)
source_review_path = module.bound(REPO, plan['source_review'])
source_review = read(source_review_path)
check('independent_source_contract_review_pin', sha(source_review_path.read_bytes())
      == '684e42282734507c7b41056e6fcf5f7c5723ae29963a5bf78afac7894211f848'
      and source_review['status'] == 'PASS_STATIC_CONTRACT' and source_review['blockers'] == []
      and source_review['source_sha256'] == plan['source']['sha256']
      and source_review['audit_sha256'] == plan['audit']['sha256'])

# This checks descriptor selection only; no archive is opened or materialized.
intake_path = module.bound(REPO, plan['dependency_intake'])
intake = read(intake_path)
check('original_two_module_intake_pin', sha(intake_path.read_bytes()) == module.INTAKE_SHA256
      and [item['module'] for item in intake['modules']] == [foundation, transport])
wanted = {}
def add(entry):
    if entry is not None: wanted[(entry['archive_id'], entry['member'])] = entry
f, t = intake['modules']
for item in (f, t):
    for kind in ('source', 'object', 'trace'): add(item[kind])
add(f['acceptance']['receipt'])
accepted = t['acceptance']
for kind in ('summary', 'audit_source', 'gate_plan', 'controller', 'original_runtime'): add(accepted[kind])
for stage in accepted['successful_stages']:
    add(stage['receipt'])
    for stream in stage['streams'].values(): add(stream)
check('all_twenty_original_member_descriptors_exact', selection['members'] == [wanted[k] for k in sorted(wanted)]
      and len(wanted) == selection['member_count'] == plan['scope']['selected_original_members'] == 20)
check('four_foundation_sixteen_transport_members', Counter(k[0] for k in wanted)
      == {'foundation_existing_tar': 4, 'transport_portable': 16})
check('original_archive_descriptors_unchanged', selection['archives'] == {k: intake['archives'][k]
      for k in ('foundation_existing_tar', 'transport_portable')})
check('honest_transport_absent_trace', t['trace'] is None and t['accepted_key'] is None
      and "no Transport trace exists." in after)
check('three_original_transport_stage_descriptors', [s['stage'] for s in accepted['successful_stages']]
      == ['compile', 'replay', 'audit'])

expected_workflow = old_workflow.replace('Strict Serotine89 sparse-seventeen forward', 'Strict Serotine89 one predecessor six heads')
expected_workflow = expected_workflow.replace('sparse-seventeen-forward', 'one-predecessor')
expected_workflow = expected_workflow.replace('verify_sparse_seventeen_forward.py', 'verify_one_predecessor.py')
for carrier in ('accepted-51672763206', 'accepted-51673662590', 'accepted-51678482564'):
    expected_workflow = expected_workflow.replace('            /research/checkpoints/serotine89-prefix10176/' + carrier + '/proof-evidence.zip\n', '')
check('workflow_only_names_paths_and_three_unused_carriers_changed', workflow == expected_workflow)
sparse_paths = re.findall(r'^\s+(/[^\s]+)\s*$', workflow, re.M)
expected_paths = ['/' + str(source.parent.relative_to(REPO)) + '/', '/' + str(PACKET.relative_to(REPO)) + '/',
    '/' + plan['dependency_intake']['path'], '/' + intake['archives']['transport_portable']['repository_path'],
    '/' + intake['archives']['foundation_existing_tar']['repository_path'],
    '/research/checkpoints/serotine69-twozero-20261224/producing-checker-identity.json', '/' + helper_path,
    '/.github/workflows/research-r89-one-predecessor-strict.yml', '/.gitignore']
check('minimal_nine_sparse_checkout_entries', sparse_paths == expected_paths)
check('fixed_finite69_cache_toolchain_and_workflow_limit', workflow.count(module.CACHE_KEY) == 2
      and 'fail-on-cache-miss: true' in workflow and 'timeout-minutes: 15' in workflow
      and 'research/serotine69-predecessor-cycle-verify-20261224' in workflow
      and 'ELAN_TOOLCHAIN: leanprover/lean4:v4.19.0' in workflow)
check('strict_one_cpu_eight_gib_original_stage', "'-j1','-s65536','-DwarningAsError=true','-DautoImplicit=false','-DElab.async=false'" in new_control
      and 'resource.RLIMIT_AS,(8*1024**3,)*2' in new_control
      and 'resource.RLIMIT_STACK,(64*1024**2,)*2' in new_control
      and 'resource.RLIMIT_CPU,(1200,)*2' in new_control and 'os.sched_setaffinity(0,{cpu})' in new_control)
check('held_without_installed_live_workflow', not (REPO / held['prospective_live_workflow']).exists()
      and held['live_workflow_installed'] is False)

archive_presence = {k: (REPO / spec['repository_path']).is_file() for k, spec in selection['archives'].items()}
files = {name: {'bytes': (PACKET / name).stat().st_size, 'sha256': sha((PACKET / name).read_bytes())}
         for name in ('plan.json', 'preflight_inputs.py', 'verify_one_predecessor.py', 'workflow.yml.txt',
                      'selected-inputs.json', 'transport-delta.json', 'transport-delta.patch', 'HELD.json',
                      'build_packet.py', 'review_packet.py')}
result = {'status': 'PASS_NARROW_HELD_GATE_REVIEW', 'review_scope': 'new target contract and two-import packet specialization only',
    'checks_passed': len(checks), 'checks': checks, 'findings': [], 'files': files,
    'target': target, 'endpoint': endpoint, 'source': plan['source'], 'audit': plan['audit'],
    'original_intake': plan['dependency_intake'], 'original_member_count': 20,
    'source_review': plan['source_review'], 'local_archive_presence': archive_presence,
    'runtime_policy': {'cpu_count': 1, 'address_space_bytes': 8 * 1024**3,
        'stack_bytes': 64 * 1024**2, 'stage_cpu_seconds': 1200, 'stage_wall_seconds': 1200,
        'workflow_minutes': 15, 'toolchain': module.TOOLCHAIN, 'cache_key': module.CACHE_KEY},
    'native_invocations': 0, 'old20_loader_executed': False, 'archive_reads': 0,
    'full_preflight_executed': False, 'materializations': 0, 'source_proof_edits': 0,
    'source_mathematical_review_repeated': False, 'external_writes': 0,
    'active_workflow_changes': 0, 'ref_mutations': 0, 'registry_changes': 0,
    'new_target_acceptance_claim': False,
    'limitations': ['Frozen source remains uncompiled in this held packet.',
        'Original Foundation/Transport archive bytes were not reopened; original accepted loader and receipt logic are unchanged.',
        'Git blob identifiers are computed file identities, not claims of new remote publication.',
        'Parent owns publication and activation.']}
(PACKET / 'narrow-review.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'status': result['status'], 'checks_passed': len(checks), 'findings': [],
    'plan_sha256': files['plan.json']['sha256'], 'review_sha256': sha((PACKET / 'narrow-review.json').read_bytes()),
    'local_archive_presence': archive_presence, 'native_invocations': 0, 'old20_loader_executed': False}))
