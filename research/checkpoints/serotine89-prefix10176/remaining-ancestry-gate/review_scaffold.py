#!/usr/bin/env python3
"""Scoped static and original-receipt review. No native Lean/checker invocation."""
from pathlib import Path
import ast, hashlib, json, re, types, zipfile

PACKET = Path(__file__).resolve().parent
OLD = PACKET.parent / 'fourth-chain-gate'
REPO = PACKET.parents[3]
checks = []
def check(name, condition, evidence=None):
    assert condition, name
    checks.append({'check': name, 'status': 'PASS', 'evidence': evidence})
def sha(raw): return hashlib.sha256(raw).hexdigest()
def load(path): return json.loads(path.read_text())
def functions(text):
    return {node.name: ast.dump(node, include_attributes=False)
            for node in ast.parse(text).body if isinstance(node, ast.FunctionDef)}
def section(text, start, end): return text[text.index(start):text.index(end)]

op = (OLD / 'preflight_inputs.py').read_text()
oc = (OLD / 'verify_fourth_chain.py').read_text()
np = (PACKET / 'preflight_inputs.py').read_text()
nc = (PACKET / 'verify_remaining_ancestry.py').read_text()
check('baseline_preflight_unchanged', sha(op.encode()) == 'ba09f43400273cd85002c0ebaefb8e2a613023ed646e873f748b85318bb1022f')
check('baseline_controller_unchanged', sha(oc.encode()) == '56be62995fa45423488e3f18f59e5605bbf87e4fca3920bf961c7244a3d2082c')
for path in sorted(PACKET.glob('*.py')): ast.parse(path.read_text())
check('all_scaffold_python_syntax', True)
old_functions, new_functions = functions(oc), functions(nc)
for name in ('write', 'now', 'modpath', 'check_frozen', 'axiom_output', 'stage', 'runtime', 'collect'):
    check('controller_' + name + '_unchanged', old_functions[name] == new_functions[name])
old_functions, new_functions = functions(op), functions(np)
for name in ('sha', 'read', 'relative', 'bound', 'validate_lean', 'load_selected', 'materialize_selected'):
    check('preflight_' + name + '_unchanged', old_functions[name] == new_functions[name])
check('foundation_transport_validation_unchanged',
      section(op, '    blobs = load_selected(intake, archives)', "    nine_path = bound(PACKET, plan['ninefourth_intake'])") ==
      section(np, '    blobs = load_selected(intake, archives)', "    growing_path = bound(PACKET, plan['growing_intake'])"))
plan = load(PACKET / 'plan.json'); item = plan['modules'][0]
check('exact_new_scope_one_module_two_endpoints', plan['expected_module_count'] == len(plan['modules']) == 1 and plan['expected_endpoint_count'] == len(item['endpoints']) == 2)
check('exact_new_module', item['module'] == 'P196.Prefix10176.RemainingPredecessorFourth')
check('exact_three_import_closure', plan['accepted_project_modules'] == ['P196.Foundations.LychrelDigitSums', 'P196.Prefix10171.Branch1279.PhysicalTransport', 'P196.Prefix10176.GrowingPredecessorFourth'])
check('frozen_plan_no_old_proof', plan['status'] == 'FROZEN_SOURCE_ONLY' and plan['original_dependency_proofs'] == 0)
check('scope_counters_and_success_status', "'accepted_import_count':3,'new_endpoint_count':2" in nc and
      "receipt['new_compiles']==receipt['new_replays']==receipt['new_imported_audits']==1" in nc and
      "receipt['status']='ONE_MODULE_TWO_ENDPOINTS_STRICT_PASS'" in nc)
check('unchanged_three_stage_commands', section(oc, '   commands=', '   accepted_object=None') == section(nc, '   commands=', '   accepted_object=None'))
check('old_proof_counters_zero', "'old_dependency_compiles':0,'old_dependency_replays':0" in nc)
saved = load(Path('/tmp/r89-fourth-gate-review-inputs.json'))['small_inputs']
helper = saved['research/checkpoints/serotine69-twozero-20261224/lean_source.py']['content']
check('original_lexical_helper_identity', sha(helper.encode()) == '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
rules = types.ModuleType('scoped_original_rules')
exec(compile(helper, '<pinned-original-lean-rules>', 'exec'), rules.__dict__)
preflight = types.ModuleType('remaining_preflight_review')
preflight.__file__ = str(PACKET / 'preflight_inputs.py')
exec(compile(np, preflight.__file__, 'exec'), preflight.__dict__)
source_path = REPO / item['source']['path']; audit_path = REPO / item['audit']['path']
for kind, path in (('source', source_path), ('audit', audit_path)):
    raw = path.read_bytes()
    check('frozen_remaining_' + kind, len(raw) == item[kind]['bytes'] and sha(raw) == item[kind]['sha256'], item[kind])
source = preflight.validate_lean(rules, source_path, item['direct_imports'])
audit = preflight.validate_lean(rules, audit_path, [item['module']])
check('source_and_audit_lexical_admission', True)
names = item['endpoints']
check('exact_source_axiom_queries', [item['module'] + '.' + n for n in re.findall(r'^[ \t]*#print axioms\s+(\S+)', source, re.M)] == names)
check('exact_audit_axiom_queries', re.findall(r'^[ \t]*#print axioms\s+(\S+)', audit, re.M) == names)
check('two_full_audit_examples', len(re.findall(r'^[ \t]*example\b', audit, re.M)) == 2)
application = r':=\s*(?:@\s*|by\s+exact\s+@?)(' + re.escape(item['module']) + r'\.[A-Za-z_][A-Za-z_0-9]*)\b'
check('both_exact_audit_applications', re.findall(application, audit) == names)
headers = re.findall(r'^theorem\s+(\w+)\s+(.*?)\s*:= by', source, re.M | re.S)
examples = re.findall(r'^example\s+(.*?)\s*:= by', audit, re.M | re.S)
check('full_expected_types_match_source_headers', len(headers) == len(examples) == 2 and
      [item['module'] + '.' + name for name, _ in headers] == names and
      [re.sub(r'\s+', ' ', h).strip() for _, h in headers] == [re.sub(r'\s+', ' ', h).strip() for h in examples])
growing = load(PACKET / 'growing-intake.json')
check('growing_descriptor_frozen', sha((PACKET / 'growing-intake.json').read_bytes()) == plan['growing_intake']['sha256'])
identity_text = saved['research/checkpoints/serotine69-twozero-20261224/producing-checker-identity.json']['content']
check('original_checker_identity_receipt', sha(identity_text.encode()) == preflight.IDENTITY_SHA256)
identity = json.loads(identity_text); intake = load(REPO / plan['dependency_intake']['path'])
selected, archive, acceptance = preflight.load_accepted_growing(growing, rules, intake, identity)
check('actual_growing_loader_passed', len(selected) == 14, acceptance)
with zipfile.ZipFile('/tmp/r89-fourth-chain-original.zip') as original:
    check('fourteen_members_identical_to_full_original', all(original.read(name) == data for (_, name), data in selected.items()))
check('honest_absent_trace', growing['trace'] is None and growing['accepted_key'] is None and
      "'object_sha256': growing['object_sha256'], 'trace_path': None, 'trace_sha256': None" in np)
check('global_producer_context_two_four_four', acceptance['producer_module_count'] == 2 and acceptance['producer_endpoint_count'] == acceptance['producer_import_count'] == 4)
check('growing_object_exact_pin', growing['object_bytes'] == 820824 and growing['object_sha256'] == 'd87c3d1732ac68060dc0a7a61506a965da4d7429575f4fbcde04a8644840bc9d')
wanted = set()
def add(entry):
    if entry is not None: wanted.add((entry['archive_id'], entry['member']))
foundation, transport = intake['modules']
for old in (foundation, transport):
    for kind in ('source', 'object', 'trace'): add(old[kind])
add(foundation['acceptance']['receipt']); accepted = transport['acceptance']
for kind in ('summary', 'audit_source', 'gate_plan', 'controller', 'original_runtime'): add(accepted[kind])
for stage in accepted['successful_stages']:
    add(stage['receipt'])
    for stream in stage['streams'].values(): add(stream)
check('selected_member_union_exactly_34', len(wanted) == 20 and len(wanted | set(selected)) == 34)
check('foundation_four_transport_sixteen', sum(k[0] == 'foundation_existing_tar' for k in wanted) == 4 and sum(k[0] == 'transport_portable' for k in wanted) == 16)
ow = (OLD / 'workflow.yml.txt').read_text(); nw = (PACKET / 'workflow.yml.txt').read_text()
check('same_immutable_checker_cache', preflight.CACHE_KEY in nw and
      section(ow, '      - name: Restore only', '      - name: Install the exact') == section(nw, '      - name: Restore only', '      - name: Install the exact'))
check('same_toolchain_setup', section(ow, '      - name: Install the exact', '      - name: Strict compile').replace('r89-fourth-chain-evidence', 'r89-remaining-ancestry-evidence') == section(nw, '      - name: Install the exact', '      - name: Strict compile'))
check('workflow_limits_unchanged', 'timeout-minutes: 15' in nw and 'cancel-in-progress: false' in nw and 'include-hidden-files: true' in nw and 'retention-days: 30' in nw)
check('workflow_template_only_inactive', not (REPO / '.github/workflows/research-r89-remaining-ancestry-strict.yml').exists())
sparse = re.findall(r'^            (/\S+)\s*$', nw, re.M)
check('sparse_excludes_unneeded_object_archives', not any('accepted-51672763206' in p or 'accepted-51673662590' in p or 'fourth-chain-gate/' in p for p in sparse))
check('sparse_contains_actual_growing_archive', '/' + growing['archive']['repository_path'] in sparse)
missing = [intake['archives'][key]['repository_path'] for key in ('foundation_existing_tar', 'transport_portable')
           if not (REPO / intake['archives'][key]['repository_path']).exists()]
files = {str(p.relative_to(PACKET)): {'bytes': p.stat().st_size, 'sha256': sha(p.read_bytes())}
         for p in sorted(PACKET.iterdir()) if p.is_file() and not p.name.startswith('static-review.')}
report = {'status': 'SCOPED_STATIC_AND_ORIGINAL_GROWING_RECEIPT_PASS', 'checks_passed': len(checks),
    'findings': [], 'checks': checks, 'files': files,
    'native_invocations_by_review': 0, 'full_preflight_executed': False, 'workflow_activated': False,
    'new_module_count': 1, 'new_endpoint_count': 2, 'accepted_import_count': 3,
    'selected_original_member_count': 34, 'original_growing_stage_receipts': acceptance['stage_receipts'],
    'missing_local_archive_carriers': missing,
    'limitations': ['Foundation/Transport original archive loaders and receipt validation unchanged; full local preflight was not run.',
                    'Remaining endpoints uncompiled in this review. Growing original receipts inspected.',
                    'No ref update, workflow activation, new Lean compile, or new checker replay.'],
    'source_public_types': {item['module'] + '.' + name: h for name, h in headers}}
(PACKET / 'static-review.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'checks_passed': len(checks), 'findings': [],
    'growing_original_members': len(selected), 'full_preflight_executed': False, 'native_invocations': 0,
    'plan_sha256': sha((PACKET / 'plan.json').read_bytes())}))
