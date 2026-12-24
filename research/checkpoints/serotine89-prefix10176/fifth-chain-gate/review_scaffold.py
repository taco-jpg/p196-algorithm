#!/usr/bin/env python3
"""Review static gate policies and actual original FourthChain receipt intake only."""
from pathlib import Path
import ast, hashlib, json, re, types, zipfile
PACKET = Path(__file__).resolve().parent
BASE = PACKET.parent
REPO = PACKET.parents[3]
OLD = BASE / 'fourth-chain-gate'
def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(path): return json.loads(path.read_text())
checks = []
def check(name, condition, evidence=None):
    assert condition, name
    checks.append({'check': name, 'status': 'PASS', 'evidence': evidence})
def funcs(text): return {n.name: ast.dump(n, include_attributes=False) for n in ast.parse(text).body if isinstance(n, ast.FunctionDef)}
def section(text, start, end): return text[text.index(start):text.index(end)]
op = (OLD / 'preflight_inputs.py').read_text(); np = (PACKET / 'preflight_inputs.py').read_text()
oc = (OLD / 'verify_fourth_chain.py').read_text(); nc = (PACKET / 'verify_fifth_chain.py').read_text()
check('old_preflight_unchanged', sha(op.encode()) == 'ba09f43400273cd85002c0ebaefb8e2a613023ed646e873f748b85318bb1022f')
check('old_controller_unchanged', sha(oc.encode()) == '56be62995fa45423488e3f18f59e5605bbf87e4fca3920bf961c7244a3d2082c')
check('current_remaining_plan_unchanged', sha((BASE / 'remaining-ancestry-gate/plan.json').read_bytes()) == '9614ca56e0428292ff0add14b3d411b9d918bfdc26746dbcf92537325bee20c0')
for path in PACKET.glob('*.py'): ast.parse(path.read_text())
check('all_python_syntax', True)
old, new = funcs(oc), funcs(nc)
for name in ('write', 'now', 'modpath', 'check_frozen', 'axiom_output', 'stage', 'runtime', 'collect'):
    check('controller_' + name + '_unchanged', old[name] == new[name])
old, new = funcs(op), funcs(np)
for name in ('sha', 'read', 'relative', 'bound', 'validate_lean', 'load_selected', 'materialize_selected', 'load_accepted_ninefourth', 'load_accepted_furthergrowth'):
    check('intake_' + name + '_unchanged', old[name] == new[name])
check('original_four_import_receipt_validation_unchanged',
      section(op, '    blobs = load_selected(intake, archives)', '    destinations = materialize_selected') ==
      section(np, '    blobs = load_selected(intake, archives)', "    fourth_path = bound(PACKET, plan['fourthchain_intake'])"))
check('same_three_new_proof_commands', section(oc, '   commands=', '   accepted_object=None') == section(nc, '   commands=', '   accepted_object=None'))
check('strict_new_scope_counters', "'accepted_import_count':5,'new_endpoint_count':1" in nc and
      "receipt['new_compiles']==receipt['new_replays']==receipt['new_imported_audits']==1" in nc and
      "receipt['status']='ONE_MODULE_ONE_ENDPOINT_STRICT_PASS'" in nc)
plan = read(PACKET / 'plan.json'); item = plan['modules'][0]
check('scope_one_module_one_endpoint', plan['expected_module_count'] == len(plan['modules']) == plan['expected_endpoint_count'] == len(item['endpoints']) == 1)
check('only_required_five_project_imports', plan['accepted_project_modules'] == [
    'P196.Foundations.LychrelDigitSums', 'P196.Prefix10171.Branch1279.PhysicalTransport',
    'P196.Prefix10176.NineFourth', 'P196.Prefix10176.FurtherGrowthBound', 'P196.Prefix10176.FourthChain7114'])
check('exact_fifth_interface', item['module'] == 'P196.Prefix10176.FifthChain7114' and
      item['endpoints'] == ['P196.Prefix10176.FifthChain7114.physical_fifth_chain_correlations'] and
      item['direct_imports'] == ['P196.Prefix10176.FourthChain7114'])
check('old_dependency_proofs_zero', plan['original_dependency_proofs'] == 0 and "'old_dependency_compiles':0,'old_dependency_replays':0" in nc)
saved = read(Path('/tmp/r89-fourth-gate-review-inputs.json'))['small_inputs']
helper = saved['research/checkpoints/serotine69-twozero-20261224/lean_source.py']['content']
identity_raw = saved['research/checkpoints/serotine69-twozero-20261224/producing-checker-identity.json']['content']
check('original_helper_identity', sha(helper.encode()) == '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
check('original_checker_receipt_identity', sha(identity_raw.encode()) == '64b07629bb5a3150bf68b168ed707e1e684df2fb6a8e7816ad9113422982dc39')
rules = types.ModuleType('fifth_review_rules'); exec(compile(helper, '<pinned-original-helper>', 'exec'), rules.__dict__)
m = types.ModuleType('fifth_review_preflight'); m.__file__ = str(PACKET / 'preflight_inputs.py')
exec(compile(np, m.__file__, 'exec'), m.__dict__)
if plan['status'] == 'PENDING_FINAL_SOURCE_FREEZE':
    try: m.preflight(False)
    except AssertionError: check('pending_preflight_fails_before_intake', True)
    else: raise AssertionError('pending preflight did not reject')
    check('pending_source_pins_explicit', all(item[k][field] is None for k in ('source', 'audit') for field in ('bytes', 'sha256', 'git_blob')))
else:
    check('source_freeze_bound', plan['status'] == 'FROZEN_SOURCE_ONLY' and item == read(PACKET / 'source-freeze.json'))
intake = read(REPO / plan['dependency_intake']['path'])
nine = read(PACKET / 'ninefourth-intake.json'); further = read(PACKET / 'furthergrowth-intake.json'); fourth = read(PACKET / 'fourthchain-intake.json')
check('old_descriptors_byte_identical', all((PACKET / name).read_bytes() == (OLD / name).read_bytes() for name in ('ninefourth-intake.json', 'furthergrowth-intake.json')))
check('fourth_descriptor_bound', sha((PACKET / 'fourthchain-intake.json').read_bytes()) == plan['fourthchain_intake']['sha256'])
selected, archive, acceptance = m.load_accepted_fourthchain(fourth, rules, intake, json.loads(identity_raw), nine, further)
check('actual_original_fourth_loader_passed', len(selected) == 14, acceptance)
with zipfile.ZipFile('/tmp/r89-fourth-chain-original.zip') as original:
    check('fourteen_original_members_exact', all(original.read(name) == raw for (_, name), raw in selected.items()))
check('fourth_exact_object_pin', fourth['object_bytes'] == 1921912 and fourth['object_sha256'] == '22cf7a24187100786e5b7341170f34df24c01e087f8c462c81db055760b70b9e')
check('global_producer_context_two_four_four', acceptance['producer_module_count'] == 2 and acceptance['producer_endpoint_count'] == acceptance['producer_import_count'] == 4)
check('absent_trace_fields_honest', fourth['trace'] is None and fourth['accepted_key'] is None and "'object_sha256': fourth['object_sha256'], 'trace_path': None, 'trace_sha256': None" in np)
wanted = set()
def add(e):
    if e is not None: wanted.add((e['archive_id'], e['member']))
foundation, transport = intake['modules']
for old_item in (foundation, transport):
    for kind in ('source', 'object', 'trace'): add(old_item[kind])
add(foundation['acceptance']['receipt']); old_acceptance = transport['acceptance']
for kind in ('summary', 'audit_source', 'gate_plan', 'controller', 'original_runtime'): add(old_acceptance[kind])
for stage in old_acceptance['successful_stages']:
    add(stage['receipt'])
    for stream in stage['streams'].values(): add(stream)
check('foundation4_transport16', sum(k[0] == 'foundation_existing_tar' for k in wanted) == 4 and sum(k[0] == 'transport_portable' for k in wanted) == 16)
wanted |= {('ninefourth_accepted', name) for name in nine['members']}
wanted |= {('furthergrowth_accepted', name) for name in further['members']}
check('original48_plus_fourth14_equals62', len(wanted) == 48 and len(wanted | set(selected)) == 62)
source_path = REPO / item['source']['path']; audit_path = REPO / item['audit']['path']
observed = {kind: {'path': str(path.relative_to(REPO)), 'bytes': path.stat().st_size, 'sha256': sha(path.read_bytes())}
            for kind, path in (('source', source_path), ('audit', audit_path))}
source = m.validate_lean(rules, source_path, item['direct_imports']); audit = m.validate_lean(rules, audit_path, [item['module']])
check('observed_candidate_lexical_admission', True, observed)
names = item['endpoints']
check('exact_source_axiom_query', [item['module'] + '.' + n for n in re.findall(r'^[ \t]*#print axioms\s+(\S+)', source, re.M)] == names)
check('exact_audit_axiom_query', re.findall(r'^[ \t]*#print axioms\s+(\S+)', audit, re.M) == names)
application = r':=\s*(?:@\s*|by\s+exact\s+@?)(' + re.escape(item['module']) + r'\.[A-Za-z_][A-Za-z_0-9]*)\b'
check('one_exact_audit_application', re.findall(application, audit) == names)
headers = re.findall(r'^theorem\s+(\w+)\s+(.*?)\s*:= by', source, re.M | re.S)
examples = re.findall(r'^example\s+(.*?)\s*:= by', audit, re.M | re.S)
check('complete_expected_type_matches', len(headers) == len(examples) == 1 and [item['module'] + '.' + n for n, _ in headers] == names and
      [re.sub(r'\s+', ' ', h).strip() for _, h in headers] == [re.sub(r'\s+', ' ', h).strip() for h in examples])
if plan['status'] == 'FROZEN_SOURCE_ONLY':
    check('actual_frozen_bytes_match', all(observed[k]['bytes'] == item[k]['bytes'] and observed[k]['sha256'] == item[k]['sha256'] for k in ('source', 'audit')))
ow = (OLD / 'workflow.yml.txt').read_text(); nw = (PACKET / 'workflow.yml.txt').read_text()
check('same_cache_policy', section(ow, '      - name: Restore only', '      - name: Install the exact') == section(nw, '      - name: Restore only', '      - name: Install the exact'))
check('same_toolchain_setup', section(ow, '      - name: Install the exact', '      - name: Strict compile').replace('r89-fourth-chain-evidence', 'r89-fifth-chain-evidence') == section(nw, '      - name: Install the exact', '      - name: Strict compile'))
check('same_job_limits_and_collection', 'timeout-minutes: 15' in nw and 'cancel-in-progress: false' in nw and 'include-hidden-files: true' in nw and 'retention-days: 30' in nw and nw.count('if: always()') == 2)
check('inactive_workflow_template_only', not (REPO / '.github/workflows/research-r89-fifth-chain-strict.yml').exists())
check('only_fifth_new_source_folder', '/7114-fifth-chain/' in nw and '/7114-fourth-ancestry/' not in nw and '/7114-remaining-ancestry/' not in nw and '/new7114-fourth-chain/' not in nw)
report = {'status': 'INACTIVE_SCAFFOLD_AND_ORIGINAL_FOURTH_RECEIPT_PASS', 'source_plan_status': plan['status'],
    'checks_passed': len(checks), 'checks': checks, 'findings': [], 'native_invocations': 0,
    'full_preflight_executed': False, 'workflow_activated': False,
    'source_observation': observed, 'source_public_type': {item['module'] + '.' + n: h for n, h in headers},
    'files': {p.name: {'bytes': p.stat().st_size, 'sha256': sha(p.read_bytes())} for p in sorted(PACKET.iterdir())
              if p.is_file() and not p.name.endswith(('-review.json', '-review.md'))},
    'limits': ['Fifth not compiled in this review.', 'Old Foundation/Transport carriers absent locally; no full preflight claimed.',
               'Original source snapshots are observed without implying final author freeze when plan is pending.']}
(PACKET / 'scaffold-review.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'checks_passed': len(checks), 'source_plan_status': plan['status'], 'findings': [], 'native_invocations': 0}))
