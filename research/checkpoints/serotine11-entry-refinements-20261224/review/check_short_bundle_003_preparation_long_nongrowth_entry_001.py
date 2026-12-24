"""Static and byte-identity review only; no subprocesses, imports of runners, or network."""
from pathlib import Path
import ast
import hashlib
import json
import re

R = Path(__file__).resolve().parent.parent
V = R / 'verification'
PINS = {
 'short-bundle-003-manifest.json': 'bd6c9d1b801aafe9a60ffce2f98d5a8100f0d276d37e9c4343d902ea23b530a0',
 'run_short_bundle_003.py': 'a34db5b816a2d2e38faa7bd247ba155fe1a5b9341916b2a77afba1da7abce464',
 'short-bundle-003-seal.json': 'fba423ae27fa63de86476f1716e509fcd2729ab2675790fcf95682eb510c0ad0',
 'short-bundle-003-imported-audit.lean.txt': 'e0d7b4e1e9e44e01fe5889c7e4a3fd3a997cbe3864397c8d627c288c8fb7a054',
 'short-bundle-003-handoff.json': 'bfbf5e8e4b7a860d960ee8c842ac87988b67bec8dc28a4671002f76986e882fe',
}
errors, checks, cache = [], 0, {}


def ck(ok, label):
    global checks
    checks += 1
    if not ok:
        errors.append(label)


def sha(p):
    p = Path(p)
    if p not in cache:
        h = hashlib.sha256()
        with p.open('rb') as f:
            for b in iter(lambda: f.read(1048576), b''):
                h.update(b)
        cache[p] = h.hexdigest()
    return cache[p]


def load(p):
    return json.loads(Path(p).read_text())


def imports(p):
    return [m for line in Path(p).read_text().splitlines() if line.startswith('import ')
        for m in line[7:].split('--', 1)[0].split()]


def ax(text):
    return {m.group(1): sorted(x.strip() for x in m.group(2).split(',') if x.strip())
        for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S)}


def lean_code(text):
    """Remove comments and strings for this source-only declaration/escape scan."""
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == '/-':
                depth += 1; i += 2
            elif pair == '-/':
                depth -= 1; i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif string:
            if text[i] == '\\':
                out.extend('  '); i += 2
            else:
                string = text[i] != '"'
                out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif pair == '/-':
            depth = 1; out.append(' '); i += 2
        elif pair == '--':
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
            out.append(' ')
        elif text[i] == '"':
            string = True; out.append(' '); i += 1
        else:
            out.append(text[i]); i += 1
    ck(depth == 0 and not string, 'Balanced source comments/strings')
    return ''.join(out)


for p, h in PINS.items():
    ck(sha(V / p) == h, 'Frozen pin ' + p)
new = load(V / 'short-bundle-003-manifest.json')
old_root = V / 'hosted002-run51654967675/artifact'
old = load(old_root / 'original/short-bundle-002-manifest.json.txt')
baseline = old_root / 'original/run_short_bundle_002.py'
ck(sha(baseline) == '8d87bd1a0b5b80c41729ba4a77de5ec5fc0b7490c707b4f814a71a14a3c328fc', 'Actually exercised controller baseline')
text = baseline.read_text()
ck(text.count('short-bundle-002') == 3, 'Three plan/seal/attempt labels')
text = text.replace('short-bundle-002', 'short-bundle-003')
replacements = [
 ("    'EntryFrontier', 'FourEntrySecond', 'FourEntryPrevious',\n    'IncomingFourSharpness', 'IncomingFourControlReachability']]", "    'FourEntryStrong', 'StrongEntryFrontier', 'IncomingFourPredecessorControl',\n    'Original1000Mod11Control', 'Original1000PredecessorControl']]"),
 ("len(plan['endpoint_inventory']) == 14", "len(plan['endpoint_inventory']) == 28"),
 ("len(plan['dependencies']) == 176", "len(plan['dependencies']) == 184")]
for source, replacement in replacements:
    ck(text.count(source) == 1, 'Unique authorized controller delta ' + source.splitlines()[0])
    text = text.replace(source, replacement)
controller = (V / 'run_short_bundle_003.py').read_text()
ck(text == controller, 'No other controller change')
ast.parse(controller)
seal, handoff = load(V / 'short-bundle-003-seal.json'), load(V / 'short-bundle-003-handoff.json')
for role, name in [('manifest', 'short-bundle-003-manifest.json'), ('runner', 'run_short_bundle_003.py'), ('audit', 'short-bundle-003-imported-audit.lean.txt')]:
    ck(seal[role + '_sha256'] == PINS[name], 'Seal ' + role)
ck(seal['targets'] == handoff['target_count'] == 5 and seal['endpoints'] == handoff['endpoint_count'] == 28 and seal['accepted_dependencies'] == handoff['accepted_dependency_count'] == 184, 'Sealed five/28/184 counts')
ck(seal['new_targets_accepted'] is False and seal['native_commands_run'] == handoff['native_commands_run'] == new['native_commands_run'] == [], 'Preparation does not claim execution')
for item in handoff['files']:
    ck(sha(item['local_path']) == item['sha256'] and Path(item['local_path']).stat().st_size == item['bytes'], 'Handoff file ' + item['checkpoint_relative_path'])
old_policy, new_policy = dict(old['policy']), dict(new['policy'])
ck(old_policy.pop('excluded_targets') == ['IncomingFourFamily', 'IncomingFourPredecessorControl', 'FourEntryStrong'], 'Old authorized scope exclusions')
ck(new_policy.pop('excluded_targets') == ['IncomingFourFamily'] and old_policy == new_policy, 'No verification/resource policy weakening')
for field in ['standard_imports', 'toolchain', 'toolchain_version', 'native_environment', 'project_namespaces', 'unbound_imports_permitted']:
    ck(old[field] == new[field], 'Unchanged runtime/import policy ' + field)
od, nd, targets = ({x['module']: x for x in q} for q in [old['dependencies'], new['dependencies'], new['targets']])
ck(len(nd) == 184 and set(od) <= set(nd) and all(od[m] == nd[m] for m in od), 'All176 prior dependency rows unchanged')
added = set(nd) - set(od)
expected_added = {'P196.Direct196Nongrowth.' + x for x in ['EntryFrontier', 'FourEntrySecond', 'FourEntryPrevious', 'TripleProduct', 'TripleProductConstraints', 'TripleProductProfiles']} | {'P196.Actual196NongrowthAdjacency.Basic', 'P196.Actual196NongrowthAdjacency.Profiles'}
ck(added == expected_added, 'Exactly eight accepted additions')
old_preflight_path = old_root / 'preflight-complete.json'
old_preflight = load(old_preflight_path)
old_result = load(old_root / 'hosted-result.json')
ck(sha(old_preflight_path) == '5a0c55805be5470a42e741d7b35218a194a68307ee8f349bdb5866a3d337a923', 'Original successful002 preflight identity')
ck(old_preflight['status'] == 'ALL_PINNED_BYTES_MATERIALIZED_NO_NATIVE_EXECUTION_YET' and old_preflight['accepted_dependencies'] == 176, 'Original176 materialized before successful gate')
ck(sha(old_root / 'hosted-result.json') == 'eda3492890c90f1b81b371af82940765f6158d3f43a50b305bc22e8e65b9427a' and old_result['status'] == 'PASSED_FIVE_TARGETS_AND_EXACT_IMPORTED_AUDIT' and old_result['controller_exit_code'] == 0, 'Original002 successful native result retained')
missing_local_objects, physically_hashed_objects = [], []
for m, item in nd.items():
    for p, h in [('source_path', 'source_sha256'), ('object_path', 'object_sha256'), ('acceptance_record', 'acceptance_record_sha256')]:
        if p == 'object_path' and not Path(item[p]).is_file():
            ck(m in od and item == od[m], 'Absent cache has unchanged successful002 pin ' + m)
            missing_local_objects.append({'module': m, 'path': item[p], 'expected_sha256': item[h], 'expected_bytes': item['object_bytes'], 'basis': 'unchanged actual002 manifest and successful original preflight; no current physical byte check'})
            continue
        ck(sha(item[p]) == item[h], 'Dependency pin ' + m + ' ' + p)
    ck(Path(item['source_path']).stat().st_size == item['source_bytes'], 'Dependency source byte size ' + m)
    if Path(item['object_path']).is_file():
        ck(Path(item['object_path']).stat().st_size == item['object_bytes'], 'Dependency object byte size ' + m)
        physically_hashed_objects.append(m)
    ck(imports(item['source_path']) == item['imports'], 'Actual dependency imports ' + m)
    ck(item['object_relative_path'] == m.replace('.', '/') + '.olean', 'Dependency module destination ' + m)
ck(added <= set(physically_hashed_objects), 'All eight new accepted objects physically checked')
for item in new['toolchain'].values():
    ck(sha(item['path']) == item['sha256'], 'Runtime byte pin')
for item in new['standard_imports']:
    ck(sha(item['path']) == item['sha256'], 'Standard object pin ' + item['module'])
names, counts = [], []
for m, item in targets.items():
    p = Path(item['source_path'])
    ck(sha(p) == item['source_sha256'] == sha(Path(str(p) + '.txt')) and p.stat().st_size == item['source_bytes'], 'Exact Lean/snapshot source ' + m)
    ck(imports(p) == item['imports'], 'Target imports ' + m)
    public = re.findall(r'^theorem\s+(\w+)', p.read_text(), re.M)
    printed = re.findall(r'^#print axioms\s+(\w+)', p.read_text(), re.M)
    full = ['Direct196Nongrowth.' + m.split('.')[-1] + '.' + x for x in public]
    ck(public == printed and full == item['endpoints'], 'Every public theorem audited ' + m)
    ck(not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s', lean_code(p.read_text()), re.M), 'No prohibited proof escapes in code ' + m)
    ck(not (R / item['object_relative_path']).exists(), 'No unscheduled target object ' + m)
    names.extend(full);counts.append(len(full))
audit_text = Path(new['audit_source']['path']).read_text()
ck(counts == [2, 3, 8, 7, 8] and len(names) == len(set(names)) == 28 and names == new['endpoint_inventory'], 'Exact target/endpoint inventory')
ck(re.findall(r'^import (\S+)$', audit_text, re.M) == list(targets) and re.findall(r'^#print axioms (\S+)$', audit_text, re.M) == names, 'Exact imported audit specification')
known = set(nd) | set(targets) | {x['module'] for x in new['standard_imports']}
position = {m: i for i, m in enumerate(targets)}
for m, item in {**nd, **targets}.items():
    for dep in item['imports']:
        ck(dep in known, 'Closed import ' + m + ' -> ' + dep)
        if dep in targets:
            ck(m in targets and position[dep] < position[m], 'Earlier produced target import ' + m)
seen = set()
def walk(m):
    if m in seen or m not in nd and m not in targets:
        return
    seen.add(m)
    for dep in (nd[m] if m in nd else targets[m])['imports']:
        walk(dep)
for m in targets:
    walk(m)
ck(seen == set(nd) | set(targets), 'Exact transitive closure184 plus5')

actual_path = V / 'hosted002-run51654967675/accepted-cache-intake.json'
actual = load(actual_path)
ck(sha(actual_path) == 'b2f87e55aa8e0f42c6247a010436251fe6d50dfb33cdf600f1f9dbb265fb695e', 'Exact actual002 intake')
ck(actual['original_bundle_result_sha256'] == sha(old_root / 'attempt/bundle-result.json') and actual['original_hosted_result_sha256'] == sha(old_root / 'hosted-result.json'), 'Actual002 original-result binding')
for row in actual['modules']:
    if row['module'] not in added:
        continue
    item = nd[row['module']]
    ck(row['source_sha256'] == item['source_sha256'] == sha(old_root / row['source_archive_member']), 'Actual002 source ' + row['module'])
    ck(row['object_sha256'] == item['object_sha256'] == sha(old_root / row['object_archive_member']), 'Actual002 object ' + row['module'])
    for stage in row['stages'].values():
        ck(stage['exit_code'] == 0 and sha(stage['receipt']) == stage['receipt_sha256'] and sha(stage['log']) == stage['log_sha256'], 'Original actual002 gate ' + row['module'])
entry = nd['P196.Direct196Nongrowth.EntryFrontier']
ck(entry['source_sha256'] == '694f6f5b290ecf8ce69bc2e14895f0ee09c52c6e857306e667258732e40f75b2' and entry['object_sha256'] == '50ee060622700c88af4e537a3e0d30cf05fa7aa0d33b1fac18564e2a9a54591b', 'Strict B694f/50ee selected')
I = V / 'r1-product-intake-001'
resolved = load(I / 'resolved-five-pairs.json')
ck(sha(I / 'resolved-five-pairs.json') == '0ac9a040d601216360a240d230f2919fa09a157766e2cb32145793b8f2360dfc' and resolved['missing_direct_dependencies'] == [] and len(resolved['accepted_pairs']) == 5, 'Resolved five-pair closure')
ck(sha(I / resolved['historical_intake']) == resolved['historical_intake_sha256'] and resolved['historical_pending_status_superseded_without_rewriting'] is True, 'Original pending intake preserved')
for path, record in load(I / 'resolved-five-pairs-files.json').items():
    ck(sha(I / path) == record['sha256'] and (I / path).stat().st_size == record['bytes'], 'Original acceptance file ' + path)
r1, r17 = load(I / 'records/report.json'), load(I / 'records/r17/official-report.json')
replay, bindings = load(I / 'records/kernel-replay-ok.json'), load(I / 'records/artifact-bindings.json')
r10, profiles = load(I / 'records/r10/verification.json'), load(I / 'records/r10/profiles-verification.json')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for label, record in [('R1', r1), ('R17', r17)]:
    ck(record['status'] == 'passed' and record['errors'] == [] and record['phases']['build']['returncode'] == 0, 'Original report success ' + label)
    ck(record['phases']['kernel_replay']['errors'] == [] and record['phases']['kernel_replay']['incomplete_count'] == 0 and record['phases']['axioms']['errors'] == [], 'Original replay/audit completeness ' + label)
    ck(all(set(v) <= allowed for group in record['endpoint_audits'].values() for v in group['observed_axioms'].values()), 'Original permitted axioms ' + label)
ck(r1['source_commit'] == resolved['r1_source_commit'] == bindings['source_commit'] and r17['source_commit'] == resolved['r17_source_commit'], 'Original source commits')
ck(r1['phases']['kernel_replay']['requested_replay_count'] == 11 and r1['phases']['kernel_replay']['accepted_unchanged_count'] == 0, 'R1 fresh replay provenance')
pair_rows = []
for pair in resolved['accepted_pairs']:
    m = pair['module']; item = nd[m]
    ck(pair['original_report_acceptance'] is True and pair['status'] == 'EXACT_ORIGINAL_ACCEPTED_PAIR_REUSED', 'Resolved pair status ' + m)
    for field in ['source_sha256', 'object_sha256', 'trace_sha256', 'original_replay_key', 'imports']:
        ck(pair[field] == item[field], 'Resolved pair ' + m + ' ' + field)
    ck(sha(Path(item['source_path']).with_suffix('.trace')) == pair['trace_sha256'], 'Original trace ' + m)
    product = '.TripleProduct' in m
    original = r1 if product else r17
    ck(original['source_modules_sha256'][m] == pair['source_sha256'] and original['phases']['kernel_replay']['accepted_module_keys'][m] == pair['original_replay_key'], 'Original accepted source/key ' + m)
    if product:
        stem = m.replace('.', '/')
        ck(replay[m] == pair['original_replay_key'], 'Original fresh replay key ' + m)
        ck(bindings['files']['lean/' + stem + '.lean']['sha256'] == pair['source_sha256'] and bindings['files']['lean/.lake/build/lib/lean/' + stem + '.olean']['sha256'] == pair['object_sha256'], 'Original R1 artifact pair ' + m)
    else:
        fresh = r10['modules'][m.split('.')[-1]]
        ck(fresh['source_sha256'] == pair['source_sha256'] and fresh['object_sha256'] == pair['object_sha256'], 'Original R10 fresh pair ' + m)
    pair_rows.append({'module': m, 'source_sha256': pair['source_sha256'], 'object_sha256': pair['object_sha256'], 'original_replay_key': pair['original_replay_key'], 'original_report': 'records/report.json' if product else 'records/r17/official-report.json', 'fresh_original_scope': 'R1 fresh changed gate' if product else 'R10 original compile/replay/import-audit, retained unchanged in R17'})
basic = [x for x in r10['checks'] if x['module'] == 'Basic']
ck(len(basic) == 3 and all(x['exit_code'] == 0 and (I / 'records/r10' / x['log']).is_file() for x in basic), 'Basic original three gates')
ck({x['phase'] for x in basic} == {'compile', 'official_same_object_replay', 'imported_endpoint_audit'}, 'Basic gate types')
for name, values in ax((I / 'records/r10/basic-imported-audit.log').read_text()).items():
    ck(values == sorted(r10['observed_axioms'][name.split('.')[-1]]), 'Basic raw imported axioms ' + name)
pp = nd['P196.Actual196NongrowthAdjacency.Profiles']
ck(profiles['status'] == 'STRICT_REPLAY_IMPORTED_AUDIT_PASS' and len(profiles['records']) == 3, 'Profiles original three gates')
for x in profiles['records']:
    ck(x['returncode'] == 0 and x['source_sha256'] == pp['source_sha256'] and x['object_sha256'] == pp['object_sha256'] and (I / 'records/r10' / x['log']).is_file(), 'Profiles original same-object gate')
ck(ax((I / 'records/r10/profiles-imported-audit.log').read_text()) == {n: sorted(v) for n, v in profiles['axioms'].items()}, 'Profiles raw axiom audit')
bound = 'Direct196Nongrowth.TripleProductProfiles.actual196_four_nongrowth_second_small'
ck(bound in r1['endpoint_audits']['Direct196Nongrowth']['requested'] and set(r1['endpoint_audits']['Direct196Nongrowth']['observed_axioms'][bound]) <= allowed, 'Consumed second-bound endpoint accepted')
for path, expected in PINS.items():
    cache.pop(V / path, None)
    ck(sha(V / path) == expected, 'Final frozen identity ' + path)
print(json.dumps({
 'status': 'PASS_HOSTED_PREPARATION_REVIEW_WITH_ABSENT_LOCAL_CACHE' if not errors else 'STATIC_REVIEW_FAILED',
 'checks': checks, 'errors': errors, 'pins': PINS,
 'retained_prior_dependencies': len(od), 'accepted_dependency_count': len(nd),
 'added_dependency_modules': sorted(added), 'r1_resolved_pairs': pair_rows,
 'target_endpoint_counts': counts, 'endpoint_inventory': names,
 'missing_local_object_count': len(missing_local_objects), 'missing_local_objects': missing_local_objects,
 'physically_hashed_object_count': len(physically_hashed_objects), 'physically_hashed_objects': physically_hashed_objects,
 'local_native_gate_authorized': False,
 'hosted_requirement': 'All 184 exact dependency source/object/acceptance pins must be physically rehashed by the unchanged hosted preflight before any native stage.',
 'input_records': {str(p.relative_to(R)): sha(p) for p in [actual_path, I / 'resolved-five-pairs.json', I / 'resolved-five-pairs-files.json', I / 'records/report.json', I / 'records/r17/official-report.json', I / 'records/r10/verification.json', I / 'records/r10/profiles-verification.json']},
 'native_commands_run': [], 'network_requests_run': []
}, indent=2))
raise SystemExit(0 if not errors else 1)
