"""Static author validator. Reads text/JSON/AST only; no subject imports."""
from common import *

C = O / 'controls'
plan = load(C / 'target_plan.json')
core = load(C / 'core653.json')
closure = load(C / 'accepted319_closure.json')
catalog = load(C / 'provider_catalog.json')
spec = load(O / 'provider/copy636_spec.json')
secondary_spec = load(O / 'provider614/copy614_spec.json')
acc = load(O / 'provider/original636_acceptance.json')
original_plan = load(O / 'provider/original636_target_plan.json')
prior = load(O / 'provider/prior_selected317_pairs.json')
prior_spec = load(O / 'provider/prior_copy635_spec.json')
selected = load(O / 'provider/selected318_pairs.json')
retained = load(O / 'provider/retained_artifact_metadata.json')
authority = {r['module']: (i + 1, r) for i, r in enumerate(core['pairs'])}
ordered = load(Q / 'ordered_sources_reviewed.json')
scope = load(C / 'root_authority/ROOT_SCOPE.json')

def check_pin(path, expected, label):
    actual = pin(read(path))
    ck(label, all(actual[k] == expected[k] for k in ('bytes', 'sha256') if k in expected))
    if 'git_blob' in expected: ck(label + ' Git identity', actual['git_blob'] == expected['git_blob'])
    return actual

def functions(text):
    tree = ast.parse(text)
    return {n.name: ast.get_source_segment(text, n) for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}

def literals(text):
    out = {}
    for n in ast.parse(text).body:
        if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name):
            try: out[n.targets[0].id] = ast.literal_eval(n.value)
            except (ValueError, TypeError): pass
    return out

ck('fixed base653', scope['candidate_base'] == BASE and scope['candidate_base_tree'] == TREE)
ck('core653 literal identity', pin(read(C / 'core653.json'))['sha256'] == CORE_SHA and len(authority) == core['accepted_count'] == 653)
ck('accepted652 literal prefix', core['pairs'][:652] == load(B / 'controls/core652.json')['pairs'])
ck('original complete single acceptance', acc['previous_accepted_count'] == 652 and acc['accepted_count'] == 653 and acc['accepted_ordinals'] == [653] and acc['whole_batch_passed'] is True and acc['whole_batch_acceptance'] is True)
ck('original new tuple', acc['new_pairs'] == core['pairs'][652:] and acc['accepted_prefix_unchanged'] is True)
ck('complete success shape', acc['status'] == 'ACCEPTED_EXACT_ONE_ORIGINAL_COMPLETE_BATCH' and acc['failed_target'] is None and acc['unattempted_targets'] == [] and len(acc['successful_targets']) == 1)
ck('original run/head/attempt', (acc['run'], acc['job'], acc['attempt'], acc['original_candidate']) == (ORIGINAL_RUN, ORIGINAL_JOB, 1, ORIGINAL_HEAD))
ck('original exact artifact', retained == acc['original_artifact'] and retained['id'] == ARTIFACT_ID and retained['size_in_bytes'] == ARTIFACT_BYTES and retained['digest'] == 'sha256:' + ARTIFACT_SHA and retained['workflow_run']['head_sha'] == ORIGINAL_HEAD)
ck('original exact executed scope', original_plan == load(B / 'controls/target_plan.json') and len(original_plan['targets']) == 1 and original_plan['accepted_catalog_unchanged'] == 652 and len(original_plan['targets'][0]['expected_audits']) == 8)
ck('all prior317 literal metadata', prior == load(B / 'provider/selected317_pairs.json') and prior_spec == load(B / 'provider/copy635_spec.json'))
ck('historical runtime suffix', spec['auxiliary_runtime_archive']['archive_suffix'] == RUNTIME_SUFFIX and original_plan['paths']['provider_work_children']['original635'] == 'p196_native636_original635_copy317')
ck('original staged work root', original_plan['paths']['new_target_work_child'] + '/lean' == MAIN_ROOT)
ck('current source bank cardinality', len(plan['targets']) == 40 and len(list((C / 'source').glob('*.lean'))) == 40)
ck('fixed40 exact full order', [t['module'] for t in plan['targets']] == [t['module'] for t in ordered])
ck('counts413/242/735074', sum(t['theorem_body_count'] for t in plan['targets']) == 413 and sum(len(t['expected_audits']) for t in plan['targets']) == 242 and sum(t['source_bytes'] for t in plan['targets']) == 735074)
prior_targets, all_targets, accepted_reachable = set(), {t['module'] for t in plan['targets']}, set()
def visit_accepted(m):
    if not m.startswith('P196.') or m in accepted_reachable: return
    ck('current accepted dependency exists ' + m, m in authority)
    accepted_reachable.add(m)
    for dep in authority[m][1]['imports']: visit_accepted(dep)
for target, peer_row in zip(plan['targets'], ordered):
    m = target['module']
    raw = read(C / target['source_file'])
    text = raw.decode()
    ck('new target never accepted ' + m, m not in authority and m not in prior_targets)
    ck('source current exact ' + m, pin(raw) == peer_row['source'] and pin(raw)['sha256'] == target['source_sha256'])
    imports = re.findall(r'^import[ \t]+([A-Za-z_][A-Za-z_0-9.\']*)[ \t]*$', text, re.M)
    audits = re.findall(r'^#print axioms[ \t]+([A-Za-z_][A-Za-z_0-9.\']*)[ \t]*$', text, re.M)
    ck('source import/audit exact ' + m, imports == peer_row['imports'] == target['direct_imports'] and audits == target['expected_audits'])
    ck('source options unchanged ' + m, all(x in text for x in ['set_option autoImplicit false', 'set_option Elab.async false', 'set_option maxRecDepth 10000', 'set_option maxHeartbeats 4000000']))
    review = target['source_review']
    check_pin(C / review['path'], peer_row['peer_report'], 'complete full source peer ' + m)
    for dep in imports:
        if not dep.startswith('P196.'): continue
        if dep in all_targets: ck('prior same-run dependency ' + m + ':' + dep, dep in prior_targets)
        else: visit_accepted(dep)
    prior_targets.add(m)
derived = [dict(ordinal=i + 1, **r) for i, r in enumerate(core['pairs']) if r['module'] in accepted_reachable]
ck('exact current319 transitive closure', closure['pairs'] == derived == load(Q / 'accepted653_closure_reviewed.json') and len(derived) == 319)
ck('accepted653 and614 input only', {614, 653} <= {r['ordinal'] for r in derived} and core['pairs'][613]['module'] not in all_targets and core['pairs'][652]['module'] not in all_targets)
ck('all40 reachable from final whole-ten endpoint', plan['targets'][-1]['module'].endswith('SevenEightElevenOneTenExclusion'))
reachable_targets = set()
bytarget = {r['module']: r for r in plan['targets']}
def visit_target(m):
    if m not in bytarget or m in reachable_targets: return
    reachable_targets.add(m)
    for dep in bytarget[m]['direct_imports']: visit_target(dep)
visit_target(plan['targets'][-1]['module'])
ck('no unused added target', reachable_targets == all_targets)
ck('Window and newer t16 outside source set', all(not m.endswith(('TenTenLeading', 'TenTenWindow', 'SixteenPhaseFortyFour')) for m in all_targets))
priorby = {r['module']: r for r in prior}
orig = acc['successful_targets'][0]
groups = {}
selected_modules = set()
for row in selected:
    m, ordinal = row['module'], row['ordinal']
    ck('provider current authority ' + m, authority[m][0] == ordinal and all(row[k] == authority[m][1][k] for k in ('module', 'imports', 'source_sha256', 'object_sha256')))
    ck('provider no duplicated module ' + m, m not in selected_modules)
    selected_modules.add(m)
    new = ordinal == 653
    ck('provider new/old provenance ' + m, row['provenance'] == ('ORIGINAL636_ACCEPTED_COMPLETE_TARGET' if new else 'ORIGINAL636_SELECTED317_INPUT'))
    groups[row['provenance']] = groups.get(row['provenance'], 0) + 1
    if new:
        ck('new653 exact original result ' + m, orig['module'] == m and orig['position'] == 1 and orig['source_sha256'] == row['source_sha256'] and orig['object_sha256'] == row['object_sha256'] and orig['original_builder_result']['passed'] is True)
        cmd = orig['original_builder_result']['steps'][0]['command']
        ck('new653 original source/object paths', cmd[-3] == '-o' and cmd[-1] == row['source']['original_absolute_path'] and cmd[-2] == row['object']['original_absolute_path'] == orig['object_path'])
    else:
        ck('prior317 tuple literal ' + m, all(row[k] == priorby[m][k] for k in ('ordinal', 'module', 'imports', 'source_sha256', 'object_sha256')))
    for kind, ext in [('source', '.lean'), ('object', '.olean')]:
        item = row[kind]
        size = (original_plan['targets'][0]['source_bytes'] if kind == 'source' else orig['object_bytes']) if new else priorby[m][kind]['bytes']
        relative = m.replace('.', '/') + ext
        ck('exact selected byte ' + kind + ' ' + m, item['bytes'] == size and item['sha256'] == row[kind + '_sha256'] and 0 < size <= 67108864)
        ck('canonical selected suffix ' + kind + ' ' + m, item['relative'] == relative and item['archive_suffix'] == MAIN_ROOT + '/' + relative and item['original_absolute_path'] == '/home/runner/work/_temp/' + MAIN_ROOT + '/' + relative)
        ck('readonly unobserved archive ' + kind + ' ' + m, item['mode'] == '0444' and item['full_archive_member'] is None)
ck('exact318 selection', len(selected) == 318 and selected_modules == set(priorby) | {core['pairs'][652]['module']})
ck('groups317+1', groups == spec['selected_groups'] == {'ORIGINAL636_SELECTED317_INPUT': 317, 'ORIGINAL636_ACCEPTED_COMPLETE_TARGET': 1})
ck('318 byte total', sum(r[k]['bytes'] for r in selected for k in ('source', 'object')) == PAIR_BYTES == spec['selected_pair_bytes'])
ck('637 total body count', spec['selected_source_object_members'] == 636 and spec['opened_member_body_limit'] == 637 and spec['selected_total_bytes'] == TOTAL_BYTES)
ck('explicit enclosing/expanded bound', spec['artifact']['size_in_bytes'] == spec['guards']['max_archive_expanded_bytes'] == ARTIFACT_BYTES and spec['guards']['max_archive_members'] == 10000 and spec['guards']['max_accepted_source_or_object_member_bytes'] == 67108864)
ck('bounded transport minimum', spec['guards']['transport_disk_free_minimum_bytes'] == ARTIFACT_BYTES + TOTAL_BYTES + 67108864 == 1889511590)
ck('no guessed archive prefix/CRC', spec['member_identity']['full_zip_prefix_observed'] is False and spec['member_identity']['crc32_observed'] is False)
for relative, expected in spec['input_pins'].items(): check_pin(O / 'provider' / relative, expected, 'provider full input ' + relative)
check_pin(O / 'provider/selected318_pairs.json', spec['selected_manifest'], 'selected318 manifest')

for p in sorted((R / 'original614_one_pair_provider').rglob('*')):
    if p.is_file(): ck('literal614 packet ' + p.name, read(p) == read(O / 'provider614' / p.relative_to(R / 'original614_one_pair_provider')))
ck('614 frozen tuple current653', all(secondary_spec['pair'][k] == core['pairs'][613][k] for k in ('module', 'imports', 'source_sha256', 'object_sha256')))
ck('614 exact historical limits', secondary_spec['limits']['maximum_archive_members'] == 10000 and secondary_spec['limits']['maximum_archive_expanded_bytes'] == 2147483648 and secondary_spec['limits']['maximum_selected_member_bytes'] == 67108864)
ck('614 body count/bytes', secondary_spec['selected_pairs'] == 1 and secondary_spec['selected_members'] == 2 and secondary_spec['selected_total_bytes'] == 404337)
union = catalog['providers']['original636'] + catalog['providers']['original614']
ck('disjoint319 catalog', len({r['module'] for r in union}) == len(union) == catalog['union_pairs'] == catalog['selected_pairs'] == 319)
for row in union:
    ordinal, a = authority[row['module']]
    ck('catalog current exact tuple ' + row['module'], row['ordinal'] == ordinal and all(row[k] == a[k] for k in ('module', 'imports', 'source_sha256', 'object_sha256')))
ck('provider union exact closure', {r['module'] for r in union} == {r['module'] for r in closure['pairs']})
ck('638 proof bytes +runtime', sum(r[k]['bytes'] for r in union for k in ('source', 'object')) == UNION_BYTES and UNION_BYTES + RUNTIME_BYTES == 792467994)
ck('two fixed ordered providers', [p['id'] for p in plan['providers']] == ['original636', 'original614'])
for provider in plan['providers']:
    section = 'provider' if provider['id'] == 'original636' else 'provider614'
    ck('provider sibling ' + section, provider['packet_directory'] == (PP if section == 'provider' else AP))
    ck('provider script pin ' + section, pin(read(O / section / provider['script']))['sha256'] == provider['script_sha256'])
    raw = read(C / provider['input_manifest_file'])
    ck('provider input manifest pin ' + section, pin(raw)['sha256'] == provider['input_manifest_sha256'])
    manifest = json.loads(raw)
    for row in manifest['files']: check_pin(O / section / row['path'], row, 'provider manifest ' + section + '/' + row['path'])
    for rel in manifest['python_asts']:
        ast.parse(read(O / section / rel).decode())
        ck('provider AST only ' + section + '/' + rel, True)
    receipt = provider['receipt_expected']
    ck('provider success counts ' + section, receipt['copied_pairs'] == receipt['copied_source_files'] == receipt['copied_object_files'] == provider['pairs'] and receipt['download_attempts'] == 1 and receipt['new_acceptance_claim'] is False and receipt['ready_for_new_proof_gate'] is False)
main = plan['providers'][0]
other = plan['providers'][1]
ck('main receipt637 bodies', main['receipt_expected']['opened_archive_member_bodies'] == 637 and main['receipt_expected']['selected_pair_bytes'] == PAIR_BYTES and main['receipt_expected']['selected_bytes'] == TOTAL_BYTES)
ck('614 historical receipt shape', other['receipt_expected']['provider_authority_count'] == 648 and other['receipt_expected']['accepted_original_ordinal'] == 614 and other['receipt_expected']['opened_archive_member_bodies'] == 2 and other['receipt_expected']['selected_bytes'] == 404337 and 'runtime_archive' not in other)
ck('runtime onlyoriginal636', plan['runtime']['transport']['provider_id'] == 'original636' and plan['runtime']['transport']['kind'] == 'ORIGINAL636_PROVIDER_SAVED_RUNTIME_ZIP' and plan['runtime']['transport']['additional_downloads'] == 0)
ck('runtime transport immutable bytes', plan['runtime']['zip_bytes'] == RUNTIME_BYTES and main['runtime_archive']['bytes'] == RUNTIME_BYTES and main['runtime_archive']['sha256'] == old['runtime']['zip_sha256'] if (old := load(B / 'controls/target_plan.json')) else False)
ck('all native resource guards literal', plan['resources'] == old['resources'])
ck('builder/acceptance logic pinned', plan['acceptance'] == old['acceptance'] and plan['builder']['sha256'] == old['builder']['sha256'] and plan['builder']['invocation_count'] == 40)
for filename in ['trusted_build.py', 'install_runtime36.py', 'historical_inventory_downloader.py', 'action_pins.json']:
    ck('literal trusted tool ' + filename, read(C / filename) == read(B / 'controls' / filename))

harness = read(C / 'run_new_targets.py').decode()
provider_text = read(O / 'provider/copy_original636_selected318.py').decode()
runtime = read(C / 'restore_runtime36.py').decode()
preflight = read(C / 'validate_static.py').decode()
for name, text in [('harness', harness), ('provider', provider_text), ('runtime', runtime), ('preflight', preflight)]:
    ast.parse(text)
    ck('current full AST ' + name, True)
constants = literals(provider_text)
for key, expected in {'ARTIFACT_ID': ARTIFACT_ID, 'ARTIFACT_BYTES': ARTIFACT_BYTES, 'ARTIFACT_SHA': ARTIFACT_SHA,
    'CORE_SHA': CORE_SHA, 'SPEC_SHA': pin(read(O / 'provider/copy636_spec.json'))['sha256'],
    'PAIR_BYTES': PAIR_BYTES, 'MAX_TOTAL': TOTAL_BYTES, 'MAIN_ROOT': MAIN_ROOT, 'RUNTIME_SUFFIX': RUNTIME_SUFFIX, 'ORIGINAL_HEAD': ORIGINAL_HEAD}.items():
    ck('provider constant ' + key, constants[key] == expected)
for key, expected in {'PLAN_SHA': pin(read(C / 'target_plan.json'))['sha256'], 'CORE_SHA': CORE_SHA}.items():
    ck('harness constant ' + key, literals(harness)[key] == expected)
ck('runtime plan pin', literals(runtime)['PLAN_SHA'] == pin(read(C / 'target_plan.json'))['sha256'])
oldfunc = functions(read(B / 'controls/run_new_targets.py').decode())
newfunc = functions(harness)
for name in ['require', 'sha', 'canonical', 'read_json', 'write', 'copy_new', 'inspect_pairs', 'memory_available', 'tools_unchanged', 'original_receipt', 'verify_success', 'inspect_sources', 'inspect_completed']:
    ck('literal harness utility ' + name, oldfunc[name] == newfunc[name])
ck('one exact new614 consumer', set(newfunc) == set(oldfunc) | {'verify_original614'} and newfunc['verify_original614'] == read(O / 'preparation/additions/verify_original614.py.txt').decode().rstrip())
oldfunc = functions(read(B / 'provider/copy_original635_selected317.py').decode())
newfunc = functions(provider_text)
for name in ['require', 'sha', 'encoded', 'file_sha', 'canonical_local', 'member_name', 'read_pinned_json', 'safe_error']:
    ck('literal provider utility ' + name, oldfunc[name] == newfunc[name])
ck('selected body copier only cardinality change', oldfunc['copy_selected_member'].replace('<= 635', '<= 637') == newfunc['copy_selected_member'])
ck('one original download and no new mechanism', provider_text.count('module.download_artifact(') == 1 and provider_text.count('with zipfile.ZipFile(download) as archive:') == 1 and provider_text.count('with archive.open(info, "r") as source') == 1)
for text, label in [(harness, 'harness'), (runtime, 'runtime')]:
    ck(label + ' no network downloader invocation', '.download_artifact(' not in text and 'requests.' not in text and 'urlopen(' not in text)
for literal in ['len(actual_staged) == 638', '== 232051416', 'len(targets) == 40', '== 242', 'PASS_40_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING', 'all319_and40_sources_tools_and_verified_prefix_unchanged', 'all319_provider_pairs_runtime_zip_and_receipts_unchanged']:
    ck('harness exact scope literal ' + literal, literal in harness)
ck('exact secondary CLI and disjoint roots', '--copy614-work' in harness and '"original614": canonical(args.copy614_work)' in harness and 'for b in paths[i + 1:]:' in harness)
ck('full original projection retained', all(x in harness for x in ['"completed_targets": report["completed_targets"]', '"active_target": report.get("active_target")', '"original_result_sha256": sha(output)', 'active["original_builder_receipt"] = location', 'active["original_builder_result"] = original']))
delta = load(O / 'preparation/execution_delta.json')
for name, record in delta['records'].items():
    a = read(B / ('provider/copy_original635_selected317.py' if name == 'copy_original636_selected318.py' else 'controls/' + name)).decode()
    b = read(O / ('provider/' + name if name == 'copy_original636_selected318.py' else 'controls/' + name)).decode()
    ck('full delta baseline ' + name, pin(a.encode()) == record['baseline'])
    ck('full delta current ' + name, pin(b.encode()) == record['current'])
    f, v = a.splitlines(keepends=True), b.splitlines(keepends=True)
    for edit in reversed(record['changes']):
        f[edit['old_start']:edit['old_start'] + len(edit['before'].splitlines(keepends=True))] = edit['after'].splitlines(keepends=True)
        v[edit['new_start']:edit['new_start'] + len(edit['after'].splitlines(keepends=True))] = edit['before'].splitlines(keepends=True)
    ck('whole forward inverse ' + name, ''.join(f) == b and ''.join(v) == a)
ck('preflight only provider assertion', len(delta['records']['validate_static.py']['changes']) == 1)
for name in ['require', 'canonical', 'pinned', 'memory_state']:
    ck('preflight literal resource utility ' + name, functions(preflight)[name] == functions(read(B / 'controls/validate_static.py').decode())[name])

manifest = load(C / 'controls_manifest.json')
for row in manifest['files']: check_pin(C / row['path'], row, 'controls manifest ' + row['path'])
wf = read(C / 'workflow.template.yml.txt').decode()
ck('workflow manifest exact', '--manifest-sha ' + pin(read(C / 'controls_manifest.json'))['sha256'] in wf)
ck('workflow branch scope', wf.count(BRANCH) == 2 and "github.run_attempt == 1" in wf and 'cancel-in-progress: false' in wf)
ck('exact two exclusions everywhere', manifest['upload_only_exclusions'] == plan['upload_only_exclusions'] == scope['upload_only_exclusions'] == [line.strip()[len('!${{ runner.temp }}/'):] for line in wf.splitlines() if line.strip().startswith('!${{ runner.temp }}/')])
ck('only two enclosing exclusions', sum(line.strip().startswith('!') for line in wf.splitlines()) == 2 and 'rm ' not in wf and 'unlink' not in wf)
ck('all three sparse siblings', all('            ' + PREFIX + folder + '\n' in wf for folder in (CP, PP, AP)))
ck('all three input packets retained', all('            ${{ github.workspace }}/' + PREFIX + folder + '\n' in wf for folder in (CP, PP, AP)))
ck('all fresh output roots retained', all('            ${{ runner.temp }}/' + root + '\n' in wf for root in [plan['paths']['preflight_work_child'], *plan['paths']['provider_work_children'].values(), plan['paths']['runtime_work_child'], plan['paths']['new_target_work_child']]))
ck('always original retention', 'if: always()' in wf and 'compression-level: 0' in wf and 'include-hidden-files: true' in wf and 'retention-days: 90' in wf)
ck('only two provider token scopes', wf.count('P196_GITHUB_TOKEN: ${{ github.token }}') == 2)
inventory = load(C / 'inherited69_workflow_inventory.json')
publication = load(I / 'PUBLICATION_AUTHENTICATION.json')
ck('actual69 base inventory literal', inventory['files'] == publication['actual_workflow_inventory'] and len(inventory['files']) == inventory['workflow_count'] == 69 and inventory['base_commit'] == BASE)
ck('prospective70 only', inventory['candidate_workflows_after_one_new_workflow'] == 70 and inventory['existing_workflow_changes'] == 0)
for row in inventory['files']: ck('inherited workflow not new637 ' + row['path'], row['path'] != WORKFLOW)
ck('no executable GitHub workflow locally created', not (O / '.github').exists())
out = {'schema': 'p196-native637-author-static-validation/v1', 'status': 'PASS_STATIC_ONLY_NOT_A_NATIVE_RESULT',
    'base': BASE, 'accepted_count': 653, 'scope': {'targets': 40, 'bodies': 413, 'audits': 242, 'inputs': 319},
    'checks': checks, 'check_count': len(checks), 'all_pass': True,
    'executables': {name: pin(read(C / name)) for name in ['run_new_targets.py', 'restore_runtime36.py', 'validate_static.py', 'workflow.template.yml.txt']},
    'provider': pin(read(O / 'provider/copy_original636_selected318.py')),
    'execution': {'subject_import': 0, 'provider': 0, 'downloader': 0, 'archive': 0, 'runtime': 0,
        'compiler': 0, 'checker': 0, 'accepted_replay': 0, 'original_endpoint': 0, 'ref': 0}}
put('preparation/author_validation.json', out)
print(json.dumps({'status': out['status'], 'checks': len(checks), 'scope': out['scope'],
    'subject_execution': False}, indent=2))
