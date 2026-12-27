from common import *

candidate = load(I / 'execution_candidate_binding.json')
publication = load(I / 'PUBLICATION_AUTHENTICATION.json')
ck('actual executed636 identity', candidate['candidate'] == ORIGINAL_HEAD)
ck('actual current653 publication', publication['commit'] == BASE and publication['tree'] == TREE)
ck('actual 69 workflows', publication['inherited_actual_workflows'] == 69 and len(publication['actual_workflow_inventory']) == 69)
observed = candidate['full_file_readbacks']
snapshot = {}
for section, names in {
    'provider': ['copy_original635_selected317.py', 'copy635_spec.json', 'selected317_pairs.json'],
    'controls': ['run_new_targets.py', 'restore_runtime36.py', 'workflow.template.yml.txt',
        'target_plan.json', 'controls_manifest.json', 'provider_catalog.json',
        'accepted317_closure.json', 'source_selection.json', 'inherited68_workflow_inventory.json',
        'trusted_build.py', 'install_runtime36.py', 'validate_static.py', 'action_pins.json',
        'historical_inventory_downloader.py']
}.items():
    directory = {'provider': 'original635-selected317-byte-provider-20261223',
                 'controls': 'native636-five-exclusion-runtime-controls-20261223'}[section]
    for name in names:
        raw = read(B / section / name)
        expected = observed[PREFIX + directory + '/' + name]
        actual = pin(raw)
        ck('executed636 bytes ' + section + '/' + name,
           all(actual[k] == expected[k] for k in ('bytes', 'sha256', 'git_blob')))
        snapshot[section + '/' + name] = emit('preparation/baseline/' + section + '/' + name, raw)
cp(I / 'execution_candidate_binding.json', 'preparation/baseline/executed636_candidate_binding.json')
cp(I / 'PUBLICATION_AUTHENTICATION.json', 'preparation/actual653_publication_authentication.json')
core = load(I / 'core653.json')
acc = load(I / 'acceptance.json')
oldcore = load(B / 'controls/core652.json')
ck('current exact core653', pin(read(I / 'core653.json'))['sha256'] == CORE_SHA and len(core['pairs']) == core['accepted_count'] == 653)
ck('literal accepted652 prefix', core['pairs'][:652] == oldcore['pairs'])
ck('single original success', acc['accepted_ordinals'] == [653] and acc['whole_batch_passed'] is True and acc['whole_batch_acceptance'] is True and acc['new_pairs'] == core['pairs'][652:])
ordered = load(Q / 'ordered_sources_reviewed.json')
closure = load(Q / 'accepted653_closure_reviewed.json')
catalog = {row['module']: (i + 1, row) for i, row in enumerate(core['pairs'])}
targets = {row['module']: row for row in ordered}
seen, accepted = set(), set()
for row in ordered:
    m = row['module']
    ck('new target not accepted ' + m, m not in catalog and m not in seen)
    ck('target order ' + m, row['order'] == len(seen) + 1)
    for dep in row['imports']:
        ck('direct ordered dependency ' + m + ':' + dep, not dep.startswith('P196.') or dep in catalog or dep in seen)
    seen.add(m)
def visit(m):
    if not m.startswith('P196.') or m in accepted: return
    if m in targets:
        for d in targets[m]['imports']: visit(d)
        return
    ck('accepted dependency exists ' + m, m in catalog)
    accepted.add(m)
    for d in catalog[m][1]['imports']: visit(d)
for row in ordered:
    for dep in row['imports']: visit(dep)
derived = [dict(ordinal=i + 1, **row) for i, row in enumerate(core['pairs']) if row['module'] in accepted]
ck('exact reviewed319 closure', derived == closure and len(closure) == 319)
ck('fixed40/413/242', len(ordered) == 40 and sum(r['theorem_bodies'] for r in ordered) == 413 and sum(r['audits'] for r in ordered) == 242)
cp(Q / 'ordered_sources_reviewed.json', 'controls/adopted_plan/ordered_sources_reviewed.json')
cp(Q / 'accepted653_closure_reviewed.json', 'controls/adopted_plan/accepted653_closure_reviewed.json')
for name in ('authority653_supplement.json', 'adoption_supplement.json', 'review.json', 'LOCAL_BINDING.json'):
    cp(Q / name, 'controls/adopted_plan/' + name)
cp(Q / 'COMPLETE_PEER_MAP.json', 'preparation/adopted_peers/next40_cap_complete_map.json')
source_peers = {}
for folder in [P / 'adopted_peers', R / 'second8_eleven_one_ten_exclusion_tail_peer']:
    for f in folder.rglob('*.json'):
        if f.name in ('COMPLETE_PEER_MAP.json', 'COMPLETE_AUTHOR_MAP.json'): continue
        raw = read(f)
        source_peers.setdefault(pin(raw)['sha256'], (f, raw))
target_records = []
for row in ordered:
    name = row['module'].rsplit('.', 1)[1] + '.lean'
    raw = read(P / 'sources' / name)
    ck('source exact ' + name, pin(raw) == row['source'])
    text = raw.decode()
    imports = re.findall(r'^import[ \t]+([A-Za-z_][A-Za-z_0-9.\']*)[ \t]*$', text, re.M)
    audits = re.findall(r'^#print axioms[ \t]+([A-Za-z_][A-Za-z_0-9.\']*)[ \t]*$', text, re.M)
    ck('source imports/audits ' + name, imports == row['imports'] and len(audits) == row['audits'])
    ck('source native options ' + name, 'set_option autoImplicit false' in text and 'set_option maxRecDepth 10000' in text and 'set_option maxHeartbeats 4000000' in text)
    emit('controls/source/' + name, raw)
    peer = row['peer_report']
    ck('complete source peer retained ' + name, peer['sha256'] in source_peers)
    path, peer_raw = source_peers[peer['sha256']]
    ck('complete peer exact ' + name, pin(peer_raw) == peer)
    peer_path = 'adopted_peers/sources/' + peer['sha256'][:20] + '.json'
    emit('controls/' + peer_path, peer_raw)
    target_records.append({'module': row['module'], 'source_sha256': row['source']['sha256'],
        'source_git_blob': row['source']['git_blob'], 'source_bytes': row['source']['bytes'],
        'direct_imports': imports, 'expected_audits': audits,
        'theorem_body_count': row['theorem_bodies'], 'autoImplicit_false': True,
        'max_heartbeats': '4000000', 'source_file': 'source/' + name,
        'source_review': {'status': 'COMPLETE_INDEPENDENT_SOURCE_PEER_ADOPTED_NATIVE_PENDING',
            'path': peer_path, **peer, 'complete_report_retained': True,
            'adopted_via_current_plan_peer': 'adopted_plan/review.json',
            'native_acceptance': False}})
put('preparation/new_target_records.json', target_records)
prior = load(B / 'provider/selected317_pairs.json')
priorby = {r['module']: r for r in prior}
orig = acc['successful_targets'][0]
op = load(B / 'controls/target_plan.json')['targets'][0]
selected = []
for row in closure:
    if row['ordinal'] == 614: continue
    new = row['ordinal'] == 653
    ck('318 provenance available ' + row['module'], new or row['module'] in priorby)
    item = copy.deepcopy(priorby[row['module']]) if not new else copy.deepcopy(row)
    item['provenance'] = 'ORIGINAL636_ACCEPTED_COMPLETE_TARGET' if new else 'ORIGINAL636_SELECTED317_INPUT'
    item['original_location'] = MAIN_ROOT
    for kind, extension in [('source', '.lean'), ('object', '.olean')]:
        relative = row['module'].replace('.', '/') + extension
        size = (op['source_bytes'] if kind == 'source' else orig['object_bytes']) if new else priorby[row['module']][kind]['bytes']
        item[kind] = {'relative': relative, 'original_absolute_path': '/home/runner/work/_temp/' + MAIN_ROOT + '/' + relative,
            'archive_suffix': MAIN_ROOT + '/' + relative, 'full_archive_member': None,
            'bytes': size, 'sha256': row[kind + '_sha256'], 'mode': '0444'}
    ck('selected current tuple ' + row['module'], all(item[k] == row[k] for k in ('ordinal', 'module', 'imports', 'source_sha256', 'object_sha256')))
    selected.append(item)
ck('318 total proof bytes', len(selected) == 318 and sum(row[k]['bytes'] for row in selected for k in ('source', 'object')) == PAIR_BYTES)
put('provider/selected318_pairs.json', selected)
closure_obj = {'schema': 'p196-native637-accepted319-import-closure/v1', 'authority_count': 653,
    'authority_commit': BASE, 'target_modules': [r['module'] for r in ordered], 'pairs': closure,
    'pair_count': 319, 'accepted614_included': True, 'accepted653_known_object': True,
    'providers': {'original636': 318, 'original614': 1}, 'accepted_replay': False}
clpin = put('controls/accepted319_closure.json', closure_obj)
cp(O / 'controls/accepted319_closure.json', 'provider/root_authority/accepted319_closure.json')
for section in ['controls', 'provider']:
    cp(I / 'core653.json', section + '/core653.json')
copies = {
    'provider/original636_acceptance.json': I / 'acceptance.json',
    'provider/retained_artifact_metadata.json': I / 'retained_artifact_metadata.json',
    'provider/original636_target_plan.json': B / 'controls/target_plan.json',
    'provider/prior_selected317_pairs.json': B / 'provider/selected317_pairs.json',
    'provider/prior_copy635_spec.json': B / 'provider/copy635_spec.json',
    'provider/history/copy_original635_selected317.py': B / 'provider/copy_original635_selected317.py',
    'provider/evidence/original_candidate_binding.json': I / 'execution_candidate_binding.json',
    'provider/evidence/original_workflow.yml.txt': B / 'controls/workflow.template.yml.txt',
    'provider/evidence/original_run_new_targets.py.txt': B / 'controls/run_new_targets.py',
    'provider/evidence/original_restore_runtime36.py.txt': B / 'controls/restore_runtime36.py',
    'provider/historical_inventory_downloader.py': B / 'provider/historical_inventory_downloader.py',
    'controls/adopted_authority/current_native_acceptance.json': I / 'acceptance.json',
    'controls/adopted_authority/publication_authentication.json': I / 'PUBLICATION_AUTHENTICATION.json'
}
for dst, src in copies.items(): cp(src, dst)
put('controls/inherited69_workflow_inventory.json', {'schema': 'p196-native637-actual-base69-inventory/v1',
    'base_commit': BASE, 'tree': TREE, 'observed_via': 'Root full publication authentication',
    'workflow_count': 69, 'files': publication['actual_workflow_inventory'],
    'source_evidence': pin(read(I / 'PUBLICATION_AUTHENTICATION.json')),
    'candidate_workflows_after_one_new_workflow': 70, 'existing_workflow_changes': 0})
for name in ['trusted_build.py', 'install_runtime36.py', 'validate_static.py', 'action_pins.json', 'historical_inventory_downloader.py']:
    cp(B / 'controls' / name, 'controls/' + name)
for folder, label, expected in [
    (R / 'native636_cap_peer', 'native636_cap', '01a745a4bca3e663f9b92a765eee5abf630825014ccb9cb1adeab80e51da03db'),
    (R / 'original614_one_pair_provider_cap_peer', 'original614_cap505', '32c2c533b0da960a2da2172f1b7b2e915c66cce0ec268e7a7e48e9ec1f8341a2')]:
    ck('full completed peer ' + label, pin(read(folder / 'review.json'))['sha256'] == expected)
    for name in ['review.json', 'LOCAL_BINDING.json']:
        cp(folder / name, 'controls/adopted_peers/' + label + '_' + name)
        if label == 'native636_cap': cp(folder / name, 'provider/adopted_peers/' + label + '_' + name)
    cp(folder / 'COMPLETE_PEER_MAP.json', 'preparation/adopted_peers/' + label + '_complete_map.json')
for f in sorted((R / 'original614_one_pair_provider').rglob('*')):
    if f.is_file(): cp(f, 'provider614/' + f.relative_to(R / 'original614_one_pair_provider').as_posix())
scope = {'schema': 'p196-native637-root-authorized-scope-binding/v1', 'status': 'INACTIVE_STATIC_PREPARATION_ONLY',
    'authority_count': 653, 'candidate_base': BASE, 'candidate_base_tree': TREE,
    'target_count': 40, 'theorem_bodies': 413, 'audits': 242, 'source_bytes': sum(r['source']['bytes'] for r in ordered),
    'accepted_pairs': 319, 'provider_pairs': {'original636': 318, 'original614': 1},
    'selected_proof_bodies': 638, 'selected_proof_bytes': UNION_BYTES, 'selected_bodies': 639,
    'runtime_bytes': RUNTIME_BYTES, 'selected_total_bytes': UNION_BYTES + RUNTIME_BYTES,
    'closure': clpin, 'original636_artifact': {'id': ARTIFACT_ID, 'bytes': ARTIFACT_BYTES, 'sha256': ARTIFACT_SHA},
    'resources': load(B / 'controls/target_plan.json')['resources'], 'actual_inherited_workflows': 69,
    'branch': BRANCH, 'workflow': WORKFLOW, 'root_sole_activation_and_original_owner': True,
    'upload_only_exclusions': [
        'p196_native637_original636_copy318/P196_Original636_52043100876.zip',
        'p196_native637_original614_copy1/P196_Original614_51961823804.zip'],
    'upload_exclusion_authorization': 'Root explicitly confirmed these two exact new enclosing ZIP paths only. No deletion or copy/input-authentication change; every copied body, runtime, receipt, control and partial native evidence remains retained.',
    'original636_enclosing_expanded_limit': ARTIFACT_BYTES,
    'original614_provider_limits_unchanged': True,
    'outside_scope': ['Window diagnostic', 'new t9 sources', 'new t16 sources'],
    'publication_authentication': pin(read(I / 'PUBLICATION_AUTHENTICATION.json'))}
for section in ['controls', 'provider']: put(section + '/root_authority/ROOT_SCOPE.json', scope)
put('preparation/baseline_snapshot.json', {'schema': 'p196-native637-exact636-baseline/v1',
    'status': 'PASS', 'base653': BASE, 'tree': TREE, 'candidate': ORIGINAL_HEAD, 'files': snapshot,
    'checks': checks, 'subject_execution': False})
print(json.dumps({'checks': len(checks), 'scope': [40, 413, 242, 319], 'selected318_bytes': PAIR_BYTES,
    'source_bytes': scope['source_bytes'], 'base': BASE, 'subject_execution': False}, indent=2))
