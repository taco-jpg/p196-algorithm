"""Read-only authority joins for the exact 135-provider 89414 fixed pair.

No subprocess, compiler, replay, decoder, object write, or old controller import.
The caller/common authenticates current staged source/object files and binaries.
This helper authenticates copied original evidence and preserves its qualifications.
"""
import hashlib
import json
from pathlib import Path

_FIXED = json.loads(r'''{"source_plan":{"bytes":246329,"sha256":"2e0dfac9159a955f28e441cf337675c8e2ce466e65dbd7e4730c4fe236301993","git_blob":"ad69759831b2026dec3defd46e19caeaa7d2699d"},"edge_config":{"bytes":315074,"sha256":"10fa4b364c5cd205284374baddffd9c301c545c87a87fcd050739c3ece94a6b9","git_blob":"157313316c20c25c285e18f5822d164660fd470b"},"edge_manifest":{"bytes":68467,"sha256":"43ef0d3063df3b365cc498b6e50150f4b779dedffd3b10e052d515930abac8a8","git_blob":"fe9079f1cbcfd597f3a1a1b05de2a2697274331c"},"edge_outcome":{"bytes":9319,"sha256":"22ca3a7b660666ed5dab488f9eeb593af25439b82be99b857da7e79d4231e92b","git_blob":"f850545f36e53ec2e013ae64788bb036b286b836"},"edge_plan":{"bytes":188540,"sha256":"570e3a82f80d3aee86de33795f45bc39689f96c4cafa6c2d11525e4bc009ff07","git_blob":"6cefdba809de86ce1ad05280d1b212df07e62074"},"edge_original_plan":{"bytes":187919,"sha256":"37d379b07f934d805f012b6823b1a3d13e4fd967ab3ae4f6df039100b444b01d","git_blob":"553919bfb4938dc7aede341c9e761f5de374ae1c"},"base140":{"bytes":783286,"sha256":"8cef33c81609869ecbf92fc473fa16d711d74f2405850c6fcad1ec0156f890f7","git_blob":"fc84d0afd73ebcc4eeb968f53b0d395433916e0f"},"cp162_index":{"bytes":20131,"sha256":"7580e21e0a8deacfffb2e22a754116a67087a8cc96ff4e49cadc1c77766b2e82","git_blob":"fc15ba6fddd1f9128486e5299d3ee3a013d2773d"},"cp162_report":{"bytes":18595,"sha256":"38d16cb9e24c4192973a6933d887364bfd8a7c87ec9cd44ef767c0bd0fb3ee4c","git_blob":"33c827808648b88cccc9a41a7b3a2dbc1f537c22"},"cp162_publication":{"bytes":10324,"sha256":"12ff69a03dc4f81d03da4348a090f1b52b34469ecf547f1c3359c59d3b6659fd","git_blob":"c9e60662df49ec70766f1cf9ca3b0cfe8b199de5"},"tightening_outcome":{"bytes":9335,"sha256":"91d57a546fa8d8187a6cbd765d6e391de025a68eb19dc8f622861e090714954f","git_blob":"ed9a017869accbc6848803e651974571a6deaa87"},"gap_index":{"bytes":59482,"sha256":"01eed947dcdcadf2d18d8708f5e91e6f1260c4ba2c060e1b0fcbdde12212501c","git_blob":"11562d21859b9dd31cf7e30b515224b2b88325c9"}}''')
_EDGE = 'P196.Direct196Overflow.BSixNineEdgeReturn'
_CP = (
    'P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineBalances',
    'P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineObstruction',
)
_FOUR = ('strict-build', 'official-same-object-replay',
         'imported-axiom-audit', 'full-type-audit')
_THREE = ('strict-build', 'official-replay', 'imported-audit')
_RUNTIME = {
    'toolchain': 'leanprover/lean4:v4.19.0',
    'compiler_sha256': '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',
    'checker_sha256': '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9',
    'checker_commit': 'e11f65c651edd58d68ba260015d2bfde5102cd7f',
}
_LIMITS = {'seconds_per_action': 1200, 'address_space_bytes': 8589934592, 'threads': 1}
_AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']


def _normal(p):
    return {'bytes': p['bytes'], 'sha256': p['sha256'],
            'git_blob': p.get('git_blob', p.get('blob'))}


def _digest(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def verify_provider_authority(C, P, W, R, L, K, exact, need, sha, pin):
    """Validate original records only; current staged-object hashes stay in common."""
    W = Path(W)
    reads = {}
    completed = 0

    def check(value, message):
        nonlocal completed
        value = bool(value)
        need(value, 'provider authority: ' + message)
        if not value:
            raise AssertionError('provider authority: ' + message)
        completed += 1

    def local(relative):
        rel = Path(relative)
        check(not rel.is_absolute() and '..' not in rel.parts,
              'evidence path must be owned and relative: ' + str(relative))
        p = W / rel
        check(p.is_file() and not p.is_symlink(), 'missing regular evidence: ' + str(relative))
        for parent in p.parents:
            if parent == W:
                break
            check(not parent.is_symlink(), 'symlinked evidence parent: ' + str(relative))
        check(p.resolve().is_relative_to(W.resolve()), 'evidence escaped owned root')
        return p

    def raw(relative, expected=None):
        b = local(relative).read_bytes()
        if expected is not None:
            exact(b, expected)
            check(_digest(b) == _normal(expected), 'whole evidence identity: ' + str(relative))
        reads[str(relative)] = _digest(b)
        return b

    def js(relative, expected=None):
        return json.loads(raw(relative, expected))

    def same(a, b):
        return _normal(a) == _normal(b)

    def four(actions, label):
        check(len(actions) == 4 and tuple(x['name'] for x in actions) == _FOUR,
              label + ' exact original four action names')
        for x in actions:
            check(x['status'] == 'passed' and x['exit_code'] == 0
                  and x['wall_timeout'] is False, label + ' successful ' + x['name'])
            check(x['cpu_limit_seconds'] == 1200 and x['wall_limit_seconds'] == 1200
                  and x['address_space_limit_bytes'] == 8589934592
                  and x['LEAN_NUM_THREADS'] == '1', label + ' retained limits ' + x['name'])

    plan = js('input/source_packet/dependency_plan.json', _FIXED['source_plan'])
    check(P['providers'] == plan['providers'] and len(P['providers']) == 135,
          'literal complete 135 provider dictionary')
    check(plan['provider_count'] == 135 and plan['p196_graph_nodes'] == 137,
          'paired scope is 135 providers and 137 P196 nodes')
    check(P['runtime'] == C['runtime'] and all(C['runtime'][k] == v for k, v in _RUNTIME.items()),
          'current Lean4.19/compiler/checker identities')
    check(P['limits'] == C['limits'] == _LIMITS, 'current 1200s/8GiB/one-thread gates')
    check(P['allowed_axioms'] == C['allowed_axioms'] == _AXIOMS, 'current allowed axiom policy')
    check(set(C['retained_acceptances']) == {_EDGE}, 'only actual accepted Edge is added here')
    check(same(C['retained_acceptances'][_EDGE], _FIXED['edge_outcome']),
          'retained Edge outcome pointer')
    if 'relative_path' in C['retained_acceptances'][_EDGE]:
        check(C['retained_acceptances'][_EDGE]['relative_path']
              == 'input/accepted_edge/attempt01/outcome.json', 'retained Edge owned path')

    oldC = js('input/accepted_edge/config.json', _FIXED['edge_config'])
    oldM = js('input/accepted_edge/manifest.json', _FIXED['edge_manifest'])
    oldO = js('input/accepted_edge/attempt01/outcome.json', _FIXED['edge_outcome'])
    check(same(oldO['config'], _FIXED['edge_config'])
          and same(oldO['control_manifest'], _FIXED['edge_manifest']),
          'accepted outcome binds original config and manifest')
    check(oldC['module'] == oldO['module'] == _EDGE and oldC['provider_count'] == 132,
          'original Edge module and 132-provider context')
    check(oldC['toolchain'] == _RUNTIME['toolchain']
          and oldC['compiler']['sha256'] == _RUNTIME['compiler_sha256']
          and oldC['checker']['sha256'] == _RUNTIME['checker_sha256'],
          'original Edge compiler and checker')
    check(same(oldO['compiler'], oldC['compiler']) and same(oldO['checker'], oldC['checker']),
          'accepted Edge used those same exact executables')
    check({k: oldC[k] for k in _LIMITS} == _LIMITS
          and oldC['allowed_axioms'] == _AXIOMS, 'original Edge resource and axiom policy')

    old_files = {x['path']: x for x in oldM['files']}
    check(len(old_files) == len(oldM['files']), 'original frozen manifest paths distinct')
    old_root = str(Path(oldO['config']['path']).parent)
    check(old_root + '/config.json' in old_files
          and same(old_files[old_root + '/config.json'], _FIXED['edge_config']),
          'original config itself was frozen')
    copied = {}
    for name in ('dependency_plan.json', 'original_dependency_plan.json', 'base140.json',
                 'accepted_tightening_outcome.json', 'gap_acceptance_index.json',
                 'runtime_report.json', 'runtime_manifest.json'):
        origin = old_root + '/input/' + name
        check(origin in old_files, 'original manifest covers ' + name)
        copied[name] = js('input/accepted_edge_inputs/' + name, old_files[origin])
    oldP = copied['dependency_plan.json']
    base = copied['base140.json']
    originalP = copied['original_dependency_plan.json']
    for name, key in (('dependency_plan.json', 'edge_plan'),
                      ('original_dependency_plan.json', 'edge_original_plan'),
                      ('base140.json', 'base140'),
                      ('accepted_tightening_outcome.json', 'tightening_outcome'),
                      ('gap_acceptance_index.json', 'gap_index')):
        check(reads['input/accepted_edge_inputs/' + name] == _FIXED[key],
              'independent original input pin ' + name)
    check(same(oldC['source_plan'], _FIXED['edge_plan']), 'config selected original Edge plan')
    check(len(oldP['providers']) == oldP['provider_count'] == 132
          and originalP['providers'] == oldP['providers'],
          'original private-alias selection retained all 132 provider records')
    check(base['provider_count'] == len(base['providers']) == 140,
          'exact original140 authority inventory')
    check(base['runtime'] == _RUNTIME and base['limits'] == _LIMITS
          and base['allowed_axioms'] == _AXIOMS, 'original140 runtime and policy')
    for name in ('runtime_report', 'runtime_manifest'):
        check(same(C[name], oldC[name]), 'current original runtime evidence ' + name)
        check(reads['input/accepted_edge_inputs/' + name + '.json'] == _normal(oldC[name]),
              'copied original runtime evidence ' + name)

    check(isinstance(oldC['providers'], list)
          and len(oldC['providers']) == 132, 'original config provider list')
    configured = {x['module']: x for x in oldC['providers']}
    check(len(configured) == 132 and set(configured) == set(oldP['providers']),
          '132 distinct original configured suppliers')
    check(set(P['providers']) - set(oldP['providers']) == {_EDGE, *_CP},
          'exact Edge plus two CP162 additions')
    base_count = 0
    for name, original in oldP['providers'].items():
        check(P['providers'][name] == original, 'inherited original row ' + name)
        row = configured[name]
        check(row['original_provider'] == original and row['imports'] == original['imports'],
              'original config authority row ' + name)
        for kind in ('source', 'object'):
            check(same(row[kind], original[kind]), 'original staged ' + kind + ' ' + name)
        authority = original['authority']
        if authority.get('kind') == 'literal_base140':
            base_count += 1
            check(authority['key'] == name and same(authority['pin'], _FIXED['base140']),
                  'literal140 authority pointer ' + name)
            b = base['providers'][name]
            check(b['imports'] == original['imports']
                  and same(b['source'], original['source'])
                  and same(b['object'], original['object']), 'original140 exact tuple ' + name)
    check(base_count == 127, '127 literal140 records plus five scoped accepted additions')

    tightening = copied['accepted_tightening_outcome.json']
    tr = P['providers']['P196.Direct196Overflow.BSevenElevenTightening']
    check(tightening['module'] == tr['module']
          and tightening['status'] == 'SCOPED_RESEARCH_ACCEPTANCE',
          'original accepted Tightening status')
    check(same(tightening['source'], tr['source'])
          and same(tightening['object'], tr['object'])
          and same(tr['authority']['outcome'], _FIXED['tightening_outcome']),
          'original Tightening accepted tuple')
    four(tightening['actions'], 'original Tightening')
    gap = copied['gap_acceptance_index.json']
    gr = P['providers']['P196.Direct196Overflow.BFifteenTwelveThirdGap']
    matches = [x for x in gap['accepted'] if x['module'] == gr['module']]
    check(len(matches) == 1 and same(gr['authority']['index'], _FIXED['gap_index']),
          'one selected original Gap acceptance')
    accepted_gap = matches[0]
    check(same(accepted_gap['record']['source'], gr['source'])
          and same(accepted_gap['record']['object'], gr['object']),
          'original Gap source/object')
    four(accepted_gap['actions'], 'original Gap')
    check(gap['status'] == 'ACCEPTED_PREFIX_AND_ORIGINAL_FAILURE_PRESERVED'
          and gap['failed_proof_actions'] == 1
          and len(gap['failed']) == 1 and len(gap['uninvoked']) == 1,
          'original Gap batch failure and uninvoked remainder preserved')

    edge = P['providers'][_EDGE]
    check(edge['authority']['kind'] == 'actual_original_four_gate_acceptance'
          and edge['authority']['original_outcome'] == oldO
          and same(edge['authority']['outcome'], _FIXED['edge_outcome']),
          'whole actual Edge outcome is the selected supplier authority')
    check(oldO['status'] == 'SCOPED_RESEARCH_ACCEPTANCE' and oldO['all_actions'] == 4,
          'Edge actually completed all four gates')
    check(oldO['provider_count'] == 132 and oldO['full_theorem_assertions'] == 3
          and oldO['predicate_signatures'] == 3 and oldO['predicate_body_audits'] == 3
          and oldO['axiom_endpoint_count'] == 6, 'Edge original full3 plus3-predicate scope')
    check(oldO['accepted_dependency_compilation'] is False
          and oldO['accepted_dependency_replay'] is False
          and oldO['p196_status'] == 'UNDECIDED', 'Edge original scope qualifications')
    check(oldO['endpoints'] == oldC['endpoints'] and len(oldO['endpoints']) == 6
          and set(oldO['axioms']) == set(oldO['endpoints'])
          and all(set(xs) <= set(_AXIOMS) for xs in oldO['axioms'].values()),
          'Edge exact six endpoint axiom reports')
    for kind in ('source', 'audit'):
        check(same(oldO[kind], oldC[kind]) and same(oldO[kind], oldM[kind])
              and same(oldO[kind], edge[kind]), 'Edge original ' + kind + ' joins')
    check(same(oldO['object'], edge['object']), 'Edge exact accepted object')
    attempt = 'input/accepted_edge/attempt01/'
    raw(attempt + 'selected_source.lean', oldO['source'])
    raw(attempt + 'selected_audit.lean', oldO['audit'])
    four(oldO['actions'], 'original Edge')
    for action in oldO['actions']:
        name = action['name']
        record = js(attempt + name + '.json')
        check(record == action, 'literal original Edge action record ' + name)
        log = raw(attempt + name + '.log')
        check(hashlib.sha256(log).hexdigest() == action['log_sha256'],
              'original Edge action log ' + name)
        check(action['cpu_affinity'] == [7], 'original Edge CPU7 ownership ' + name)
        if name == 'official-same-object-replay':
            check(action['command'] == [oldO['checker']['path'], _EDGE],
                  'Edge same-object replay exact module and executable')
        else:
            check(action['command'][0] == oldO['compiler']['path']
                  and '-j1' in action['command']
                  and '-DwarningAsError=true' in action['command'],
                  'Edge strict compiler invocation ' + name)
    registry = js('input/accepted_edge/accepted.json')
    keys = ('source', 'audit', 'object', 'axioms', 'full_theorem_assertions',
            'predicate_signatures', 'predicate_body_audits', 'axiom_endpoint_count')
    check(registry == {_EDGE: {k: oldO[k] for k in keys}},
          'original accepted registry exactly reflects the actual Edge outcome')
    completion = js('input/accepted_edge/completion.json')
    check(completion['status'] == 'SCOPED_RESEARCH_ACCEPTANCE'
          and completion['targets'] == [_EDGE]
          and completion['full_theorem_assertions'] == 3
          and completion['predicate_signatures'] == 3
          and completion['predicate_body_audits'] == 3
          and completion['axiom_endpoints'] == 6
          and completion['successful_proof_actions'] == 4,
          'original Edge completion scope')
    check(same(completion['outcome'], _FIXED['edge_outcome'])
          and same(completion['accepted_registry'], reads['input/accepted_edge/accepted.json']),
          'completion pins original outcome and the copied registry bytes')
    check(completion['accepted_dependency_compilations'] == 0
          and completion['accepted_dependency_replays'] == 0
          and completion['p196_status'] == 'UNDECIDED',
          'completion does not enlarge mathematical acceptance')

    index = js('input/cp162/index.json', _FIXED['cp162_index'])
    restoration = js('input/cp162/restoration_report.json', _FIXED['cp162_report'])
    publication = js('input/cp162/publication_receipt.json', _FIXED['cp162_publication'])
    check(len(index['providers']) == 2 and {x['module'] for x in index['providers']} == set(_CP),
          'exact two CP162 providers')
    check(len(index['files']) == 13 and len({x['git_blob'] for x in index['files']}) == 13,
          '13 distinct original physical CP162 inputs')
    check(all(index[x] == 0 for x in ('accepted_provider_rebuilds',
                                     'accepted_provider_replays', 'native_actions')),
          'CP162 input cache performed no proof work')
    physical = {}
    for row in index['files']:
        check(row['path'] == 'blobs/' + row['git_blob'] + '.txt', 'literal CP162 carrier path')
        physical[row['git_blob']] = raw('input/cp162/' + row['path'], row)
    def cp_json(p):
        key = _normal(p)['git_blob']
        check(key in physical, 'copied CP162 JSON body ' + key)
        exact(physical[key], p)
        return json.loads(physical[key])
    check(restoration['status'] == 'RESTORED_EXACT_TWO_CP162_PROVIDERS'
          and restoration['provider_count'] == 2
          and restoration['verified_physical_inputs'] == 13
          and same(restoration['index'], _FIXED['cp162_index']),
          'actual completed CP162 restoration')
    check(all(restoration[x] == 0 for x in ('new_native_actions', 'new_compilations',
                                          'new_replays', 'new_admissions'))
          and restoration['historical_fourth_gate_imputed'] is False
          and restoration['canonical_adoption_imputed'] is False,
          'restoration preserves original gate qualifications')
    restored = {x['module']: x for x in restoration['records']}
    check(len(restored) == len(restoration['records']) == 2 and set(restored) == set(_CP),
          'restoration contains exactly the selected two pairs')
    published = {x['module']: x for x in publication['providers']}
    check(len(published) == publication['provider_count'] == 2 and set(published) == set(_CP),
          'existing publication identifies the same two pairs')

    for original in index['providers']:
        name = original['module']
        selected = P['providers'][name]
        check(selected == original, 'complete original CP162 selected record ' + name)
        authority = original['authority']
        check(authority['kind'] == 'original_three_gate_CP162_attempt011',
              'original CP162 authority kind ' + name)
        record = authority['original_record']
        binding = cp_json(authority['binding_report'])
        matches = [x for x in binding['rows'] if x['module'] == name]
        check(len(matches) == 1 and matches[0] == record, 'complete CP162 acceptance binding ' + name)
        native = cp_json(record['original_result'])
        check(native['status'] == 'PASSED' and native['target']['module'] == name
              and native['target']['imports'] == selected['imports'],
              'actual original CP162 target ' + name)
        check(same(native['target']['source'], selected['source'])
              and same(native['object'], selected['object'])
              and same(record['source'], selected['source'])
              and same(record['raw_olean_identity'], selected['object']),
              'original accepted CP162 source and raw object ' + name)
        check(native['stages'] == record['stages']
              and tuple(x['name'] for x in native['stages']) == _THREE,
              'exact three original CP162 stages ' + name)
        check(native['same_object_unchanged'] is True and native['input_files_unchanged'] is True
              and native['proof_invocations'] == 3 and native['provider_compilations'] == 0
              and native['provider_replays'] == 0, 'original CP162 no-provider-work scope ' + name)
        check(native['target']['endpoints'] == record['public_exports']
              and record['public_export_count'] == len(record['public_exports']),
              'original CP162 endpoint list ' + name)
        for action in native['stages']:
            check(action['status'] == 'passed' and action['exit_code'] == 0
                  and action['wall_timeout'] is False, 'original CP162 passed ' + action['name'])
            limits = action['limits']
            check(limits == {'address_space_bytes': 8589934592, 'cpu_seconds': 1200,
                             'wall_seconds': 1210, 'threads': 1},
                  'historical CP1621210s limits remain literal ' + action['name'])
            log_pin = action['log_pin']
            check(_normal(log_pin)['git_blob'] in physical, 'copied original CP162 action log')
            exact(physical[_normal(log_pin)['git_blob']], log_pin)
            check(_digest(physical[_normal(log_pin)['git_blob']]) == _normal(log_pin),
                  'whole original CP162 log identity')
        source = physical[_normal(selected['source'])['git_blob']]
        exact(source, selected['source'])
        check(same(original['exact_object_transport'], record['exact_object_transport']),
              'original physical carrier identity remains literal ' + name)
        check(_normal(original['exact_object_transport'])['git_blob'] in physical,
              'original physical carrier text is present without decoding')
        duplicate = cp_json(record['duplicate_execution_incident'])
        check(record['source_reruns'] == 1 and record['subsequent_duplicate_source_runs'] == 1
              and record['original_primary_acceptance_unchanged'] is True,
              'original and later duplicate runs both disclosed ' + name)
        check(same(binding['duplicate_correction']['incident'], record['duplicate_execution_incident'])
              and binding['duplicate_correction']['mathematical_credit'] == 0
              and duplicate['mathematical_novelty'] == 0
              and duplicate['primary_acceptance_authority_changed'] is False
              and duplicate['all_raw_objects_byte_identical_to_primary'] is True,
              'duplicate011 has zero new credit and unchanged primary objects')
        restored_row = restored[name]
        check(restored_row['imports'] == selected['imports']
              and restored_row['original_authority'] == authority,
              'restored CP162 original authority is literal ' + name)
        for kind in ('source', 'object'):
            check(same(restored_row[kind], selected[kind])
                  and same(published[name][kind], selected[kind]),
                  'restored/published exact CP162 ' + kind + ' ' + name)
        check(same(restored_row['original_result'], record['original_result'])
              and same(restored_row['exact_object_transport'], original['exact_object_transport']),
              'restoration joins original outcome and physical transport ' + name)
        check(restored_row['original_gate_count'] == published[name]['original_gate_count'] == 3
              and restored_row['new_math_credit'] == 0
              and restored_row['original_duplicate_incident_preserved'] is True,
              'restoration retained original three gates and duplicate disclosure')
        check(all(restored_row[x] == 0 for x in ('new_native_actions', 'new_compilations', 'new_replays'))
              and restored_row['historical_fourth_gate_imputed'] is False
              and restored_row['canonical_adoption_imputed'] is False
              and published[name]['historical_fourth_gate_imputed'] is False
              and published[name]['canonical_adoption_imputed'] is False,
              'CP162 restoration adds no proof or canonical authority')

    graph = dict(plan['providers'])
    graph.update(plan['targets'])
    order = plan['topological_order']
    positions = {m: i for i, m in enumerate(order)}
    check(len(positions) == len(order) == 137 and set(positions) == set(graph),
          'paired graph contains precisely135 suppliers and two targets')
    for name, row in graph.items():
        for dependency in row['imports']:
            if dependency.startswith('P196.'):
                check(dependency in positions and positions[dependency] < positions[name],
                      'original paired topological edge ' + dependency + ' -> ' + name)
            else:
                check(dependency in ('Lean', 'Std'), 'only original standard roots')
    check([x['module'] for x in C['targets']] == plan['native_order'],
          'current two target order matches the selected pair')
    check(not (set(plan['targets']) & set(P['providers'])),
          'new targets are not accepted provider records')

    return {
        'schema': 'p196.eight-nine-four-fourteen.provider-authority-result.v1',
        'status': 'EXACT_ORIGINAL_AUTHORITY_VERIFIED',
        'checks': completed,
        'provider_count': 135,
        'inherited132': 132,
        'literal_base140': 127,
        'inherited_scoped_additions': 5,
        'accepted_edge_four_gates': 1,
        'original_cp162_three_gate_pairs': 2,
        'copied_evidence_files': reads,
        'historical_fourth_gate_imputed': False,
        'canonical_adoption_imputed': False,
        'new_native_actions': 0,
        'provider_rebuilds': 0,
        'accepted_proof_replays': 0,
        'object_decodes_or_restorations': 0,
        'current_staged_source_object_and_binary_validation': 'CALLER_COMMON',
        'original_registry_action_json_custody':
            'Copied original bodies are read directly; records equal the pinned original outcome; '
            'completion pins copied registry bytes. No receipt body is synthesized.',
    }
