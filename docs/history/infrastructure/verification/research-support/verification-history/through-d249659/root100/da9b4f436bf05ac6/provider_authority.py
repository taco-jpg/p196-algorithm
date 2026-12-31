"""Read-only authority joins for the exact 108-provider 2262 singleton.

No subprocess, compiler, replay, decoder, object write, or old controller import.
The caller/common authenticates current staged source/object files and binaries.
This helper authenticates copied original evidence and preserves its qualifications.
"""
import hashlib
import json
from pathlib import Path

_FIXED = json.loads(r'''{"base140":{"bytes":783286,"sha256":"8cef33c81609869ecbf92fc473fa16d711d74f2405850c6fcad1ec0156f890f7","git_blob":"fc84d0afd73ebcc4eeb968f53b0d395433916e0f"},"cp162_index":{"bytes":20131,"sha256":"7580e21e0a8deacfffb2e22a754116a67087a8cc96ff4e49cadc1c77766b2e82","git_blob":"fc15ba6fddd1f9128486e5299d3ee3a013d2773d"},"cp162_report":{"bytes":18595,"sha256":"38d16cb9e24c4192973a6933d887364bfd8a7c87ec9cd44ef767c0bd0fb3ee4c","git_blob":"33c827808648b88cccc9a41a7b3a2dbc1f537c22"},"cp162_publication":{"bytes":10324,"sha256":"12ff69a03dc4f81d03da4348a090f1b52b34469ecf547f1c3359c59d3b6659fd","git_blob":"c9e60662df49ec70766f1cf9ca3b0cfe8b199de5"},"source_plan":{"bytes":169448,"sha256":"05ba679fa39dec594fadf551362cfb0576d6c370a6d4701683612be2dc5bc6f5","git_blob":"24a133b9ed3262ebd37735dcb1257989b1db29f6"}}''')
_CP = (
    'P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineBalances',
    'P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineObstruction',
)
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

    plan = js('input/source_packet/dependency_plan.json', _FIXED['source_plan'])
    check(P['providers'] == plan['providers'] and len(P['providers']) == 108,
          'literal complete108 provider dictionary')
    check(plan['provider_count'] == 108 and plan['p196_node_count'] == 109
          and plan['selected108_provider_records_literal'] is True,
          'one new module with two endpoints and108 existing providers')
    check(P['runtime'] == C['runtime'] and all(C['runtime'][k] == v for k,v in _RUNTIME.items()),
          'same exact compiler/checker identities')
    check(P['limits'] == C['limits'] == _LIMITS, '1200s/8GiB/one-thread gates')
    check(P['allowed_axioms'] == C['allowed_axioms'] == _AXIOMS, 'same axiom policy')
    check(C['retained_acceptances'] == {}, 'no unrelated new scoped supplier added')
    base = js('input/authority/base140.json', _FIXED['base140'])
    check(base['provider_count'] == len(base['providers']) == 140, 'original exact140 authority')
    check(base['runtime'] == _RUNTIME and base['limits'] == _LIMITS
          and base['allowed_axioms'] == _AXIOMS, 'original140 runtime and qualifications')
    pair = js('input/source_packet/reference_89414_dependency_plan.json', plan['reference_pair_plan'])
    check(pair['provider_count'] == 135 and pair['p196_graph_nodes'] == 137,
          'original larger source-plan reference remains literal')
    check(set(P['providers']) <= set(pair['providers']), 'exact subset of original provider map')
    base_count = 0
    for name,row in P['providers'].items():
        check(row == pair['providers'][name], 'entire original provider row ' + name)
        if name in _CP:
            continue
        base_count += 1
        authority = row['authority']
        check(authority['kind'] == 'literal_base140' and authority['key'] == name
              and same(authority['pin'], _FIXED['base140']), 'original140 authority pointer ' + name)
        original = base['providers'][name]
        check(original['imports'] == row['imports'] and same(original['source'],row['source'])
              and same(original['object'],row['object']), 'entire original tuple ' + name)
    check(base_count == 106 and set(_CP) <= set(P['providers']), 'exact106 inherited plus2 CP162')
    for name in ('runtime_manifest','runtime_report'):
        raw('input/authority/' + name + '.json', C[name])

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
    target = plan['target']
    graph[target['module']] = target
    order = plan['full_graph_order']
    positions = {name:i for i,name in enumerate(order)}
    check(len(positions) == len(order) == 109 and set(positions) == set(graph),
          'one new module and precisely108 suppliers')
    check(P['topological_order'] == plan['topological_order']
          and order == plan['topological_order'] + [target['module']],
          'literal source-plan order')
    for name,row in graph.items():
        for dependency in row['imports']:
            if dependency.startswith('P196.'):
                check(dependency in positions and positions[dependency] < positions[name],
                      'topological edge ' + dependency + ' -> ' + name)
            else:
                check(dependency == 'Std', 'only the selected Std root')
    check([x['module'] for x in C['targets']] == [target['module']]
          and target['module'] not in P['providers'], 'fresh singleton order')
    return dict(schema='p196.two-two-six-two.provider-authority-result.v1',
                status='EXACT_ORIGINAL_AUTHORITY_VERIFIED',checks=completed,
                provider_count=108,literal_base140=106,original_cp162_three_gate_pairs=2,
                copied_evidence_files=reads,historical_fourth_gate_imputed=False,
                canonical_adoption_imputed=False,new_native_actions=0,provider_rebuilds=0,
                accepted_proof_replays=0,object_decodes_or_restorations=0,
                current_staged_source_object_and_binary_validation='CALLER_COMMON',
                inherited_authority='All106 tuples join the original140 records literally. CP162 full original records, three stages, raw logs, transport pins and duplicate011 qualification are retained without execution.')
