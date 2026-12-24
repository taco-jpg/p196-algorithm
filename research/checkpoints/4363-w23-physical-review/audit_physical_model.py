"""Read-only W23 physical wiring audit; no encoder import or solver invocation."""
from pathlib import Path
import ast
import collections
import hashlib
import json

HERE = Path(__file__).resolve().parent
SOURCE = Path('/tmp/4363-t240-producer/research/checkpoints/4363-w20-t240')
ORIGINAL = Path('/workspace/scratch/4363bdac4ce9/orbit_t240_archive_audit_20261223/frozen_source/moving_scalar_seam.py')
FIXTURE = SOURCE / '../../../calculation/renewal_synthesis_20261221/resume_certificate/w20_scalar_fixture.json'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def main():
    names = ['cdcl_encoding.py', 'export-cdcl.js', 'cdcl-model.json',
             'paired-frontier.json', 'paired-domains.json', 'paired-search.js',
             'csp.js', 'row-support.js', 'encoding-controls.py', 'encoding-controls.json',
             'reused/pinned_bits.py', 'reused/compact_encoding.py', 'reused/finite_encoding.py']
    raw = {name: (SOURCE / name).read_bytes() for name in names}
    source_hash = sha(raw['cdcl_encoding.py'])
    assert source_hash == '7c44158a4f3a10f1102f7820fee5d142f0cbc380acb78f76efa231cc81132488'
    assert sha(raw['export-cdcl.js']) == '5c0d63315bc268cb55bf7e95a35248a0bc63348241384f87e6ff825a8361c088'
    assert sha(raw['cdcl-model.json']) == 'f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58'
    assert sha(raw['reused/pinned_bits.py']) == '906c25eace39f7d476c3ba1e2f8ec379ea09d1c96b15a5601b68bb1f4699a636'
    assert sha(raw['reused/compact_encoding.py']) == '76adf690f5dc64458b9c5f4e8bbab66213d7fc505df0c1e18e1246345f1c37c7'
    assert sha(raw['reused/finite_encoding.py']) == '3ea2a4d650d30743bbf8e14d24b003cd364f4f2d19baf869e712ff1fb55405b8'
    m = json.loads(raw['cdcl-model.json'])
    md = m['metadata']
    assert (md['width'], md['period'], md['frontier_nodes']) == (23, 240, 52425)
    assert (md['original_constraints'], md['total_constraints']) == (16800, 17040)
    assert sha(raw['paired-frontier.json']) == md['frontier_sha256']
    saved = json.loads(raw['paired-frontier.json'])
    assert m['dom'] == saved['rootDomains']
    assert len(m['dom']) == len(m['names']) == 28096
    assert len(m['X']) == 240
    assert len(set(m['names'])) == len(m['names'])
    ids = {name: i for i, name in enumerate(m['names'])}
    assert len(m['cons']) == 17040 and len(m['rels']) == 14
    assert len({r['name'] for r in m['rels']}) == 14
    assert len(m['blockers']) == 34  # Their semantics are owned by the other review.

    fixture_raw = FIXTURE.read_bytes()
    for file, key in [('csp.js', 'csp'), ('row-support.js', 'row'), ('paired-domains.json', 'table')]:
        assert git_blob(raw[file]) == md['pins'][key]
    assert git_blob(fixture_raw) == md['pins']['fixture'] == '08c39e2bc0f395a58018ff723c5a127df241d689'
    original_raw = ORIGINAL.read_bytes()
    assert sha(original_raw) == '6292207bb07eb45feba5ee0127d70ee41a1c6d3774a0922eff4a23e784eb625a'
    # Execute only the already published pure-arithmetic band helper. No module import,
    # Z3 builder, CSP propagation, solver, or formula exporter is executed.
    parsed = ast.parse(original_raw)
    functions = [n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name == 'band']
    assert len(functions) == 1
    ns = {}
    exec(compile(ast.Module(body=functions, type_ignores=[]), str(ORIGINAL), 'exec'), ns)
    fixture = json.loads(fixture_raw)
    left = ns['band'](10, fixture['left_rows'][0], [1, 0], 240)
    right = ns['band'](10, [8], [1, 0], 240)
    assert left['rows'][:8] == fixture['left_rows']
    assert [right['rows'][t][0] for t in range(6)] == [8, 16, 14, 10, 2, 4]

    role_counts = collections.Counter()
    for name, mask in zip(m['names'], m['dom']):
        assert isinstance(mask, int) and mask > 0
        role = name.split('_')[0]
        if role in ['x', 'u', 'v', 'c', 'h']:
            bound = 19 if role == 'x' else 10 if role in ['u', 'v'] else 2
            assert mask & ~((1 << bound) - 1) == 0, (name, mask)
            role_counts[role] += 1
        else:
            assert name.startswith('const')
            value = int(name[5:])
            assert 0 <= value <= 18 and mask == 1 << value
            role_counts['constant'] += 1
    assert dict(role_counts) == {'x': 5520, 'u': 5520, 'v': 5520, 'c': 5760, 'h': 5760, 'constant': 16}

    def at(role, t, i):
        return ids[f'{role}_{t}_{i}']

    def fixed(value):
        v = ids[f'const{value}']
        assert m['dom'][v] == 1 << value
        return v

    expected_norm = [[x, c, (x + c) % 10, (x + c) // 10] for x in range(19) for c in range(2)]
    expected_sum = [[a, b, a + b] for a in range(10) for b in range(10)]
    assert m['rels'][0] == {'name': 'norm', 'rows': expected_norm}
    assert m['rels'][1] == {'name': 'sum', 'rows': expected_sum}
    pair_codes = json.loads(raw['paired-domains.json'])
    assert len(pair_codes) == 12 and sum(map(len, pair_codes)) == 142
    for p, codes in enumerate(pair_codes):
        expected = [[code % 19, code // 19] for code in codes]
        assert m['rels'][p + 2] == {'name': f'w20_pair_{p}', 'rows': expected}

    seen_x = set()
    for t in range(240):
        expected_x = [at('x', t, i) for i in range(23)]
        assert m['X'][t] == expected_x
        assert not seen_x.intersection(expected_x)
        seen_x.update(expected_x)
    assert len(seen_x) == 5520

    checked = 0
    repeated_sum = []
    samples = []

    def expect(index, rid, vs, phase, label):
        nonlocal checked
        assert m['cons'][index] == [rid, vs, phase, label], (index, m['cons'][index], vs, label)
        if rid == 1 and len(set(vs)) < len(vs):
            repeated_sum.append(label)
        checked += 1

    q = 0
    for t in range(240):
        nt, a, g, cut = (t + 1) % 240, int(t % 4 == 0), 1 - t % 2, q % 20
        c0, h0 = left['low'][t][cut], left['high'][t][cut]
        c1, h1 = right['low'][t][0], right['high'][t][0]
        for role, i, value in [('c', 0, c0), ('h', 0, h0), ('c', 23, c1), ('h', 23, h1)]:
            assert m['dom'][at(role, t, i)] == 1 << value, (role, t, i, value)
        for i in range(23):
            j = 70 * t + 3 * i
            expect(j, 0, [at('x', t, i), at('c', t, i), at('u', t, i), at('c', t, i + 1)], t, f'low_{t}_{i}')
            expect(j + 1, 0, [at('x', t, i), at('h', t, i + 1), at('v', t, i), at('h', t, i)], t, f'high_{t}_{i}')
            if g:
                partner = at('v', t, i - 1) if i else fixed(left['dh'][t][(cut - 1) % 20])
            else:
                partner = at('v', t, i)
            target = at('x', nt, i - a) if i >= a else fixed(left['rows'][nt][(cut + i) % 20])
            expect(j + 2, 1, [at('u', t, i), partner, target], t, f'sum_{t}_{i}')
        partner = at('v', t, 22) if g else fixed(right['dh'][t][0])
        target = at('x', nt, 22) if a else fixed(right['rows'][nt][0])
        expect(70 * t + 69, 1, [fixed(right['dl'][t][0]), partner, target], t, f'right_{t}')
        expect(16800 + t, 2 + t % 12, [at('x', t, 20), at('x', t, 21)], t, f'verified_pair_{t}')
        if t in [0, 1, 2, 3, 239]:
            samples.append({'phase': t, 'next': nt, 'moving': a, 'clock': g, 'cut': cut,
                            'left_low': c0, 'left_high': h0, 'scalar_low': c1, 'scalar_high': h1,
                            'scalar': right['rows'][t][0], 'scalar_digit': right['dl'][t][0],
                            'right_constraint': m['cons'][70 * t + 69]})
        q += a
    assert checked == 17040 and q == 60
    assert [label for label in repeated_sum if label.startswith('right_')] == [f'right_{t}' for t in range(1, 240, 2)]
    assert [label for label in repeated_sum if label.startswith('sum_')] == [f'sum_{t}_0' for t in [4, 28, 84, 108, 164, 188]]
    closure_targets = [m['cons'][239 * 70 + 3 * i + 2][1][2] for i in range(23)]
    assert closure_targets == m['X'][0]

    controls = json.loads(raw['encoding-controls.json'])
    assert controls['status'] == 'PASS' and controls['source_sha256'] == source_hash
    assert controls['p196_searches'] == 0
    assert controls['cases'] == controls['sat'] + controls['unsat']
    assert all((SOURCE / name).read_bytes() == data for name, data in raw.items())
    result = {
        'status': 'PASS_READ_ONLY_EXACT_ORIGINAL_PHYSICAL_WIRING',
        'source_pins': {name: sha(data) for name, data in raw.items()},
        'original_builder_sha256': sha(original_raw), 'fixture_sha256': sha(fixture_raw),
        'original_constraints_checked': 16800, 'paired_constraints_checked': 240,
        'independent_phase_rows': 240, 'original_semantic_ids': len(m['dom']),
        'role_counts': dict(role_counts), 'actual_fixed_boundary_ports_checked': 960,
        'separate_scalar_terminal_guards_checked': 240,
        'actual_239_to_0_target_ids': closure_targets,
        'repeated_argument_physical_sums': len(repeated_sum),
        'repeated_sum_kinds': {'same_two_inputs': 120, 'same_second_input_and_output': 6},
        'input_output_alias_labels': [label for label in repeated_sum if label.startswith('sum_')],
        'pair_coordinate_order': ['third_last', 'penultimate'],
        'pair_code': '19*penultimate+third_last',
        'period12_cap_equality_introduced': False,
        'representative_phase_cases': samples,
        'owner_truth_table_controls_reviewed': {'cases': controls['cases'], 'sat': controls['sat'], 'unsat': controls['unsat']},
        'own_solver_invocations': 0, 'own_encoder_instantiations': 0,
        'propagation_runs': 0, 'new_branch_decisions': 0, 'production_modifications': 0,
        'frontier_review': 'Delegated to route_audit; only original model/rootDomains identity checked here',
        'verification_scope': 'Computational source/model audit, not a Lean theorem or P196 decision',
        'audit_repair': 'Initial audit expected only120 odd terminal aliases. Literal model inspection also found six genuine moving-border input/output aliases; the audit count was corrected to126. No producer defect or edit was involved.',
        'script_sha256': sha(Path(__file__).read_bytes()),
    }
    (HERE / 'PHYSICAL_MODEL_REVIEW.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: result[k] for k in ['status', 'original_constraints_checked', 'paired_constraints_checked',
          'actual_fixed_boundary_ports_checked', 'repeated_argument_physical_sums', 'script_sha256']}))

if __name__ == '__main__':
    main()
