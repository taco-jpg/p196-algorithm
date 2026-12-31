#!/usr/bin/env python3
"""Read-only source/API and receipt-identity review. Does not run Lean/checker."""
from pathlib import Path
import hashlib, json, re

L = Path('/workspace/library-files')
B = L / 'p196-research-scratch-5c8c105226cc'
R = L / 'p196-root105-six-two-one-review-5c8c105226cc'
V1 = L / 'p196-root105-six-two-one-source-5c8c105226cc'
V2 = L / 'p196-root105-six-two-one-peer-repair-5c8c105226cc'
O = B / 'root95-three-four-nine-two-older-native-recovery-v1'
TARGET = 'P196.Direct196Overflow.BSixTwoOneObstruction'
NS = 'Direct196Overflow.BSixTwoOneObstruction'
NAMES = [
    'actual_one_ten_nine_fourth_le_ten',
    'actual_three_one_zero_fourth_le_two',
    'actual_six_two_one_impossible',
    'actual_twelve_four_three_impossible',
]
checks, input_pins, source_rows, contracts, retained = [], {}, [], {}, {}

def identity(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def record(path):
    p = Path(path)
    assert p.suffix != '.olean', 'Source review must not read object bytes'
    b = p.read_bytes()
    q = {'path': str(p), **identity(b)}
    input_pins[str(p)] = q
    return b, q

def same_identity(a, b):
    return all(a[k] == b[k] for k in ('bytes', 'sha256', 'git_blob'))

def need(label, condition, detail=None):
    checks.append({'id': label, 'passed': bool(condition), **({'detail': detail} if detail is not None else {})})
    if not condition:
        raise AssertionError(label)

def exact(path, expected, label):
    b, p = record(path)
    need(label, same_identity(p, expected))
    return b

def imports(s):
    return [m for line in re.findall(r'^\s*import\s+([^\n]+)', s, re.M)
            for m in line.split('--', 1)[0].split()]

def norm(s):
    return re.sub(r'\s+', '', s)

def declaration(s, name):
    mat = re.search(r'(?m)^(?:private )?(?:theorem|def) ' + re.escape(name) + r'\b', s)
    if not mat:
        raise AssertionError('missing declaration: ' + name)
    end = s.index(':=', mat.end())
    return s[mat.start():end]

def whole_decl(s, name):
    mat = re.search(r'(?m)^(?:private )?(?:theorem|def) ' + re.escape(name) + r'\b', s)
    if not mat:
        raise AssertionError('missing declaration: ' + name)
    nxt = re.search(r'(?m)^(?:private )?(?:theorem|def|namespace|end)\b|^#print\b|^/--', s[mat.end():])
    end = mat.end() + nxt.start() if nxt else len(s)
    return s[mat.start():end].rstrip() + '\n'

def main():
    original = record(V1 / 'BSixTwoOneObstruction.lean')[0].decode()
    selected = record(V2 / 'BSixTwoOneObstruction.lean')[0].decode()
    audit = record(V2 / 'BSixTwoOneObstruction.full4.audit.lean')[0].decode()
    repair = json.loads(record(V2 / 'repair.json')[0])
    old_plan = json.loads(record(V1 / 'dependency_plan.json')[0])
    plan = json.loads(record(V2 / 'dependency_plan.json')[0])
    findings = json.loads(record(R / 'initial_findings.json')[0])
    need('original_source_exact', identity(original.encode())['git_blob'] == 'f140decdd909c9b219bcf89e24ede6d084740207')
    need('selected_source_exact', identity(selected.encode())['git_blob'] == 'c3c669cf0e0784cdb4a8ef49f1d8a680bfd3658d')
    need('full4_audit_exact', identity(audit.encode())['git_blob'] == '5c31c07e1630108a2e4803d7d5d40156b11f2a0d')
    need('audit_literal_original', record(V1 / 'BSixTwoOneObstruction.full4.audit.lean')[0] == audit.encode())
    need('original_findings_retained', [x['id'] for x in findings['findings']] == ['API-1', 'DEF-2'])
    need('repair_two_edits', len(repair['exact_edits']) == 2)
    forward, inverse = original, selected
    for i, e in enumerate(repair['exact_edits']):
        need(f'edit_{i}_unique_original', original.count(e['before']) == 1)
        need(f'edit_{i}_unique_selected', selected.count(e['after']) == 1)
        forward = forward.replace(e['before'], e['after'])
        inverse = inverse.replace(e['after'], e['before'])
    need('whole_forward_inverse', forward == selected and inverse == original)
    need('delta_63_bytes', len(selected.encode()) - len(original.encode()) == 63)
    need('public_names_exact', re.findall(r'^theorem (\w+)', selected, re.M) == NAMES)
    need('no_public_definitions', not re.search(r'^def\s', selected, re.M))
    need('no_new_axiom_or_sorry', not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b', selected))
    need('required_options', all(x in selected for x in ['set_option autoImplicit false', 'set_option Elab.async false', 'set_option maxHeartbeats 1000000']))
    need('no_by_contra', 'by_contra' not in selected)
    examples = re.findall(r'(?ms)^example\s+(.*?)\s*:=\s*\n\s*(BSixTwoOneObstruction\.\w+[^\n]*)', audit)
    need('four_complete_examples', len(examples) == 4)
    public_types = []
    for name, (atype, call) in zip(NAMES, examples):
        header = declaration(selected, name)
        need(name + '_header_literal', header == declaration(original, name))
        typ = header.split(name, 1)[1].strip()
        need(name + '_full_audit_type', norm(typ) == norm(atype))
        need(name + '_audit_call', call.split()[0] == 'BSixTwoOneObstruction.' + name)
        public_types.append({'name': NS + '.' + name, 'complete_type': typ, 'audit_type': atype, 'audit_call': call})
    endpoints = [NS + '.' + n for n in NAMES]
    for label, body in [('source', selected), ('audit', audit)]:
        need(label + '_four_axiom_endpoints', re.findall(r'^#print axioms (\S+)', body, re.M) == endpoints)
    for name in NAMES[2:]:
        h = declaration(selected, name)
        need(name + '_no_width_or_fourth_guard', '(room' not in h and '3≤' not in h and '4≤' not in h and '5≤' not in h and '7≤' not in h)
    for name in NAMES[:2]:
        need(name + '_own_seven_guard', '(room : 7≤n)' in declaration(selected, name))
    need('direct_imports_literal', imports(selected) == ['Lean', 'P196.Direct196Overflow.BTenEighteenZeroNineReturn'] == imports(original))
    need('provider_rows_literal_repair', plan['providers'] == old_plan['providers'])
    need('graph_literal_repair', plan['graph'] == old_plan['graph'] and plan['topological_order'] == old_plan['topological_order'])
    need('repair_oldplan_pin', same_identity(record(V1 / 'dependency_plan.json')[1], plan['original_source_plan']))
    need('plan_four_types_no_definitions', (plan['target']['full_theorem_assertions'], plan['target']['definition_signatures'], plan['target']['definition_body_assertions']) == (4,0,0))
    need('plan_selected_source_audit', same_identity(plan['target']['source'], identity(selected.encode())) and same_identity(plan['target']['audit'], identity(audit.encode())))

    P = json.loads(record(O / 'input/providers.json')[0])
    C = json.loads(record(O / 'controls/config.json')[0])
    M = json.loads(record(O / 'controls/manifest.json')[0])
    inventory = json.loads(exact(plan['original_inventory']['path'], plan['original_inventory'], 'portable136_inventory_exact'))
    need('exact_124_provider_sets', len(plan['providers']) == len(P['providers']) == 124 and set(plan['providers']) == set(P['providers']))
    graph, full_sources = {}, {}
    whole_equal = 0
    for module, row in plan['providers'].items():
        need(module + '_literal136_row', row == inventory['providers'][module])
        data = exact(row['source']['path'], row['source'], module + '_source_bytes')
        full_sources[module] = data.decode()
        actual_imports = imports(data.decode())
        need(module + '_actual_imports', actual_imports == row['imports'])
        graph[module] = actual_imports
        old = P['providers'][module]
        need(module + '_accepted_source_object_import_join', same_identity(row['source'],old['source']) and same_identity(row['object'],old['object']) and row['imports'] == old['imports'])
        whole_equal += row == old
        source_rows.append({'module': module, 'source': row['source'], 'object_metadata_only': row['object'], 'imports': actual_imports,
                            'old_qualified_row_whole_equal': row == old})
    graph[TARGET] = imports(selected)
    need('complete_actual_graph_matches', graph == plan['graph'])
    seen = set()
    def visit(m):
        if m in seen: return
        need('closure_member_' + m, m in graph)
        seen.add(m)
        for n in graph[m]:
            if n.startswith('P196.'):
                visit(n)
            else:
                need('standard_root_' + m + '_' + n, n in ['Lean','Std'])
    visit(TARGET)
    need('minimal125_graph', len(seen) == 125 and seen == set(graph))
    order = plan['topological_order']; pos = {m:i for i,m in enumerate(order)}
    need('topological_node_set', len(order) == len(pos) == 125 and set(pos) == seen)
    for m, imps in graph.items():
        for n in imps:
            if n.startswith('P196.'): need('topological_edge_' + n + '_' + m, pos[n] < pos[m])
    need('external_roots_Lean_Std', sorted({n for v in graph.values() for n in v if not n.startswith('P196.')}) == ['Lean','Std'])
    need('whole_record_difference_qualified', whole_equal == 0)

    manifest_rows = {r['relative_path']:r for r in M['files']}
    for rel in ['controls/config.json', 'input/providers.json', 'controls/portable_authority.py', 'controls/baseline120_authority.py']:
        exact(O / rel, manifest_rows[rel], 'old_frozen_' + rel)
    need('old_historical_boundary', C['historical_boundaries'] == {'original84':84,'active_original84':84,'additional_historical':38,'inherited_scoped_native_providers':2,'original_historical_gate_count':3,'historical_wall_seconds':1210,'new_fourth_historical_gate_imputed':False,'canonical_adoption_imputed':False})
    need('old349_lost_original_qualification', C['portable_recovery_authority']['349_original_raw_records'] == 'LOST_NOT_RECONSTRUCTED' and C['portable_recovery_authority']['349_new_mathematical_credit'] == 0)
    for module, rr in C['retained_acceptances'].items():
        for f in rr['files']:
            exact(O/f['relative_path'], f, module + '_retained_' + Path(f['relative_path']).name)
        outcome = json.loads((O/rr['outcome']['relative_path']).read_text())
        registry = json.loads((O/rr['registry']['relative_path']).read_text())
        need(module + '_accepted_outcome', outcome['status'] == 'SCOPED_RESEARCH_ACCEPTANCE' and outcome['module'] == module)
        need(module + '_registry_singleton', set(registry) == {module})
        for k in ['source','audit','object']:
            expected = P['providers'][module][k] if k in P['providers'][module] else rr[k]
            need(module + '_accepted_' + k, same_identity(outcome[k],expected) and same_identity(registry[module][k], expected))
        names = ['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
        need(module + '_four_actual_actions', len(outcome['actions']) == 4 and [x['name'] for x in outcome['actions']] == names)
        for item, action in zip(rr['actions'], outcome['actions']):
            actual = json.loads((O/item['record']['relative_path']).read_text())
            need(module + '_' + actual['name'] + '_whole_action', actual == action)
            need(module + '_' + actual['name'] + '_passed', actual['status'] == 'passed' and actual['exit_code'] == 0 and actual['wall_timeout'] is False)
            need(module + '_' + actual['name'] + '_log', actual['log_sha256'] == item['log']['sha256'])
            need(module + '_' + actual['name'] + '_limits', actual['wall_limit_seconds'] == 1200 and actual['address_space_limit_bytes'] == 8589934592 and actual['LEAN_NUM_THREADS'] == '1')
        need(module + '_permitted_axioms', all(set(x) <= {'propext','Classical.choice','Quot.sound'} for x in outcome['axioms'].values()))
        retained[module] = {'qualification':rr['qualification'], 'outcome':rr['outcome'], 'registry':rr['registry'], 'files':rr['files'],
                            'own_four_actions_passed':True, 'earlier_original_completion_imputed':False}

    aliases = re.findall(r'macro "([^"]+)" : term =>\s*pure \(mkIdent \(mkPrivateNameCore\s*`([^\s]+)\s*`([^\s)]+)\)\)', selected)
    expected_aliases = {
        'oldGrowingBefore109':('P196.Direct196Overflow.BThreeFourNineReturn','Direct196Overflow.BThreeFourNineReturn.growing_before_one_ten_nine'),
        'oldGrowingEmission':('P196.Direct196Overflow.BTenEighteenZeroNineReturn','Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission'),
        'oldNgCell':('P196.Direct196Overflow.BTenEighteenZeroNineReturn','Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell'),
        'oldNgInverse':('P196.Direct196Overflow.BTenEighteenZeroNineReturn','Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse'),
        'oldOneOneZero':('P196.Direct196Overflow.BTenEighteenZeroNineReturn','Direct196Overflow.BTenEighteenZeroNineReturn.ng_one_one_zero'),
        'oldPrefixFour':('P196.Direct196Overflow.BTenEighteenZeroNineReturn','Direct196Overflow.BTenEighteenZeroNineReturn.prefix_three_four'),
        'oldRoomFive':('P196.Direct196Overflow.BTenEighteenZeroNineReturn','Direct196Overflow.BTenEighteenZeroNineReturn.actual_room_five_of_three'),
    }
    need('seven_official_aliases', {a:(m,n) for a,m,n in aliases} == expected_aliases)
    for alias, (module,name) in expected_aliases.items():
        local = name.rsplit('.',1)[1]
        need(alias + '_private_exact_owner', 'private theorem ' + local in full_sources[module])
        need(alias + '_namespace', 'namespace ' + name.rsplit('.',1)[0] in full_sources[module])
        contracts[alias] = {'owner':module,'private_constant':name,'source':plan['providers'][module]['source'],
                            'complete_declaration':whole_decl(full_sources[module],local)}
    public_contracts = [
        ('P196.Actual196FourteenSourceNineReturnSlice01','short_forward_nongrowing'),
        ('P196.Actual196FourteenSourceEighteenZeroReturnStructure','overflow_uncons'),
        ('P196.Actual196FourteenSourceEighteenZeroReturnStructure','actual_nongrowing_four_relation'),
        ('P196.Actual196FourteenSourceEighteenZeroReturnSourceForms','mode_twelve_four'),
        ('P196.Actual196BSecondNongrowingRootOneGrowingRestriction','growing_output_bounds'),
    ]
    for module,name in public_contracts:
        contracts[module+'.'+name] = {'owner':module,'source':plan['providers'][module]['source'],'complete_declaration':whole_decl(full_sources[module],name)}
    need('API1_original_supplier_bound', '(hv9 : v ≤ 9)' in contracts[public_contracts[0][0]+'.short_forward_nongrowing']['complete_declaration'])
    need('API1_selected_explicit_bridge', 'A [B] positive (by omega) dead q K ad' in selected)
    need('DEF2_selected_explicit_zero_normalization', 'reverse (by simpa only [SevenColumn.lowDigit,Nat.zero_add] using current)).2' in selected)
    need('low_second_private_only', len(re.findall(r'^private theorem ', selected, re.M)) == 1)
    private_name = L/'p196-root94-runtime-recovery-5c8c105226cc/official/lean-4.19.0-linux/src/lean/Lean/PrivateName.lean'
    official, official_pin = record(private_name)
    need('official_mkPrivateNameCore_definition', 'def mkPrivateNameCore (mainModule : Name) (n : Name) : Name :=\n  Name.mkNum (privateHeader ++ mainModule) 0 ++ n' in official.decode())
    (R/'supplier_contracts.json').write_text(json.dumps({'schema':'p196.621.read-only-exact-supplier-contracts.v1','contracts':contracts,'official_private_name':official_pin,'official_source':official.decode(),'new_mathematical_credit':0},ensure_ascii=False,indent=2)+'\n')
    (R/'public_types.json').write_text(json.dumps({'schema':'p196.621.full4-types.v1','selected_source':identity(selected.encode()),'audit':identity(audit.encode()),'full_theorem_assertions':4,'predicate_definitions':0,'types':public_types},ensure_ascii=False,indent=2)+'\n')
    return {'provider_count':124,'graph_nodes':125,'actual_P196_import_edges':sum(n.startswith('P196.') for imps in graph.values() for n in imps),
            'source_rows':source_rows,'graph':graph,'topological_order':order,'standard_runtime_roots':['Lean','Std'],
            'whole_old_row_equal_count':whole_equal,'exact_source_object_import_triple_count':124,
            'historical_boundaries':C['historical_boundaries'],'portable_recovery_authority':C['portable_recovery_authority'],
            'retained_accepted_donors':retained}

error, graph = None, None
try:
    graph = main()
except Exception as exc:
    error = type(exc).__name__ + ': ' + str(exc)
result = {'schema':'p196.621.independent-executed-source-graph-review.v1',
          'status':'PASS_SOURCE_REVIEW_CHECKS' if error is None else 'CHECKER_STOPPED',
          'passed':sum(x['passed'] for x in checks),'failed':sum(not x['passed'] for x in checks),
          'error':error,'checks':checks,'graph_review':graph,'inputs':list(input_pins.values()),
          'candidate_edits':0,'native_actions':0,'accepted_provider_replays':0,'object_bytes_read':0}
(R/'checks.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','passed','failed','error','native_actions','object_bytes_read']}))
if error is not None:
    raise SystemExit(1)
