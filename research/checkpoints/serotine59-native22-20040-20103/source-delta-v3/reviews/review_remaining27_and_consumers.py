#!/usr/bin/env python3
"""Independent source review; no generator, compiler, checker, solver, or census."""
from pathlib import Path
import ast
import collections
import datetime
import hashlib
import json
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
MOD = 'P196.FoldedDFAMonitor.Native22Refutation'
NS = 'Agent104.DFASafety.Native22Refutation'
LOCAL_NS = NS + '.RupComposition'
PINS = {
    'sources/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20040_20103Remaining27.lean.txt': '0d0d3cb2b4481cdcaf23006698b4b3b39d3bea4a9e886a53c65d63221a6544a0',
    'drafts/SavedRup20040_20103OriginalBindingsRemaining27.lean.txt': 'abd8007c0580b4a768d9af0999f6f2ab96d113d8516149567a78214bc6e93873',
    'drafts/SavedRup20040_20103OriginalBlock64.lean.txt': 'a74c9551cf1c6fcfe45a9b2030a59f3ba5f35d39bcde4ce6150364fef4607cc9',
    'drafts/SavedRup20040_20103OriginalBindings37.lean.txt': '63c40d94a99e07c2130615b3ed7a21a3fe23d4cdbee38dfc88417d2c31488cc3',
    'data/remaining27_manifest.json': '4fae43b96e1cfe4b2516243f3504a574a7521fd8e7f01be64bd17c050b547a9c',
    'data/exact_saved_actions_20040_20103.json': '3ceb34d434bd123d8c960b04cfcf4135c7718106786a82908e27ffaf470ae8b2',
    'reviews/original_actions_review.json': 'e881c4c4718d671b4b4b39385c0fe9bd4276e7e928be48a11e3d20615efb017d',
}
EXPECTED_IDS = list(range(20053, 20063)) + list(range(20067, 20071)) + list(range(20073, 20080)) + list(range(20081, 20087))
EXPECTED_DONORS = [19963, 20024, 20031, 20035]


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def compact(text):
    return ' '.join(text.split())


class RenameParser:
    def __init__(self, text):
        self.tokens = re.findall(r'if|then|else|v|==|<|\d+|[()]', text)
        need(not re.sub(r'if|then|else|v|==|<|\d+|[()]|\s+', '', text), 'rename tokens')
        self.index = 0

    def take(self, expected=None):
        need(self.index < len(self.tokens), 'complete renaming expression')
        token = self.tokens[self.index]
        self.index += 1
        need(expected is None or token == expected, 'renaming token: ' + str(expected))
        return token

    def expr(self):
        token = self.take()
        if token == '(':
            result = self.expr()
            self.take(')')
            return result
        if token.isdigit():
            return ('constant', int(token))
        need(token == 'if', 'renaming expression starts with if')
        self.take('v')
        op = self.take()
        need(op in ('<', '=='), 'renaming comparison')
        pivot = int(self.take())
        self.take('then')
        left = self.expr()
        self.take('else')
        right = self.expr()
        return ('if', op, pivot, left, right)

    def parse(self):
        result = self.expr()
        need(self.index == len(self.tokens), 'whole renaming definition consumed')
        return result


def evaluate(tree, v):
    if tree[0] == 'constant':
        return tree[1]
    _, op, pivot, left, right = tree
    test = v < pivot if op == '<' else v == pivot
    return evaluate(left if test else right, v)


def balanced_entries(tree):
    need(tree[0] == 'if', 'renaming tree node')
    _, op, pivot, left, right = tree
    if op == '==':
        need(left[0] == 'constant' and right == ('constant', 0), 'leaf mapping with zero default')
        return [(pivot, left[1])], 1
    a, da = balanced_entries(left)
    b, db = balanced_entries(right)
    need(a[-1][0] < pivot == b[0][0], 'binary pivot separates exact sorted domains')
    need(abs(len(a) - len(b)) <= 1, 'balanced branch sizes')
    return a + b, 1 + max(da, db)


def clauses(body, sid, row, literal_list):
    ids = re.findall(r'^def saved(?:Learned)?Id : Nat := (\d+)$', body, re.M)
    need(ids == [str(sid)], 'literal saved ID ' + str(sid))
    definitions = re.findall(r'^def hint(\d{3}) : CNF\.Clause Nat := (\[[^\n]*\])$', body, re.M)
    need([int(i) for i, _ in definitions] == list(range(len(row['hints']))), 'all ordered hint definitions')
    need([literal_list(s) for _, s in definitions] == row['hints'], 'original ordered clause literals ' + str(sid))
    match = re.search(r'^def savedHintIds : List Nat := (\[[^\n]*\])$', body, re.M)
    need(match is not None and ast.literal_eval(match.group(1)) == row['hint_ids'], 'original hint IDs ' + str(sid))
    hints = re.search(r'^def savedHints : CNF Nat :=\n  \[([^\n]*)\]$', body, re.M)
    need(hints is not None and [v.strip() for v in hints.group(1).split(',')]
         == [f'hint{i:03}' for i in range(len(row['hints']))], 'entire savedHints ordering')
    learned = re.search(r'^def savedLearned : CNF\.Clause Nat := (\[[^\n]*\])$', body, re.M)
    need(learned is not None and literal_list(learned.group(1)) == row['learned'], 'original learned literals')
    need('def localFormula : CNF Nat := savedHints ++ negUnits savedLearned\n' in body, 'whole formula including negUnits')
    need('theorem saved_local_unsat : CNF.Unsat localFormula := by\n' in body, 'unconditional donor/local UNSAT API')
    need('theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=\n  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat\n' in body, 'ordinary entailment API')


def main():
    for relative, pin in PINS.items():
        need(sha(ROOT / relative) == pin, 'frozen review input ' + relative)
    # Reuse the earlier independent raw-data parser, never a source generator.
    helper_path = ROOT / 'reviews/review_local37.py'
    helpers = runpy.run_path(str(helper_path), run_name='independent_helpers_only')
    original = helpers['raw_records'](set(EXPECTED_IDS + EXPECTED_DONORS))
    rows = {r['saved_id']: r for r in json.loads((ROOT / 'data/exact_saved_actions_20040_20103.json').read_text())['records']}
    manifest = json.loads((ROOT / 'data/remaining27_manifest.json').read_text())
    local37 = json.loads((ROOT / 'data/local37_manifest.json').read_text())
    need(manifest['status'] == 'GENERATED_UNCOMPILED_DONORS_PENDING_GATES', 'pending module status')
    need(manifest['covered_actions'] == EXPECTED_IDS, 'exact remaining27 coverage')
    need(set(EXPECTED_IDS).isdisjoint(local37['covered_actions'])
         and set(EXPECTED_IDS) | set(local37['covered_actions']) == set(range(20040, 20104)), 'disjoint37+27 coverage')
    source_path = ROOT / manifest['source']['path']
    source = source_path.read_text()
    bodies = helpers['extract_namespaces'](source)
    need(sorted(bodies) == EXPECTED_IDS and len(bodies) == 27, '27 exact namespaces')
    expected_imports = [MOD + '.SavedRupDirect19963', MOD + '.SavedRupNewRepresentatives20024_20035', 'Std.Sat.CNF.Relabel']
    need(re.findall(r'^import (\S+)$', source, re.M) == expected_imports, 'exact pending imports')
    prohibited = r'\b(sorry|admit|axiom|native_decide|run_cmd|run_elab|run_meta|addDecl|implemented_by|unsafe|elab)\b|#eval|@\[extern\]|set_option\s+debug\.'
    need(not re.search(prohibited, re.sub(r'/-.*?-/', '', source, flags=re.S)), 'prohibited constructs absent')
    donors = {}
    donor_results = []
    peer63 = ROOT / manifest['peer63_source_copy']['path']
    for dep in manifest['dependencies']:
        sid = dep['saved_id']
        need(dep['verification_status'] == 'PENDING_OWNER_GATES', 'donor acceptance is not fabricated')
        p = Path(dep['local_source']) if sid == 19963 else peer63
        need(sha(p) == dep['source_sha256'] and p.stat().st_size == dep['source_bytes'], 'exact pinned donor source')
        donors[sid] = helpers['extract_namespaces'](p.read_text())[sid]
        clauses(donors[sid], sid, original[sid], helpers['literal_list'])
        donor_results.append({'saved_id': sid, 'source_sha256': sha(p), 'verification_status': dep['verification_status']})
    need(sorted(donors) == EXPECTED_DONORS, 'four intended donors')

    transports = {r['saved_id']: r for r in manifest['transports']}
    cases, endpoints = [], []
    for sid in EXPECTED_IDS:
        body, record, raw = bodies[sid], transports[sid], original[sid]
        clauses(body, sid, raw, helpers['literal_list'])
        did = record['donor_saved_id']
        need(did in donors, 'pending donor namespace exists')
        rename = re.search(r'^def rename \(v : Nat\) : Nat :=\n(.*?)\n\ntheorem localFormula_relabel', body, re.M | re.S)
        need(rename is not None, 'balanced renaming definition exists')
        tree = RenameParser(rename.group(1)).parse()
        pairs, depth = balanced_entries(tree)
        mapping = dict(pairs)
        expected_mapping = [(x - 1, y - 1) for x, y in record['mapping_one_based']]
        need(pairs == expected_mapping and len(mapping) == len(pairs), 'exact balanced zero-based mapping')
        variables = {v for clause in original[did]['formula'] for v, _ in clause}
        need(set(mapping) == variables, 'every donor variable mapped exactly once')
        # Predicate values are constant on each interval cut at k and k+1.
        partition_starts = sorted({0} | set(mapping) | {k + 1 for k in mapping})
        need(all(evaluate(tree, v) == mapping.get(v, 0) for v in partition_starts), 'total Nat mapping including zero default')
        mapped = [[(evaluate(tree, v), sign) for v, sign in clause] for clause in original[did]['formula']]
        need(mapped == raw['formula'], 'complete ordered relabel identity including negated learned units')
        dns = f'{LOCAL_NS}.SavedStep{did}Direct'
        need(f'CNF.relabel rename {dns}.localFormula = localFormula := by\n  decide +kernel' in body, 'exact full equality proof statement')
        need(f'  rw [← localFormula_relabel]\n  exact CNF.unsat_relabel rename {dns}.saved_local_unsat' in body, 'same-donor UNSAT transport')
        suffixes = ['localFormula_relabel', 'saved_local_unsat', 'saved_clause_entailment']
        need(re.findall(r'^theorem (\w+)', body, re.M) == suffixes, 'three exact public endpoints')
        need(re.findall(r'^#print axioms (\S+)$', body, re.M) == suffixes, 'three matching printed endpoints')
        named = [f'{LOCAL_NS}.SavedStep{sid}Direct.{name}' for name in suffixes]
        need(record['endpoints'] == named, 'per-case manifest endpoints')
        endpoints += named
        need(record['learned_index'] == rows[sid]['learned_index'] == sid - 19463, 'original learned index')
        need(record['trace_position'] == raw['position'] == rows[sid]['trace_location']['position'], 'deletion-aware position')
        need(record['hint_count'] == len(raw['hints']) and record['negated_learned_units'] == len(raw['learned']), 'complete formula sizes')
        cases.append({'saved_id': sid, 'donor': did, 'hint_count': len(raw['hints']), 'negated_units': len(raw['learned']),
                      'mapped_variables': len(mapping), 'rename_depth': depth, 'full_ordered_formula_equal': True})
    need(endpoints == manifest['endpoints'] and len(endpoints) == len(set(endpoints)) == 81, '81 distinct ordered endpoints')

    binding_meta = json.loads((ROOT / 'provenance/original_bindings_remaining27_source.json').read_text())
    binding_path = ROOT / binding_meta['source']['path']
    binding = binding_path.read_text()
    binding_ns = NS + '.SavedRup20040_20103OriginalBindingsRemaining27'
    need(binding_meta['status'] == 'GENERATED_UNCOMPILED_DEPENDENCIES_PENDING_GATES', 'new binding acceptance status')
    need(binding_meta['action_ids'] == EXPECTED_IDS, 'binding coverage')
    need(re.findall(r'^namespace (\S+)$', binding, re.M) == [binding_ns]
         and re.findall(r'^end (\S+)$', binding, re.M) == [binding_ns], 'binding namespace')
    need(re.findall(r'^import (\S+)$', binding, re.M) == [MOD + '.SavedTraceAssembly', MOD + '.SavedRup20040_20103Remaining27'], 'binding imports')
    actions = re.findall(r'^theorem action_(\d+)_exact : learnedAction \(⟨(\d+), by decide⟩ : Fin 11649\) = \.addRup (\d+) #(\[[^\n]*?\]) #(\[[^\n]*?\]) := by\n  rfl$', binding, re.M)
    need([int(r[0]) for r in actions] == EXPECTED_IDS, 'all27 action equalities')
    binding_endpoints = []
    for sid_text, j_text, raw_id, learned, hints in actions:
        sid, j = int(sid_text), int(j_text)
        row = rows[sid]
        need(int(raw_id) == sid and j == row['learned_index'], 'action ID/index binding')
        need(ast.literal_eval(learned) == row['learned_clause'] and ast.literal_eval(hints) == original[sid]['hint_ids'], 'original raw action arrays')
        need(f'/-- Saved action {sid}; deletion-aware trace position {original[sid]["position"]}. -/' in binding, 'binding position annotation')
        fin = f'(⟨{j}, by decide⟩ : Fin 11649)'
        formula = f'''theorem formula_{sid}_exact :
    (savedHintIndices {fin}).map savedClause ++ negUnits (learnedClause {fin}) =
      SavedStep{sid}Direct.localFormula := by
  rfl'''
        unsat = f'''theorem original_local_unsat_{sid} :
    CNF.Unsat ((savedHintIndices {fin}).map savedClause ++
      negUnits (learnedClause {fin})) := by
  rw [formula_{sid}_exact]
  exact SavedStep{sid}Direct.saved_local_unsat'''
        need(formula in binding and unsat in binding, 'complete original formula equality and reuse')
        need(all(0 < h <= 19462 for h in original[sid]['hint_ids']), 'all original hints use the exact initial-clause branch')
        binding_endpoints += [f'{binding_ns}.action_{sid}_exact', f'{binding_ns}.formula_{sid}_exact', f'{binding_ns}.original_local_unsat_{sid}']
    need(binding_meta['endpoints'] == binding_endpoints == re.findall(r'^#print axioms (\S+)$', binding, re.M), '81 exact original-binding endpoints')
    need([binding_ns + '.' + name for name in re.findall(r'^theorem (\w+)', binding, re.M)] == binding_endpoints, 'only intended original-binding public theorems')
    for accessor in binding_meta['original_accessor_sources']:
        need(sha(accessor['path']) == accessor['sha256'], 'existing accessor source pin')
    assembly = (ROOT / 'global_lean_env/P196/FoldedDFAMonitor/Native22Refutation/SavedTraceAssembly.lean').read_text()
    need('(learnedHints j).toList.map (fun id => id - 1)' in assembly, 'raw IDs subtracted once')
    need('if h : i < 19462 then initialClause ⟨i, h⟩ else' in assembly, 'original initial-clause branch')

    block_meta = json.loads((ROOT / 'provenance/original_block64_source.json').read_text())
    block_path = ROOT / block_meta['source']['path']
    block = block_path.read_text()
    block_ns = NS + '.SavedRup20040_20103OriginalBlock64'
    need(block_meta['status'] == 'GENERATED_UNCOMPILED_DEPENDENCIES_PENDING_GATES', 'block acceptance status')
    needed_imports = [MOD + '.SavedRup20040_20103OriginalBindings37', MOD + '.SavedRup20040_20103OriginalBindingsRemaining27',
                      MOD + '.SavedHintOrder.Part004', MOD + '.SavedHintOrder.Part005', 'Init.Data.Fin.Lemmas']
    need(re.findall(r'^import (\S+)$', block, re.M) == needed_imports, 'consumer imports')
    need(re.findall(r'^namespace (\S+)$', block, re.M) == [block_ns]
         and re.findall(r'^end (\S+)$', block, re.M) == [block_ns], 'consumer namespace')
    expected_proof = []
    for offset, sid in enumerate(range(20040, 20104)):
        owner = 'SavedRup20040_20103OriginalBindingsRemaining27' if sid in EXPECTED_IDS else 'SavedRup20040_20103OriginalBindings37'
        name = f'{owner}.original_local_unsat_{sid}'
        expected_proof += ['  refine Fin.cases ?_ ?_', '  · exact ' + name]
        need(rows[sid]['learned_index'] == 577 + offset, 'full interval original index')
        need(block_meta['finite_cases'][offset] == {'block_offset': offset, 'learned_index': 577 + offset, 'saved_id': sid, 'endpoint': NS + '.' + name}, 'finite case manifest identity')
    expected_proof += ['  intro j', '  exact Fin.elim0 j']
    local_proof = re.search(r'theorem original_local_unsat_all :(.*?) := by\n(.*?)\n\n/-- The same64', block, re.S)
    need(local_proof is not None and local_proof.group(2) == '\n'.join(expected_proof), 'exact64 finite eliminations and empty tail')
    expected_type = '''∀ j : Fin 64,
      CNF.Unsat ((savedHintIndices (⟨577 + j.val, block_index_lt j⟩ : Fin 11649)).map savedClause ++
        negUnits (learnedClause (⟨577 + j.val, block_index_lt j⟩ : Fin 11649)))'''
    need(compact(local_proof.group(1)) == compact(expected_type), 'consumer quantified full-formula statement')
    need('private theorem block_index_lt (j : Fin 64) : 577 + j.val < 11649 := by\n  exact Nat.lt_trans (Nat.add_lt_add_left j.isLt 577) (by decide)' in block, 'valid interval-bound proof API')
    hp_expected = '''theorem original_hint_indices_prior_all (j : Fin 64) :
    ∀ k ∈ savedHintIndices (⟨577 + j.val, block_index_lt j⟩ : Fin 11649),
      k < 19462 + (577 + j.val) := by
  let i : Fin 11649 := ⟨577 + j.val, block_index_lt j⟩
  have hlo : 577 ≤ i.val := by
    change 577 ≤ 577 + j.val
    omega
  have hhi : i.val < 641 := by
    change 577 + j.val < 641
    exact Nat.add_lt_add_left j.isLt 577
  change ∀ k ∈ savedHintIndices i, k < 19462 + i.val
  by_cases h : i.val < 640
  · exact SavedHintOrder.hint_indices_prior_of_range 512 128
      SavedHintOrder.range004_checked i (by omega) h
  · exact SavedHintOrder.hint_indices_prior_of_range 640 128
      SavedHintOrder.range005_checked i (by omega) (by omega)'''
    need(hp_expected in block, 'exact existing hint-order API application')
    need([block_ns + '.' + n for n in re.findall(r'^theorem (\w+)', block, re.M)]
         == block_meta['endpoints'] == re.findall(r'^#print axioms (\S+)$', block, re.M), 'two exact consumer endpoints')
    need(all(577 + j < 11649 for j in range(64)), 'Fin64 embeds into original Fin11649')
    range_counts = collections.Counter('004' if 577 + j < 640 else '005' for j in range(64))
    need(range_counts == {'004': 63, '005': 1} and 577 + 63 == 640, 'j640 belongs to Part005')

    accepted_hint_receipts = []
    for dep in block_meta['hint_order_dependencies']:
        name = dep['module'][len(MOD) + 1:]
        source_file = ROOT / 'global_lean_env' / Path(*dep['module'].split('.')).with_suffix('.lean')
        object_file = source_file.with_suffix('.olean')
        need(sha(source_file) == dep['sha256'] == sha(dep['path']), 'accepted hint-order source pin')
        base = ROOT / 'global_provenance/modules' / name
        cp, rp = base / 'compile/receipt.json', base / 'official/receipt.json'
        compile_receipt, replay = json.loads(cp.read_text()), json.loads(rp.read_text())
        identities = {'source': sha(source_file), 'object': sha(object_file)}
        need(compile_receipt['status'] == 'COMPILER_SUCCESS' and compile_receipt['returncode'] == 0, 'existing hint compile status')
        need(compile_receipt['source_sha256'] == identities['source'] and compile_receipt['object_sha256'] == identities['object'], 'accepted compile object identity')
        need(sha(base / 'compile/compiler.log') == compile_receipt['compiler_log_sha256'], 'original compile log')
        need(replay['status'] == 'PASS' and replay['before'][dep['module']] == identities == replay['after'][dep['module']], 'accepted same-object hint replay')
        need([s['stage'] for s in replay['steps']] == ['official_kernel_replay', 'imported_axiom_audit'], 'accepted replay/audit stages')
        for step in replay['steps']:
            need(step['returncode'] == 0 and sha(base / 'official' / (step['stage'] + '.log')) == step['log_sha256'], 'actual successful prior hint logs')
        accepted_hint_receipts.append({'module': dep['module'], **identities, 'compile_receipt_sha256': sha(cp), 'replay_audit_receipt_sha256': sha(rp)})
    core = (ROOT / 'global_lean_env/P196/FoldedDFAMonitor/Native22Refutation/SavedHintOrderCore.lean').read_text()
    need('theorem hint_indices_prior_of_range (lo count : Nat)' in core
         and '(hl : lo ≤ j.val) (hu : j.val < lo + count)' in core
         and '∀ k ∈ savedHintIndices j, k < 19462 + j.val' in core, 'hint-order theorem signature')
    for part, lo in [('004', 512), ('005', 640)]:
        part_source = (ROOT / f'global_lean_env/P196/FoldedDFAMonitor/Native22Refutation/SavedHintOrder/Part{part}.lean').read_text()
        need(f'theorem range{part}_checked : checkHintRange {lo} 128 = true' in part_source, 'exact accepted range theorem')
    fin = Path('/workspace/scratch/aaec22e94ece/lean-4.19.0-linux/src/lean/Init/Data/Fin')
    need('@[elab_as_elim] def cases {motive : Fin (n + 1) → Sort _}\n    (zero : motive 0) (succ : ∀ i : Fin n, motive i.succ) :\n    ∀ i : Fin (n + 1), motive i' in (fin / 'Lemmas.lean').read_text(), 'Fin.cases dependent API')
    need('def elim0.{u} {α : Sort u} : Fin 0 → α' in (fin / 'Basic.lean').read_text(), 'Fin.elim0 empty-tail API')
    need(not re.search(prohibited, re.sub(r'/-.*?-/', '', binding + '\n' + block, flags=re.S)), 'new consumers contain no prohibited constructs')
    for relative, pin in PINS.items():
        need(sha(ROOT / relative) == pin, 'review inputs remained unchanged')

    result = {
        'schema': 'p196-r59-remaining27-and-consumers-independent-source-review-v1',
        'status': 'PASS_SOURCE_SEMANTICS_AND_API_ONLY',
        'reviewed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'review_script_sha256': sha(__file__), 'independent_raw_parser_sha256': sha(helper_path),
        'source_hashes': {k: v for k, v in PINS.items() if k.endswith('.lean.txt')},
        'input_pins': {k: v for k, v in PINS.items() if not k.endswith('.lean.txt')},
        'raw_cnf_sha256': helpers['CNF_PIN'], 'raw_lrat_sha256': helpers['LRAT_PIN'],
        'remaining27': {
            'actions': 27, 'endpoints': 81, 'complete_ordered_formula_identities': 27,
            'negated_units_included': True, 'balanced_maps_match_manifest_and_all_Nat_defaults': True,
            'donor_group_sizes': dict(collections.Counter(r['donor'] for r in cases)),
            'donors': donor_results, 'cases': cases,
            'acceptance_status': 'SOURCE_ONLY_ALL_FOUR_DONORS_REMAIN_MARKED_PENDING_OWNER_GATES',
        },
        'original_bindings_remaining27': {
            'actions': 27, 'endpoints': 81, 'action_literals_and_indices_match': True,
            'deletion_aware_positions_match': True, 'complete_original_formulas_match': True,
            'raw_hint_ids_subtracted_once': True, 'all_hints_original_initial_clauses': True,
            'proof_reuses_corresponding_local_endpoint_without_extra_hypotheses': True,
        },
        'combined64': {
            'public_endpoints': 2, 'saved_ids': [20040, 20103], 'learned_indices': [577, 640],
            'ordered_finite_cases': 64, 'local37_remaining27_partition_exact': True,
            'empty_tail': 'Fin.elim0', 'hint_range004_cases': 63, 'hint_range005_cases': 1,
            'last_saved_id': 20103, 'last_learned_index': 640, 'last_range': 'Part005',
            'accepted_hint_order_receipts': accepted_hint_receipts,
        },
        'definite_source_or_api_errors': [],
        'native_execution': False, 'solver_execution': False, 'census_execution': False,
        'scope': 'Independent source-level review only. No new Lean compilation, replay, imported audit, original-core UNSAT, complete refutation, or P196 verdict is asserted.',
        'remaining_limits': 'Donor and target native acceptance remains pending. The rfl original-data bindings and kernel-decided relabel equalities still require actual elaboration within the assigned resource limits.',
    }
    output = ROOT / 'reviews/remaining27_and_consumers_review.json'
    output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'report': str(output), 'sha256': sha(output),
                      'remaining27_endpoints': 81, 'original_binding_endpoints': 81, 'consumer_endpoints': 2,
                      'groups': result['remaining27']['donor_group_sizes']}))


if __name__ == '__main__':
    main()
