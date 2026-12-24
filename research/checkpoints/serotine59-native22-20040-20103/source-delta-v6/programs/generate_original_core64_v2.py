#!/usr/bin/env python3
"""Factor Core64 through Core37 and exactly27 remaining initial-hint cases.

Historical sources remain immutable. This generator does not execute Lean.
"""
from pathlib import Path
import ast
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'Agent104.DFASafety.Native22Refutation'
SHORT = 'SavedRup20040_20103OriginalCore64'
MODULE = 'P196.FoldedDFAMonitor.Native22Refutation.' + SHORT
NS = PREFIX + '.' + SHORT
HISTORICAL = 'c61314bebee78901438f83235ff2f64b73507634e3c2a8a1ce5a9aec40bcfc83'
CORE37 = 'SavedRup20040_20103OriginalCore37'
BLOCK64 = 'SavedRup20040_20103OriginalBlock64'

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def pinned(path, pin):
    raw = path.read_bytes()
    assert sha(raw) == pin, str(path)
    return raw

def write_new(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    assert not path.exists() or path.read_bytes() == raw, 'Different frozen output: ' + str(path)
    path.write_bytes(raw)

def main():
    old_path = ROOT / ('drafts/' + SHORT + '.lean.txt')
    old_raw = pinned(old_path, HISTORICAL)
    old = old_raw.decode()
    core37_manifest = json.loads(pinned(ROOT / 'provenance/original_core37_source.json',
        '0647d6e4c624c7d6410c0f303fe1a186f3902ad1cb0b00d4f507405d727634f0'))
    core37_source = core37_manifest['source']
    pinned(ROOT / core37_source['path'], core37_source['sha256'])
    remaining_manifest = json.loads(pinned(ROOT / 'data/remaining27_manifest.json',
        '4fae43b96e1cfe4b2516243f3504a574a7521fd8e7f01be64bd17c050b547a9c'))
    prior_binding_manifest = json.loads(pinned(ROOT / 'provenance/original_bindings_remaining27_source.json',
        '74fdbf655f130b386db043bc8727fa6761f63ca78753fda1bd84378e49b4da38'))
    remaining_source = prior_binding_manifest['source']
    pinned(ROOT / remaining_source['path'], remaining_source['sha256'])
    block_path = ROOT / ('drafts/' + BLOCK64 + '.lean.txt')
    block_raw = pinned(block_path, 'a74c9551cf1c6fcfe45a9b2030a59f3ba5f35d39bcde4ce6150364fef4607cc9')
    ids37 = core37_manifest['action_ids']
    ids27 = remaining_manifest['covered_actions']
    owned = list(range(20040, 20104))
    assert len(ids37) == len(set(ids37)) == 37 and ids37 == sorted(ids37)
    assert len(ids27) == len(set(ids27)) == 27 and ids27 == sorted(ids27)
    assert set(ids37).isdisjoint(ids27) and sorted(ids37 + ids27) == owned
    slots27 = [sid - 20040 for sid in ids27]
    assert slots27 == list(range(13, 23)) + list(range(27, 31)) + list(range(33, 40)) + list(range(41, 47))
    pat = re.compile(r'  refine Fin\.cases \?_ \?_\n  · change \(savedHintIndices\n      \(⟨(?P<index>\d+), by decide⟩ : Fin 11649\)\)\.all \(fun k => decide \(k < 19462\)\) = true\n    simp only \[savedHintIndices, learnedHints, (?P<binding>SavedRup20040_20103OriginalBindings(?:37|Remaining27))\.action_(?P<sid>\d+)_exact\] <;>\n      decide \+kernel\n')
    blocks = list(pat.finditer(old))
    assert [int(m['sid']) for m in blocks] == owned
    selected = [m for m in blocks if int(m['sid']) in ids27]
    assert [int(m['sid']) for m in selected] == ids27
    assert all(m['binding'] == 'SavedRup20040_20103OriginalBindingsRemaining27'
               and int(m['index']) == int(m['sid']) - 19463 for m in selected)
    index_definition = re.search(r'def originalIndex \(j : Fin 64\) : Fin 11649 :=\n[^\n]+\n', old).group()
    names = ['original_hints_initial', 'original_core_entails_all']
    statements = {n: re.search(r'theorem ' + n + r' \(j : Fin 64\) :\n.*? := by\n', old, re.S).group() for n in names}
    text = '\n'.join([
        'import P196.FoldedDFAMonitor.Native22Refutation.' + BLOCK64,
        'import P196.FoldedDFAMonitor.Native22Refutation.' + CORE37,
        '', '/-! Core64 v2: reuse Core37 for its37 original cases; check only the remaining27.',
        'This draft requires accepted Core37, Remaining27 original bindings, and Block64.',
        'The historical Core64 source and its public64-case statements remain unchanged. -/',
        'namespace ' + NS, 'open Std.Sat', 'open ' + PREFIX,
        'open SavedTraceAccess SavedTraceAssembly RupComposition InitialClauseTransport',
        'set_option autoImplicit false', 'set_option Elab.async false',
        'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 20000000', '',
        index_definition.rstrip(), '',
        '/-- Exactly the27 Core64 slots outside the imported Core37 subfamily. -/',
        'def remainingSlot : Fin 27 → Fin 64 :=']) + '\n'
    text += ''.join(f'  Fin.cases (⟨{slot}, by decide⟩ : Fin 64) <|\n' for slot in slots27)
    text += '''  Fin.elim0

private theorem remaining_hints_initial_checked :
    ∀ j : Fin 27, (savedHintIndices (originalIndex (remainingSlot j))).all
      (fun k => decide (k < 19462)) = true := by
'''
    text += ''.join(m.group() for m in selected)
    text += '''  intro j
  exact Fin.elim0 j

private theorem remaining_hints_initial (j : Fin 27) :
    ∀ k ∈ savedHintIndices (originalIndex (remainingSlot j)), k < 19462 := by
  intro k hk
  exact of_decide_eq_true (List.all_eq_true.mp (remaining_hints_initial_checked j) k hk)

private theorem remaining_core_entails (j : Fin 27) :
    EntailsClause compactCore (learnedClause (originalIndex (remainingSlot j))) := by
  refine entails_of_local_unsat
    (hints := (savedHintIndices (originalIndex (remainingSlot j))).map savedClause) ?_ ?_
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    exact savedClause_initial_entailed ⟨k, remaining_hints_initial j k hk⟩
  · exact SavedRup20040_20103OriginalBlock64.original_local_unsat_all (remainingSlot j)

'''
    for name, private_name in zip(names, ['remaining_hints_initial', 'remaining_core_entails'], strict=True):
        text += statements[name] + '  revert j\n'
        for sid in owned:
            theorem = CORE37 + '.' + name if sid in ids37 else private_name
            slot = ids37.index(sid) if sid in ids37 else ids27.index(sid)
            text += '  refine Fin.cases ?_ ?_\n' + f'  · exact {theorem} ⟨{slot}, by decide⟩\n'
        text += '  intro j\n  exact Fin.elim0 j\n\n'
    text += ''.join('#print axioms ' + name + '\n' for name in names) + 'end ' + NS + '\n'
    raw = text.encode()
    out = ROOT / ('drafts/core64_v2/' + SHORT + '.lean.txt')
    write_new(out, raw)
    assert sha(old_path.read_bytes()) == HISTORICAL
    assert text.count('decide +kernel') == 27
    assert 'SavedRup20040_20103OriginalBindings37.action_' not in text
    assert text.count(CORE37 + '.original_hints_initial ⟨') == 37
    assert text.count(CORE37 + '.original_core_entails_all ⟨') == 37
    assert text.count('  · exact remaining_hints_initial ⟨') == 27
    assert text.count('  · exact remaining_core_entails ⟨') == 27
    assert text.count('refine entails_of_local_unsat') == 1
    assert text.count(BLOCK64 + '.original_local_unsat_all') == 1
    assert text.count('  refine Fin.cases ?_ ?_') == 155
    assert index_definition in text
    assert all(statement in text for statement in statements.values())
    assert len(re.findall(r'^theorem ', text, re.M)) == len(names) == 2
    assert re.findall(r'^#print axioms (\S+)', text, re.M) == names
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|#eval|^\s*(?:axiom|constant)\b', text, re.M)
    ast.parse(Path(__file__).read_text())
    mapping = []
    for sid in owned:
        mapping.append({'saved_action': sid, 'original_learned_index': sid - 19463,
                        'core64_slot': sid - 20040, 'family': 'Core37' if sid in ids37 else 'Remaining27',
                        'family_slot': ids37.index(sid) if sid in ids37 else ids27.index(sid)})
    record = {
        'schema': 'p196-r59-original-core64-source-v2',
        'status': 'GENERATED_UNCOMPILED_REQUIRED_DEPENDENCY_ACCEPTANCES_NOT_SUPPLIED',
        'module': MODULE, 'namespace': NS,
        'source': {'path': str(out.relative_to(ROOT)), 'bytes': len(raw), 'sha256': sha(raw)},
        'generator_sha256': sha(Path(__file__).read_bytes()),
        'historical_core64_source_sha256': HISTORICAL, 'historical_core64_unchanged': True,
        'historical_original_index_definition_sha256': sha(index_definition.encode()),
        'public_statements_unchanged': {name: sha(statement.encode()) for name, statement in statements.items()},
        'endpoints': [NS + '.' + name for name in names],
        'imports': ['P196.FoldedDFAMonitor.Native22Refutation.' + n for n in [BLOCK64, CORE37]],
        'required_direct_dependencies': [
            {'module': 'P196.FoldedDFAMonitor.Native22Refutation.' + CORE37,
             'source': core37_source, 'required_status_before_gate': 'ACTUAL_COMPILER_REPLAY_IMPORTED_AUDIT_ACCEPTED',
             'acceptance_receipt_supplied_to_generator': False,
             'reused_endpoints': [CORE37 + '.' + n for n in names], 'cases_reused_per_endpoint': 37},
            {'module': 'P196.FoldedDFAMonitor.Native22Refutation.' + BLOCK64,
             'source': {'path': str(block_path.relative_to(ROOT)), 'bytes': len(block_raw), 'sha256': sha(block_raw)},
             'required_status_before_gate': 'ACTUAL_COMPILER_REPLAY_IMPORTED_AUDIT_ACCEPTED',
             'acceptance_receipt_supplied_to_generator': False,
             'reused_endpoint': BLOCK64 + '.original_local_unsat_all', 'used_only_on_remaining_slots': True}],
        'required_pending_transitive_dependency': {
            'module': 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103OriginalBindingsRemaining27',
            'source': remaining_source, 'status': 'SOURCE_ONLY_UNCOMPILED',
            'depends_on_remaining27_source_sha256': remaining_manifest['source']['sha256'],
            'required_action_identity_endpoints': [
                'SavedRup20040_20103OriginalBindingsRemaining27.action_' + str(sid) + '_exact' for sid in ids27]},
        'remaining_slot_map': slots27, 'remaining_action_ids': ids27, 'full64_partition': mapping,
        'native_runs': 0, 'ref_mutations': 0, 'publications': 0}
    record.update({
        'existing_accepted_generic_lemmas': [
            {'name': 'RupComposition.entails_of_local_unsat',
             'source_sha256': 'e062a5ec1d361e89e5e60400c1520f804860fde52dcc52fe55a9689e43e3fdfe',
             'object_sha256': '1db3fa8f3bf09c7d9b7152d512d8fcb0715e9739083d75ccf93b78e148a6665a'},
            {'name': 'SavedTraceAssembly.savedClause_initial_entailed',
             'source_sha256': '29091ac8814fe8e72ad4b14b4f3dbf8a6efae90a9a7b936170f6b056166e8a20',
             'object_sha256': '23e14a8227e8cf07272fd377f993961ec0ff55fc344ebfbb04b11faea439f907'}],
        'remaining_initial_hint_cases': [
            {'saved_action': int(m['sid']), 'core64_slot': int(m['sid']) - 20040,
             'fin27_slot': index, 'original_learned_index': int(m['index']),
             'historical_case_sha256': sha(m.group().encode()), 'body_unchanged': True}
            for index, m in enumerate(selected)],
        'self_review': {'original_index_unchanged': True, 'full64_statements_unchanged': True,
            'exact_complement_partition': True, 'initial_hint_kernel_checks': 27,
            'duplicated_core37_hint_checks': 0, 'core37_hints_reused': 37,
            'core37_core_entailments_reused': 37, 'remaining_hint_bodies_unchanged': 27,
            'semantic_composition_scoped_to_remaining27': True, 'public_theorems': 2,
            'python_ast': 'PASS', 'forbidden_tokens': []},
        'scope': 'Same original64-case statements and namespace as historical c613; reuse37 plus remaining27, no complete native22 refutation or P196 verdict.'})
    manifest_out = ROOT / 'provenance/original_core64_v2_source.json'
    write_new(manifest_out, (json.dumps(record, indent=2) + '\n').encode())
    print(json.dumps({'source': record['source'], 'manifest_sha256': sha(manifest_out.read_bytes()),
                      'remaining_slot_map': slots27, 'endpoints': record['endpoints'],
                      'self_review': record['self_review'], 'native_runs': 0}, indent=2))

if __name__ == '__main__':
    main()
