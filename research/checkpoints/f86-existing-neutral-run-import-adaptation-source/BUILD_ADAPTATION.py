from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PACKET = ROOT / 'packet'
SOURCE = Path('/workspace/scratch/uniform-lower-first-exit-carry-ports-0001/packet')
NATIVE = Path('/workspace/scratch/root468-lower-nine-finite-exit166-correction01/native')
MODULE = 'ExistingNeutralBandRunSupplier'

def fp(data):
    if isinstance(data, str): data = data.encode()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(), 'mode': '100644'}

def save(name, body):
    p = PACKET / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(body)

def save_json(name, value): save(name, json.dumps(value, indent=2, ensure_ascii=False) + '\n')

sources = {
    'P196.PaperBulkArithmetic.Local': (SOURCE / 'repository_sources/P196/PaperBulkArithmetic/Local.lean').read_text(),
    'P196.Agent1PeriodicEighteenReturn.RunAncestry': (SOURCE / 'repository_sources/P196/Agent1PeriodicEighteenReturn/RunAncestry.lean').read_text(),
    'P196.PaperBandBudgets.Runs': (SOURCE / 'repository_sources/P196/PaperBandBudgets/Runs.lean').read_text(),
}
selection = [
    ('P196.PaperBulkArithmetic.Local', 'PaperBulkArithmetic', 'ConstantRun'),
    ('P196.Agent1PeriodicEighteenReturn.RunAncestry', 'RunAncestry', 'carry_pred'),
    *[('P196.PaperBandBudgets.Runs', 'PaperBandBudgets', name) for name in [
        'Band', 'kappa', 'runDigit', 'runDefect', 'run_arithmetic', 'run_nine_arithmetic',
        'band_mirror', 'band_carry', 'band_output', 'reflected_run_no_overflow', 'nine_run_no_overflow']],
]

def exact_declaration(module, name):
    text = sources[module]
    matches = list(re.finditer(r'^(?:theorem|def|abbrev) ' + re.escape(name) + r'\b', text, re.M))
    assert len(matches) == 1
    start = matches[0].start()
    next_command = re.search(r'^(?:theorem|def|abbrev|end|#print)\b', text[matches[0].end():], re.M)
    end = matches[0].end() + next_command.start() if next_command else len(text)
    span = text[start:end].rstrip()
    while span.endswith('-/'):
        depth = 1
        at = len(span) - 2
        while at > 0 and depth:
            if span[at - 2:at] == '-/': depth += 1; at -= 2
            elif span[at - 2:at] == '/-': depth -= 1; at -= 2
            else: at -= 1
        assert depth == 0
        span = span[:at].rstrip()
    end = start + len(span)
    return span + '\n', {'start_character': start, 'end_character_exclusive': end,
                          'first_line': text.count('\n', 0, start) + 1,
                          'last_line': text.count('\n', 0, end) + 1}

extracted = {}
parts = ['import P196.Foundations.LychrelDigitSums\n\n',
         '/- Exact source extraction of existing repository declarations.\n'
         '   No theorem body is rewritten and no new mathematical result is claimed.\n'
         '   The selected API requires fresh component admission before use. -/\n\n',
         'set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n']
namespace = None
for module, ns, name in selection:
    if ns != namespace:
        if namespace: parts.append('end ' + namespace + '\n\n')
        parts.append('namespace ' + ns + '\n')
        if ns == 'RunAncestry': parts.append('open DecimalDigits FoldedDecimal\n\n')
        elif ns == 'PaperBandBudgets': parts.append('open DecimalDigits FoldedDecimal RunAncestry\n\n')
        else: parts.append('\n')
        namespace = ns
    body, span = exact_declaration(module, name)
    parts.append(body + '\n')
    full_name = ns + '.' + name
    extracted[full_name] = {'original_module': module, 'original_source': fp(sources[module]),
                            'original_span': span, 'declaration': body, 'declaration_binding': fp(body),
                            'visibility': 'public', 'namespace_retained': True,
                            'header_and_proof_body_unchanged': True}
parts.append('end ' + namespace + '\n\n')
publics = ['PaperBandBudgets.band_mirror', 'PaperBandBudgets.band_carry', 'PaperBandBudgets.nine_run_no_overflow']
parts.extend('#print axioms ' + name + '\n' for name in publics)
carrier = ''.join(parts)
save(MODULE + '.lean', carrier)
audit = '''import ExistingNeutralBandRunSupplier
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_band_mirror (q : Nat → Nat) (L a b s : Nat) (ha : Admissible L q)
    (hb : b ≤ L) (hr : ∀ i, a ≤ i → i < b → q i = s) :
    ∀ i, L - b ≤ i → i < L - a → q i = s := by
  exact PaperBandBudgets.band_mirror q L a b s ha hb hr

theorem literal_band_carry (q : Nat → Nat) (L a b s : Nat) (ha : Admissible L q)
    (hab : a < b) (hb : b ≤ L) (hr : ∀ j, a ≤ j → j < b → q j = s)
    (i : Nat) (hi : a < i) (hj : i ≤ b) :
    carry q i = (s + carry q a) / 10 := by
  exact PaperBandBudgets.band_carry q L a b s ha hab hb hr i hi hj

theorem literal_nine_run_no_overflow (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hab : a < b) (hb : b ≤ L)
    (hr : ∀ i, a ≤ i → i < b → q i = 9) (hg : carry q L = 0) :
    ∀ i, a ≤ i → i < b →
      nextColumns q L i = 9 * (2 - carry q a - carry q (L - b)) := by
  exact PaperBandBudgets.nine_run_no_overflow q L a b ha hab hb hr hg

theorem literal_band_equivalence (q : Nat → Nat) (a b s : Nat) :
    PaperBandBudgets.Band q a b s ↔ (∀ i, a ≤ i → i < b → q i = s) := Iff.rfl

#print axioms literal_band_mirror
#print axioms literal_band_carry
#print axioms literal_nine_run_no_overflow
#print axioms literal_band_equivalence
'''
save(MODULE + 'Audit.lean', audit)
consumer = (SOURCE / 'LowerFirstExitCarryPorts.lean').read_text()
consumer_audit = (SOURCE / 'LowerFirstExitCarryPortsAudit.lean').read_text()
before = 'import P196.PaperBandBudgets.Runs\n'
after = 'import ' + MODULE + '\n'
assert consumer.count(before) == 1 and after not in consumer
adapted = consumer.replace(before, after, 1)
assert adapted.replace(after, before, 1) == consumer
save('proposed_consumer/LowerFirstExitCarryPorts.lean', adapted)
save('proposed_consumer/LowerFirstExitCarryPortsAudit.lean', consumer_audit)
save('reference/UNADAPTED_CONSUMER.lean', consumer)
save('reference/UNADAPTED_CONSUMER_AUDIT.lean', consumer_audit)
for module, body in sources.items(): save('reference/' + module.replace('.', '/') + '.lean', body)
foundation = (SOURCE / 'repository_sources/P196/Foundations/LychrelDigitSums.lean').read_text()
saved_foundation = Path('/workspace/scratch/root64-six-r92-original-20261225/evidence/r64-middle-eleven-twelve-through-seventeen-native/evidence/imports/P196/Foundations/LychrelDigitSums.lean').read_text()
assert foundation == saved_foundation
save('reference/FOUNDATION_SOURCE.lean', foundation)
input_body = (NATIVE / 'INPUT_BINDINGS.json').read_text()
input_map = json.loads(input_body)
foundation_rows = [row for row in input_map['objects'] if 'Foundation' in row['module']]
assert len(foundation_rows) == 1
row = foundation_rows[0]
assert row['module'] == 'P196.Foundations.LychrelDigitSums'
data = Path(row['path']).read_bytes()
assert fp(data) == row['binding']
save_json('FOUNDATION_COMPATIBILITY.json', {
    'schema': 1, 'status': 'EXACT_CANONICAL_FOUNDATION_SOURCE_AND_EXISTING_OBJECT_BOUND',
    'current_parent_input_map': {'path': str(NATIVE / 'INPUT_BINDINGS.json'), 'binding': fp(input_body), 'objects': len(input_map['objects'])},
    'current_foundation_object': row,
    'physical_existing_object_matches': True,
    'physical_object_is_symlink': Path(row['path']).is_symlink(),
    'foundation_source': fp(foundation),
    'same_source_as_saved_accepted_dependency': True,
    'canonical_import_name': row['module'],
    'separate_Foundation_module_in_current_input_map': False,
    'adaptation_imports_existing_canonical_module_only': True,
    'foundation_recompiled_or_renamed': False,
    'new_declaration_namespaces': ['PaperBulkArithmetic', 'RunAncestry', 'PaperBandBudgets'],
    'namespace_collisions_with_complete_foundation_source': [ns for ns in ['PaperBulkArithmetic', 'RunAncestry', 'PaperBandBudgets'] if re.search(r'^namespace ' + ns + r'\b', foundation, re.M)],
    'qualification': 'Source/module-name compatibility and existing object bytes only. No import/elaboration execution and no assertion that a new carrier object already exists.',
    'native_executions': 0,
})
dependencies = {
    'PaperBulkArithmetic.ConstantRun': [],
    'RunAncestry.carry_pred': [],
    'PaperBandBudgets.Band': ['PaperBulkArithmetic.ConstantRun'],
    'PaperBandBudgets.kappa': [],
    'PaperBandBudgets.runDigit': ['PaperBandBudgets.kappa'],
    'PaperBandBudgets.runDefect': ['PaperBandBudgets.kappa'],
    'PaperBandBudgets.run_arithmetic': ['PaperBandBudgets.kappa','PaperBandBudgets.runDigit','PaperBandBudgets.runDefect'],
    'PaperBandBudgets.run_nine_arithmetic': ['PaperBandBudgets.kappa','PaperBandBudgets.runDigit','PaperBandBudgets.runDefect'],
    'PaperBandBudgets.band_mirror': ['PaperBandBudgets.Band'],
    'PaperBandBudgets.band_carry': ['PaperBandBudgets.Band','PaperBandBudgets.kappa','PaperBandBudgets.run_arithmetic','RunAncestry.carry_pred'],
    'PaperBandBudgets.band_output': ['PaperBandBudgets.Band','PaperBandBudgets.runDigit','PaperBandBudgets.runDefect','PaperBandBudgets.run_arithmetic','PaperBandBudgets.band_carry'],
    'PaperBandBudgets.reflected_run_no_overflow': ['PaperBandBudgets.Band','PaperBandBudgets.runDigit','PaperBandBudgets.runDefect','PaperBandBudgets.band_mirror','PaperBandBudgets.band_output'],
    'PaperBandBudgets.nine_run_no_overflow': ['PaperBandBudgets.Band','PaperBandBudgets.run_nine_arithmetic','PaperBandBudgets.reflected_run_no_overflow'],
}
save_json('EXACT_DECLARATION_EXTRACTION.json', {
    'schema': 1, 'status': 'EXACT_EXISTING_SOURCE_REUSE_NOT_NEW_MATHEMATICS',
    'repository': 'taco-jpg/p196-algorithm', 'source_snapshot': '5b869c5143fae1b5e1d7d4c917d76d04512258d9',
    'frozen_consumer_source': '736b1f1146b11e850cb40f11b62a03b7db05dd5d',
    'frozen_consumer_readback': '0f644751fbde34e0a1e2472029e44c9b52a499ee',
    'carrier_module': MODULE, 'carrier_source': fp(carrier), 'carrier_audit': fp(audit),
    'declarations': extracted, 'exact_declaration_count': len(extracted),
    'retained_dependency_edges': dependencies,
    'external_names_from_existing_foundation': ['Admissible','carry','carry_bounded','output','nextColumns','columnSum','reflected','extended'],
    'other_external_names': 'Core/Std Nat, Int, equality and arithmetic tactics imported transitively by the existing Foundation module.',
    'selected_public_interface': publics,
    'omitted_repository_declarations_are_not_claimed_exported': True,
    'copied_proof_bodies_changed': 0, 'interface_audit_theorems': 4,
    'new_mathematical_claims': 0, 'accepted_parent_stage_reruns': 0, 'native_executions': 0,
})
save_json('CONSUMER_IMPORT_DELTA.json', {
    'schema': 1, 'status': 'DISABLED_SOURCE_ADAPTATION_UNCOMPILED',
    'old': fp(consumer), 'new': fp(adapted), 'audit_before_and_after': fp(consumer_audit),
    'operations': [{'occurrences': 1, 'old': before, 'new': after}],
    'whole_unique_inverse': True, 'all_declarations_types_proofs_and_queries_unchanged': True,
    'same_51_arguments_and_whole_parent_conclusion': True,
    'current_736b_files_unchanged': True,
    'activation': False, 'native_authority': None, 'new_object': None,
    'required_next_gate': 'Independent source/import review, exact carrier admission and separately authorized bounded consumer validation.',
})
save_json('LOOKUP_SCOPE_AND_LIMITS.json', {
    'schema': 1,
    'local_object_search': {'roots': ['/workspace/scratch','/home/agent'], 'include_hidden': True,
                            'filenames': ['Runs.olean','IncomingCarry.olean'], 'matches': []},
    'saved_report_search': {'root': '/workspace/scratch/b18db2e8ff6b/repo/research/checkpoints',
                            'matching_json_documents': 33, 'explicit_selected_or_replayed_PaperBandBudgets_Runs': [],
                            'qualification': 'Global source hash membership is not evidence of selected build/replay or a retained object.'},
    'representative_saved_report': {'path': 'research/checkpoints/494839-fourth53-accepted-intake/verification.json',
                                   'source_commit': 'ea260a2412f0c3f4a9020ee1436dffc15879547c',
                                   'foundation_source_sha256': fp(foundation)['sha256'],
                                   'runs_source_sha256': fp(sources['P196.PaperBandBudgets.Runs'])['sha256'],
                                   'selected_modules': 2, 'Runs_selected_or_replayed': False},
    'global_nonexistence_claim': False, 'original_provider_requests': 0,
    'proposed_recovery': 'Exact 13-declaration source extraction under a distinct module; preserve fully qualified public names and import only the already admitted canonical Foundation object.',
    'qualification': 'No accepted compatible run-supplier binary was recovered in this bounded search. The proposed carrier has no native admission.',
})
save_json('SCOPE.json', {
    'schema': 1, 'status': 'SOURCE_ONLY_IMPORT_ADAPTATION_PROPOSAL',
    'new_mathematical_result_claimed_for_copied_supplier': False,
    'foundation_or_old_native_replayed': False, 'native_executions': 0,
    'new_native_authority': None, 'new_resource_allowance': False,
    'source_736b_and_readback_0f644_remain_immutable': True,
    'original153_consumed_seconds': '1177.128410577997596',
    'original153_residual_seconds': '22.871589422002404',
    'P196': 'UNDECIDED',
})
save('README.md', '''# Exact existing neutral-run supplier adaptation

This is a disabled source proposal. Thirteen existing declarations are copied byte-for-byte from three pinned repository files; no theorem is re-proved or claimed as new work. The selected public band/mirror/neutral-output interfaces retain their original fully qualified names and complete statements. A separate literal audit is included.

The consumer changes exactly one import line. Its entire actual51 telescope, old parent, new restrictions, proof bodies, queries, and full literal audit remain unchanged. The original 736b packet stays immutable.

The existing finite61 map contains the canonical P196.Foundations.LychrelDigitSums object, 13,922,984 bytes with SHA a36f2faf. Its complete source matches the pinned repository source and saved accepted source. The proposal imports this exact module; no second Foundation definition or object is copied into the carrier.

The bounded local lookup did not recover an accepted Runs object. Existing global source manifests do not establish selected module replay. This carrier and the adapted consumer remain uncompiled; no native authority or new resource allowance is supplied.
''')
save('BUILD_ADAPTATION.py', Path(__file__).read_text())
print(json.dumps({'carrier': fp(carrier), 'audit': fp(audit), 'declarations': len(extracted),
                  'adapted_consumer': fp(adapted), 'consumer_audit_unchanged': fp(consumer_audit)}))
