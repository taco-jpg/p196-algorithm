from pathlib import Path
import json, re, sys, difflib

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/root_cp281_bounded_peer'
P = D / 'packet'
P.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(R / 'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin, parse

checks = []
def ck(name, value):
    checks.append({'name': name, 'pass': bool(value)})
    assert value, name

def save(name, value):
    text = value if isinstance(value, str) else json.dumps(value, ensure_ascii=False, indent=2) + '\n'
    path = P / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return pin(text)

def records(text, module, path, wanted=None):
    _, data = parse(text, module, path, wanted)
    for item in data:
        full = item['full']
        if '\nset_option ' in full:
            full = full.split('\nset_option ', 1)[0].rstrip()
            item['full'] = full
            item['span']['char_end'] = item['span']['char_start'] + len(full)
            item['span']['byte_end'] = item['span']['byte_start'] + len(full.encode())
            item['body'] = full[len(item['type']) + len(item['separator']):]
            for key in ('full', 'type', 'body'):
                item[key + '_pin'] = pin(item[key])
        if item['name'] == 'norm':
            split = full.index('\n  |')
            item['type'], item['separator'], item['body'] = full[:split], '\n', full[split+1:]
            for key in ('full', 'type', 'body'):
                item[key + '_pin'] = pin(item[key])
        ck(module + ':' + item['name'] + ':full span', text[item['span']['char_start']:item['span']['char_end']] == full)
        ck(module + ':' + item['name'] + ':reconstruction', item['type'] + item['separator'] + item['body'] == full)
        ck(module + ':' + item['name'] + ':pin', item['source'] == pin(text))
    return data

root = R / 'root_pending/checkpoint281/source/P196/W20ScalarT240'
subjects = []
for name, expected in [('Terminal29FourthAlgebra', 'add9e0329c9db395e31f667f50ec8982412d108f'), ('Terminal29FourthActual', 'f0ab614594419bf7a1086b4367c46b50835d507d')]:
    path = root / (name + '.lean')
    text = path.read_text()
    ck(name + ':source pin', pin(text)['git_blob'] == expected)
    own = records(text, 'P196.W20ScalarT240.' + name, str(path))
    prints = re.findall(r'^#print axioms (.+)$', text, re.M)
    subjects.append({'module': 'P196.W20ScalarT240.' + name, 'path': str(path), 'pin': pin(text), 'whole_source': text, 'own': own,
                     'imports': re.findall(r'^import (.+)$', text, re.M), 'options': re.findall(r'^set_option (.+)$', text, re.M), 'prints': prints})
    ck(name + ':no proof bypass', not re.search(r'\bsorry\b|\badmit\b|^axiom\b|native_decide', text, re.M))

specs = [
 ('Terminal33TripleFutureAlgebra', 'root_pending/checkpoint280/source/P196/W20ScalarT240/Terminal33TripleFutureAlgebra.lean', ['ThirdCover', 'TailProfile', 'Profile']),
 ('Terminal33TripleFutureActual', 'root_pending/checkpoint280/source/P196/W20ScalarT240/Terminal33TripleFutureActual.lean', ['ActualProfile', 'caps_phase33_triple_profile']),
 ('Terminal25TenFullActual', 'root_pending/checkpoint280/source/P196/W20ScalarT240/Terminal25TenFullActual.lean', ['caps_phase29_two_prefixes']),
 ('Terminal25WidthBoundary', 'root_pending/checkpoint279/source/P196/W20ScalarT240/Terminal25WidthBoundary.lean', ['caps_width_four']),
 ('Terminal29TripleFutureActual', 'semantic_pending/phase29_triple/source/P196/W20ScalarT240/Terminal29TripleFutureActual.lean', ['caps_phase31_cut3_one']),
 ('MovingColumnTrap', 'semantic_pending/return_seven_tail_trap/source/P196/W20ScalarT240/MovingColumnTrap.lean', ['moving_no_trap']),
 ('ActualPrefixForward', 'runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt', ['caps_forward_prefix']),
 ('ColumnNormalization', 'runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt', ['lowCarryAt', 'highCarryAt', 'highDigitAt', 'edge_ports', 'highCarryAt_eq', 'highDigitAt_eq']),
 ('Terminal76BoundaryAlgebra', 'runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt', ['step']),
 ('Spec', 'runtime_pending/high17_sixth/packet/reference/P196/W20ScalarT240/Spec.lean.txt', ['norm', 'capsB', 'edgeB', 'leftLow', 'scalarCarry'])
]
whole, called = [], []
for name, relative, wanted in specs:
    path = R / relative
    text = path.read_text()
    module = 'P196.W20ScalarT240.' + name
    whole.append({'module': module, 'path': str(path), 'pin': pin(text), 'source_text': text, 'scope': 'retained called supplier; no recompile or finite query'})
    called.extend(records(text, module, str(path), wanted))

algebra, actual = [s['whole_source'] for s in subjects]
ck('literal four suffix phases and crop depths', all(t in actual for t in ['29 (by decide) 4 (by decide) hw 4', '30 (by decide) 4 (by decide) hw 4', '31 (by decide) 4 (by decide) hw 4', '32 (by decide) 4 (by decide) hw 3']))
ck('width derived from accepted global supplier', 'have hw := Terminal25WidthBoundary.caps_width_four width rows hc' in actual)
ck('exact actual phase31 gate', 'Terminal29TripleFuture.caps_phase31_cut3_one width rows hc base hb' in actual and 'ccut.symm (take_value _ _ 4 3' in actual)
ck('same actual phase33 witness joins', all(t in actual for t in ['rw [←val33,←s.xval]', 'exact s.reduced.1', '_ _ _ s.reduced.2.2 badz', 'exact s.acut.symm.trans one']))
ck('moving32 actual predecessor and destination', all(t in actual for t in ['edgeB width ((base+32)-1) (rows.getD (base+31) [])', 'edgeB width (base+32) (rows.getD (base+32) [])', '(rows.getD (base+33) [])=true']))
ck('moving32 retains scalar endpoint and depth3', '(scalarCarry ((base+32+1)%240)) (4-1)=1' in actual)
ck('moving32 positive cut and equality width included', '4 (by decide) hw lo cut32 nextCut prevB' in actual)
ck('previous digit from same row/cut', 'rw [value32,cut32]' in actual)
ck('actual coalescence uses same witness fields', '(p.dcut.symm.trans d1) (p.bad_next typed)' in actual)
ck('forbidden cases exact', 'u=1 ∧ ((v=0 ∧ z=14) ∨ (v=1 ∧ z=16))' in algebra)
ck('arithmetic profile preserves both correlations', 'u=i ∧ v=(x+a)/10' in algebra)
ck('kernel certificates retained', algebra.count('decide +kernel') == 2)

def native(label, directory, text, expected_prints):
    directory = R / directory
    receipt_text = (directory / 'RECEIPT.json').read_text()
    receipt = json.loads(receipt_text)
    out, err = (directory / 'STDOUT.txt').read_text(), (directory / 'STDERR.txt').read_text()
    ck(label + ':source receipt', receipt['source_git_blob'] == pin(text)['git_blob'] and receipt['source_sha256'] == pin(text)['sha256'] and receipt['source_bytes'] == pin(text)['bytes'])
    ck(label + ':sole successful original', receipt['status'] == 'PASS' and receipt['exit_code'] == 0 and receipt['original_invocations'] == 1)
    ck(label + ':stdout identity', pin(out)['sha256'] == receipt['stdout_sha256'])
    ck(label + ':stderr identity', pin(err)['sha256'] == receipt['stderr_sha256'] and err == '')
    ck(label + ':clean audits', len(re.findall(r'^\x27.*?\x27 (?:depends on axioms:|does not depend on any axioms)', out, re.M)) == expected_prints and not re.search(r'sorryAx|Lean\.ofReduceBool|error:', out))
    obj = Path(receipt['object']).read_bytes()
    ck(label + ':raw original identity', len(obj) == receipt['object_bytes'] and pin(obj)['sha256'] == receipt['object_sha256'])
    save('native/' + label + '/RECEIPT.json', receipt_text)
    save('native/' + label + '/STDOUT.txt', out)
    save('native/' + label + '/STDERR.txt', err)
    return {'receipt': pin(receipt_text), 'stdout': pin(out), 'stderr': pin(err), 'object': pin(obj), 'original_path': str(directory), 'status': 'PASS', 'elapsed_seconds': receipt['elapsed_seconds'], 'exact_audits': expected_prints, 'reviewer_invocations': 0}

native29 = [native('fourth29_algebra', 'root_pending/checkpoint281/native/phase29_fourth_algebra_first', algebra, 2),
            native('fourth29_actual', 'root_pending/checkpoint281/native/phase29_fourth_actual_first', actual, 4)]
api29 = save('ROOT29_COMPLETE_API.json', {'schema': 'P196_BOUNDED_INDEPENDENT_API_V1', 'subjects': subjects, 'called': called, 'whole_sources': whole, 'qualification': 'Exact new source and called-interface review; retained accepted supplier proofs were not rerun.'})
review29 = save('ROOT29_REVIEW.json', {
 'status': 'INDEPENDENT_SOURCE_AND_SAME_ROW_REVIEW_CLOSED_NO_AMENDMENT', 'subjects': [s['pin'] for s in subjects], 'api': api29, 'native': native29,
 'findings': [
  'All four public actual endpoints retain only the original caps/rows/base caller, except the intentionally generic phase32 obstruction which explicitly takes its literal prefix and two true cuts. Width four is derived internally from the accepted global width supplier.',
  'The phase29 coefficient x is the actual fourth coefficient, bounded using the same actual edge. Four distinct Fin2 suffix witnesses bind actual phases29/30/31/32 at cut4; crop depths are4/4/4/3. No periodic identification of different unknown rows is used.',
  'The finite gate receives actual phase31 cut3=1 via the accepted triple supplier and the recurrence at index3. The source and next cut belong to that same phase31 row.',
  'The phase33 pair, third cover, source cut3 and later phase35 cut2 all come from a single accepted actual phase33 witness. The join does not choose compatible branches from unrelated rows.',
  'Bad33 is exactly (H33cut2,H35cut2,Q33third)=(1,0,14) or(1,1,16). The accepted TailProfile fixes actual H33cut3=1 for either arm; the pure proof projects the same suffix variable.',
  'The new finite Profile retains u=i and v=(x+a)/10, and under Bad33 produces actual H32cut4=1 and Q32[18,1,4+2*v,9]. Both relations are preserved in ActualProfile.',
  'The moving32 contradiction uses SAME edges31->32 and32->33. At positive cut4<=width its tuple is lowB0/highB1/highC(index3)1/previousHighDigit0, with the destination scalar exactly scalarCarry((t+1)%240). The final-width case is covered by the accepted trap.',
  'The coefficient identity Q29third=12+actualH33cut2 is a projection of the same ActualProfile. No caller gate, fixed suffix choice, extra Selection premise or whole-Run assumption is added.',
  'Both original native receipts, all six clean audits and both raw object identities were matched read-only. No source change, compiler invocation or numerical query was performed in this review.'
 ], 'concrete_defects': [], 'reviewer_native_calls': 0, 'reviewer_query_calls': 0})

prior = json.loads((R / 'semantic_pending/frontier_low_six_nine_peer/packet/COMPLETE_API.json').read_text())
old_record = next(w for w in prior['whole_sources'] if w['module'].endswith('.Terminal13LowTwoSixSixthActual'))
old = old_record['source_text']
context_path = R / 'frontier_pending/phase13_low_two_six_sixth/context_repair/source/P196/W20ScalarT240/Terminal13LowTwoSixSixthActual.lean'
current_path = R / 'frontier_pending/phase13_low_two_six_sixth/structural_cover_repair/source/P196/W20ScalarT240/Terminal13LowTwoSixSixthActual.lean'
context, current = context_path.read_text(), current_path.read_text()
ck('low13 original exact', pin(old)['git_blob'] == '042c37f2143574ebf53723564b773d06ef1c93a2')
ck('low13 failed context exact', pin(context)['git_blob'] == '5a09b6851165ad73ca59fbd39990372cda4dcd27')
ck('low13 accepted structural exact', pin(current)['git_blob'] == 'fc50e2b5080826c9ad1f8b80e544fa3908b042d2')
module = 'P196.W20ScalarT240.Terminal13LowTwoSixSixthActual'
olds = records(old, module, old_record['path'])
contexts = records(context, module, str(context_path))
currents = records(current, module, str(current_path))
by_old, by_context, by_current = [{r['name']: r for r in rs} for rs in (olds, contexts, currents)]
changed_context = []
for name, rec in by_old.items():
    ck('low13:' + name + ':old type exact', rec['type'] == by_current[name]['type'])
    if rec['full'] != by_context[name]['full']:
        changed_context.append(name)
for name, rec in by_context.items():
    ck('low13:' + name + ':current type exact', rec['type'] == by_current[name]['type'])
    if name != 'cover_remove_nine':
        ck('low13:' + name + ':other block exact', rec['full'] == by_current[name]['full'])
before, after = by_context['cover_remove_nine']['full'], by_current['cover_remove_nine']['full']
ck('low13 exact one-function forward inverse', context.count(before) == 1 and context.replace(before, after, 1) == current)
ck('low13 exact one-function backward inverse', current.count(after) == 1 and current.replace(after, before, 1) == context)
for pattern in [r'^import .+$', r'^set_option .+$', r'^#print axioms .+$']:
    ck('low13 controls exact:' + pattern, re.findall(pattern, old, re.M) == re.findall(pattern, current, re.M))
ck('low13 structural removal only forbidden arm', all(t in after for t in ['rcases h with ⟨hj,low⟩ | ⟨hj,high⟩', 'rcases high with bad | rest', 'False.elim (hne bad.1)', 'Or.inr ⟨hj,rest⟩']))
ck('low13 accepted source no bypass', not re.search(r'\bsorry\b|\badmit\b|^axiom\b|native_decide', current, re.M))
native_low = native('low13_structural', 'root_pending/checkpoint281/native/low_two_six_structural_first', current, 3)
inv = save('LOW13_STRUCTURAL_INVERSE.json', {'old': pin(context), 'new': pin(current), 'changed_declaration': 'cover_remove_nine', 'before': before, 'after': after, 'forward_inverse_exact': True, 'backward_inverse_exact': True, 'unified_diff': ''.join(difflib.unified_diff(context.splitlines(True), current.splitlines(True), fromfile=str(context_path), tofile=str(current_path)))})
low_api = save('LOW13_CURRENT_API.json', {'module': module, 'source': pin(current), 'source_text': current, 'own': currents, 'historical_042c': pin(old), 'failed_context_5a09': pin(context), 'context_changed_blocks': changed_context, 'context_added_helpers': sorted(set(by_context)-set(by_old)), 'called_api_reused': '314a65c5de4c07a053b74c71af260a1c4ea00f48', 'native': native_low})
review_low = save('LOW13_REVIEW.json', {
 'status': 'INDEPENDENT_CONTEXT_AND_STRUCTURAL_REPAIR_ADDENDUM_CLOSED_NO_AMENDMENT', 'subject': pin(current), 'api': low_api, 'inverse': inv, 'native': native_low,
 'prior_independent_review': {'handoff': '33719bb84e6beb9040a926b96516437d0a3a01a8', 'index': '314a65c5de4c07a053b74c71af260a1c4ea00f48', 'review': 'c9d1021f2ceef044f70fe0abf00e60bb7ba9bac7'},
 'findings': [
  'All14 original declaration types, imports/options and three audits remain exact. The context repair adds scalar-only helpers and preserves the existing actual source/row/carry contracts.',
  'The actual sixth-profile retains independent H13/H14/H15/H16 cut6 and H17 cut5 witnesses. Its three quotient gates are derived from the corresponding SAME actual rows and adjacent cuts.',
  'The width-six contradiction uses the same Q13 normalized prefix and scalar exit. The wider contradiction uses the three SAME next coefficients of Q13/Q14/Q15 and the accepted high-dead-end column theorem; it adds no physical width hypothesis to the original caller.',
  'The final accepted successor changes only cover_remove_nine. The j=0 disjunct is copied unchanged; in the j=1 disjunct the leading x=9 arm contradicts hne, and the exact remaining disjunction becomes RefinedSixthCover. It performs no enumeration and preserves all correlations.',
  'The earlier042c and5a09 exit-minus-nine records remain failed, without unmeasured cause attribution. The journal diagnostic is distinct. Only fc50e2 is credited with the matching accepted46.54856-second original, three clean audits and raw identity.',
  'No mathematical or caller defect was found. This addendum does not repeat the earlier full supplier review and performs zero compiler calls or numerical queries.'
 ], 'concrete_defects': [], 'reviewer_native_calls': 0, 'reviewer_query_calls': 0})

append_path = R / 'semantic_pending/phase21_seven_eight/append_repair/source/P196/W20ScalarT240/Terminal21SevenEightActual.lean'
append = append_path.read_text()
ck('own append exact accepted successor', pin(append)['git_blob'] == 'c6dbfb0c95400e4127b9ac35c2451befdc20c2d9')
append_native = native('own_append_adoption', 'root_pending/checkpoint281/native/phase21_seven_eight_append_first', append, 3)
append_binding = save('OWN_APPEND_NATIVE_BINDING.json', {'source': pin(append), 'native': append_native, 'author_packet_index': '50d32d1687b19b28d7d3ac492f35af52199f86a7', 'original_failed_source': '02dcdddb12ff6eab59dc7bc2d873936ed2bbb9f4', 'accepted_pure_reused': '3c1879148447ceb2096fce02e42751b95105ebde', 'qualification': 'Additive author adoption binding, separate from the independent Root29 and Frontier low13 reviews. Original failure remains rejected; no replay.'})
save('COMPARISON.json', {'passed': len(checks), 'failed': 0, 'checks': checks})
save('CHECKER.py', Path(__file__).read_text())
save('BINDING_HELPERS.py', (R / 'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files = {str(p.relative_to(P)): pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json', 'HANDOFF.json']}
index = save('INDEX.json', {'schema': 'P196_BOUNDED_PEER_INDEX_V1', 'files': files})
handoff = save('HANDOFF.json', {'status': 'TWO_BOUNDED_INDEPENDENT_PEERS_CLOSED_WITH_SEPARATE_AUTHOR_ADOPTION', 'root29_review': review29, 'low13_review': review_low, 'own_append_binding': append_binding, 'index': index, 'checks': {'passed': len(checks), 'failed': 0}, 'files': len(files)+2, 'new_source_edits': 0, 'reviewer_native_calls': 0, 'reviewer_query_calls': 0})
print(json.dumps({'handoff': handoff, 'index': index, 'root29_review': review29, 'low13_review': review_low, 'checks': len(checks), 'files': len(files)+2}, ensure_ascii=False))
