from pathlib import Path
import hashlib, json, re

BASE = Path(__file__).resolve().parent
INPUT = json.loads((BASE / 'REVIEW_INPUTS.json').read_text())
RECORDS = []

def fp(text):
    b = text.encode()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'mode': '100644'}

def check(name, ok, detail=None):
    item = {'name': name, 'pass': bool(ok)}
    if detail is not None: item['detail'] = detail
    RECORDS.append(item)

def norm(text): return ' '.join(text.split())

def split_type(text):
    depth = 0
    for i, c in enumerate(text):
        if c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        elif c == ':' and depth == 0: return text[:i].strip(), text[i+1:].strip()
    raise ValueError('No outer type separator')

def decl(text, name):
    hits = list(re.finditer(r'^(?:private )?theorem ' + re.escape(name) + r'\b', text, re.M))
    if len(hits) != 1: raise ValueError(('declaration multiplicity', name, len(hits)))
    start, after = hits[0].start(), hits[0].end()
    endmark = re.search(r'^(?:private theorem |theorem |#print axioms |end )', text[after:], re.M)
    end = after + endmark.start() if endmark else len(text)
    typ, proof = text[after:end].strip().split(':=', 1)
    return text[start:end].strip(), *split_type(typ.strip()), proof.strip()

def params(header):
    answer, depth, start = [], 0, None
    for i, c in enumerate(header):
        if c == '(':
            if depth == 0: start = i + 1
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0:
                names, typ = header[start:i].split(':', 1)
                answer.extend({'name': n, 'type': norm(typ)} for n in names.split())
    if depth: raise ValueError('Unbalanced header')
    return answer

def strip(text):
    text = text.strip()
    while text.startswith('(') and text.endswith(')'):
        depth, end = 0, None
        for i, c in enumerate(text):
            depth += c == '('; depth -= c == ')'
            if depth == 0: end = i; break
        if end != len(text)-1: break
        text = text[1:-1].strip()
    return text

def split(text, symbol):
    text = strip(text)
    out, depth, start = [], 0, 0
    for i, c in enumerate(text):
        if c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        elif c == symbol and depth == 0: out.append(text[start:i].strip()); start = i+1
    return out + [text[start:].strip()]

def last_example(text):
    hits = list(re.finditer(r'^example\b', text, re.M))
    typ, proof = text[hits[-1].end():].split(':=', 1)
    return *split_type(typ.strip()), proof

def run():
    files, prior = INPUT['source_files'], INPUT['parent_files']
    source, audit = files['LowerNineReflectedZeroExclusion.lean'], files['LowerNineReflectedZeroExclusionAudit.lean']
    draft, meta = files['LowerNineGenericDraft.lean'], json.loads(files['SOURCE_CONSTRUCTION.json'])
    parent, paudit = prior['source/UpperTenLowerNineSuccessor.lean'], prior['source/UpperTenLowerNineSuccessorAudit.lean']
    ps, pr = json.loads(prior['CHECKED_COMPONENT.json']), json.loads(prior['LEAN_VERIFICATION.json'])
    auth = INPUT['source_authentication']
    rows = {r['path']: r for r in auth['actual_packet_tree']['tree'] if r['type'] == 'blob'}
    check('candidate.commit', INPUT['source_candidate']['commit'] == '3d81569cc4230b6222d262c4f355fbb7cf22c4c2')
    check('candidate.root', INPUT['source_candidate']['root'] == 'research/checkpoints/f86-lower-nine-reflected-zero-source165')
    check('candidate.raw_tree', auth['raw_commit']['tree']['sha'] == INPUT['source_candidate']['tree'])
    check('candidate.raw_parent', [p['sha'] for p in auth['raw_commit']['parents']] == ['e59adb3b486d6d0c71d40a537643394e834f7061'])
    check('candidate.exact_five_additions', auth['exact_additions'] == len(rows) == len(files) == 5 and not auth['actual_packet_tree']['truncated'])
    for path, body in files.items():
        b, r = fp(body), rows[path]
        check('whole.' + path, r['sha'] == b['git_blob_sha1'] and r['size'] == b['bytes'] and r['mode'] == b['mode'], b)
    for level in auth['path_spine']: check('outside.' + level['path'], level['outside_entries_equal'])
    check('metadata.source', meta['source'] == fp(source))
    check('metadata.audit', meta['audit'] == fp(audit))
    check('metadata.source_only', meta['status'] == 'SOURCE_ONLY_UNCOMPILED' and meta['native_executions'] == 0)
    check('metadata.no_new_premises', meta['new_caller_premises'] == 0)
    check('parent.identity', meta['parent_checked'] == INPUT['parent_candidate']['commit'] == '39098c5f440c4258a8d8d4550306384fbd0ecf0b')
    check('parent.readback_identity', meta['parent_readback'] == INPUT['parent_readback_raw']['sha'] == 'e59adb3b486d6d0c71d40a537643394e834f7061')
    check('parent.readback_raw_parent', [p['sha'] for p in INPUT['parent_readback_raw']['parents']] == [meta['parent_checked']])
    handoff = json.loads(INPUT['parent_readback']['FINAL_HANDOFF.json'])
    check('parent.handoff', handoff['commit'] == meta['parent_checked'] and handoff['closed_session'] == 92032)
    check('parent.object', handoff['object'] == ps['object'] == pr['generated_objects']['UpperTenLowerNineSuccessor'])
    for label, text in [('source', parent), ('audit', paudit)]: check('parent.whole_' + label, fp(text) == ps['source_files'][label]['binding'] == pr['sources'][label]['binding'])
    check('parent.saved_three_pass', ps['status'] == pr['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
    check('parent.stage_names', [s['stage'] for s in pr['stages']] == ['compile', 'official_replay', 'literal_audit'])
    for s in pr['stages']: check('parent.saved_stage.' + s['stage'], s['returncode'] == 0 and not s['timed_out'] and s['object'] == handoff['object'])
    check('parent.not_pool_admission', handoff['canonical_pool_admission'] is False and ps['canonical_pool_admission'] is False)
    check('parent.prior_failure_preserved', ps['prior_timeout_and_diagnostic_preserved'] is True and ps['original_timeout_cause'] == 'UNESTABLISHED')
    names = ['same_lower_nine_reflected_carry_one', 'same_lower_nine_next_eighteen_impossible']
    actual = 'same_u26_nine_one_fourteen_lower_nine_eighteen_excluded'
    oldname = 'same_u26_nine_one_fourteen_upper_ten_lower_nine_successor'
    check('source.declarations', re.findall(r'^(?:private )?theorem (\w+)', source, re.M) == ['reflected_step'] + names + [actual])
    check('source.one_checked_import', re.findall(r'^import (.+)$', source, re.M) == ['UpperTenLowerNineSuccessor'])
    check('source.no_placeholder_or_new_axiom', not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', source))
    check('source.no_extra_tactic_import', 'import Mathlib' not in source and 'by_contra' not in source)
    check('audit.declarations', re.findall(r'^theorem (\w+)', audit, re.M) == ['literal_' + n for n in names + [actual]])
    check('audit.one_selected_import', re.findall(r'^import (.+)$', audit, re.M) == ['LowerNineReflectedZeroExclusion'])
    check('audit.no_placeholder_or_new_axiom', not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', audit))
    for n in ['reflected_step'] + names: check('draft.copy.' + n, decl(source, n)[0] == decl(draft, n)[0])
    mapping = {'row_high': 'reflected_step', 'X': 'P', 'N': 'W', 'i': 'k', 'hX': 'hP', 'hi': 'hk', 'hind': 'index'}
    oldrow = decl(parent, 'row_high')[0]
    translated = re.sub(r'\b(?:' + '|'.join(mapping) + r')\b', lambda m: mapping[m.group()], oldrow)
    check('reflected_step.alpha_exact_checked_helper', norm(translated) == norm(decl(source, 'reflected_step')[0]))
    successor = decl(parent, 'same_lower_nine_low_zero_successor')
    successor_params = params(successor[1])
    interfaces = {}
    for n in names:
        d, a = decl(source, n), decl(audit, 'literal_' + n)
        pp, aa = params(d[1]), params(a[1])
        check('generic.count.' + n, len(pp) == len(aa) == 20)
        for p, priorp, ap in zip(pp, successor_params, aa):
            check('generic.supplier_binder.' + n + '.' + p['name'], p == priorp)
            expected = p if p['name'] != 'hLower' else {'name': 'hLower', 'type': '(A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0)'}
            check('generic.literal_binder.' + n + '.' + p['name'], ap == expected)
        check('generic.literal_goal.' + n, d[2] == a[2])
        args = ' '.join(p['name'] for p in pp)
        check('generic.literal_application.' + n, norm(a[3]) == norm('by simpa only [LowerMismatch] using (' + n + ' ' + args + ')'))
        interfaces[n] = {'parameters': pp, 'header': d[1], 'conclusion': d[2], 'literal_header': a[1], 'literal_conclusion': a[2]}
    check('generic.reflected_goal', decl(source, names[0])[2] == 'carry P (W - i) = 1')
    check('generic.exclusion_goal', decl(source, names[1])[2] == 'U (i + 1) ≠ 18')
    descent = decl(source, names[0])[3]
    steps = {
        'measure': '∀ n, ∀ k, V - k = n → k < V →',
        'strong_recursion': 'induction n using Nat.strongRecOn with',
        'same_state': 'P k = 9 → carry P (k + 1) = 0 → LowerMismatch A V k →',
        'zero_state': 'carry P (W - k) = 0 → False',
        'reflected_equation': 'have high := reflected_step P W k hP (by omega)',
        'current_nine_zero': 'rw [backZero,pNine] at high',
        'next_zero_derived': 'have nextBackZero : carry P (W - (k + 1)) = 0 := by omega',
        'same_successor_call': 'same_lower_nine_low_zero_successor A P U V W L k hA hP hWV hLW hk hA0 hGrowA hGrowP hAP hPU pNine lowZero lower',
        'three_cases': 'rcases next with terminal | matched | continuing',
        'terminal_contradiction': 'obtain ⟨_terminal,_pTen,_uZero,backOne,_lowOne⟩ := terminal omega',
        'matched_contradiction': 'obtain ⟨_room,_base,_bound,_matched,_pBase,_uBase,backOne,_lowOne,_inner,_word⟩ := matched omega',
        'continuing_state': 'obtain ⟨room,nextLower,nextNine,_values,nextLow,_nextA⟩ := continuing',
        'strict_decrease': 'have smaller : V - (k + 1) < n := by omega',
        'recursive_call': 'exact ih (V - (k + 1)) smaller (k + 1) rfl room nextNine (by simpa only [Nat.add_assoc] using nextLow) nextLower nextBackZero',
        'bit_bound': 'have bit := carry_bounded P W hP.2.2.1 (W-i) (Nat.sub_le _ _)',
        'initial_instance': 'exact False.elim (impossible (V-i) i rfl hi hCurrent hLow hLower zero)'}
    for label, fragment in steps.items(): check('descent.' + label, norm(fragment) in norm(descent))
    exclusion = decl(source, names[1])[3]
    check('exclusion.same_successor', norm('same_lower_nine_low_zero_successor A P U V W L i hA hP hWV hLW hi hA0 hGrowA hGrowP hAP hPU hCurrent hLow hLower') in norm(exclusion))
    check('exclusion.interior_descent_at_next', norm('same_lower_nine_reflected_carry_one A P U V W L (i+1) hA hP hWV hLW room hA0 hGrowA hGrowP hAP hPU nextNine (by simpa only [Nat.add_assoc] using nextLow) nextLower') in norm(exclusion))
    check('exclusion.both_value_cases', 'rcases values with ⟨uNine,_back⟩ | ⟨_uEighteen,backZero⟩ <;> omega' in exclusion)
    old, cur, lit = decl(parent, oldname), decl(source, actual), decl(audit, 'literal_' + actual)
    ph, pc, pb = last_example(paudit)
    pp, cp, ap = params(old[1]), params(cur[1]), params(lit[1])
    check('actual.count51', len(pp) == len(cp) == len(ap) == 51)
    check('actual.source_header_exact', cur[1] == old[1])
    check('actual.literal_header_exact', lit[1] == ph)
    for before, after, audited in zip(pp, cp, ap):
        check('actual.source_binder.' + before['name'], before == after)
        check('actual.literal_binder.' + before['name'], before == audited)
    guard = 'P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →\n      LowerMismatch A V 36 → LowerMismatch A V 37 → U 38 ≠ 18'
    expanded = guard.replace('LowerMismatch A V 36', '(A 36 = 9 ∧ carry A (36 + 1) = 1 ∧ carry A (V - 36) = 0)').replace('LowerMismatch A V 37', '(A 37 = 9 ∧ carry A (37 + 1) = 1 ∧ carry A (V - 37) = 0)')
    check('actual.entire_source_parent_retained', cur[2] == '(' + old[2] + ') ∧\n    (' + guard + ')')
    check('actual.entire_expanded_literal_parent_retained', lit[2] == '(' + pc + ') ∧\n    (' + expanded + ')')
    check('actual.source_parent_fingerprint', fp(old[2]) == meta['parent_conclusion'])
    check('actual.literal_parent_fingerprint', fp(pc) == meta['expanded_parent_conclusion'])
    check('actual.seven_conclusion_guards', len(split(guard, '→')) == 8)
    check('actual.guards_not_binders', not any(p['name'] in ['lower36', 'lower37', 'pTen', 'qEleven', 'uSixteen', 'qTen', 'zero'] for p in cp))
    args = ' '.join(p['name'] for p in cp)
    check('actual.complete_parent_application51', 'P196.Research.UpperTenLowerNineSuccessor.' + oldname + ' ' + args in cur[3])
    check('actual.parent_retained_before_guard_intro', cur[3].index('refine ⟨previous,?_⟩') < cur[3].index('intro pTen qEleven uSixteen qTen zero lower36 lower37 eighteen'))
    check('actual.same_witness_generic_at38', norm('same_lower_nine_reflected_carry_one A P U V W L 38 hA hP hWV hLW room38 hA0 hGrowA hGrowP hAP hPU pNine low39 lower38') in norm(cur[3]))
    check('actual.width_from_parent', 'have room38 : 38 < V := current.1' in cur[3])
    check('actual.inherited_disjunction_exhausted', 'rcases alternatives with matched | continuing' in cur[3])
    check('actual.no_witness_resampling', not re.search(r'\b(?:choose|Classical.choose)\b', cur[3]))
    inherited = strip(split(old[2], '∧')[1])
    guards = split(inherited, '→')
    check('projection.last_parent_guards', [norm(x) for x in guards[:-1]] == ['P 30 = 10', 'Q U L 30 = 11', 'U 32 = 16', 'Q U L 32 = 10', 'U 34 = 0', 'LowerMismatch A V 36'])
    result = split(guards[-1], '∧')
    check('projection.room38', norm(result[0]) == '38 < V')
    conditioned = split(result[1], '→')
    check('projection.lower37_guard', norm(conditioned[0]) == 'LowerMismatch A V 37')
    alternatives = split(conditioned[1], '∧')
    check('projection.nonzero_then_cases', norm(alternatives[0]) == 'U 38 ≠ 0')
    cases = split(alternatives[1], '∨')
    check('projection.two_cases', len(cases) == 2)
    check('projection.matched_base_output', all(x in norm(cases[0]) for x in ['1 ≤ base', 'base ≤ 8', 'U 38 = base', 'Matched A V 38 base']))
    check('projection.continuing_state', all(x in norm(cases[1]) for x in ['LowerMismatch A V 38', 'P 38 = 9', 'carry P 39 = 0']))
    check('projection.eighteen_reflected_zero', 'U 38 = 18 ∧ carry P (W - 38) = 0' in norm(cases[1]))
    aliases = pb.rsplit('simpa only [', 1)[1].split('] using', 1)[0]
    check('actual.literal_all_arguments_and_expansions', norm(lit[3]) == norm('by simpa only [' + aliases + '] using (' + actual + ' ' + args + ')'))
    check('actual.lower_mismatch_expansion_available', 'LowerMismatch' in aliases)
    check('source.all_queries', re.findall(r'^#print axioms (\w+)$', source, re.M) == names + [actual])
    check('audit.all_queries', re.findall(r'^#print axioms (\w+)$', audit, re.M) == ['literal_' + x for x in names + [actual]])
    interfaces[actual] = {'parameters': cp, 'header': cur[1], 'complete_conclusion': cur[2], 'literal_header': lit[1], 'complete_literal_conclusion': lit[2], 'added_guarded_conclusion': guard, 'expanded_added_guard': expanded}
    binding = {'schema': 1, 'candidate': INPUT['source_candidate'], 'source': fp(source), 'audit': fp(audit), 'parent': INPUT['parent_candidate'], 'public_interfaces': interfaces, 'projection_map': {'previous.2': inherited, 'current.1': result[0], 'current.2': result[1], '(current.2 lower37).2': alternatives[1]}, 'source_only': True, 'new_caller_premises': 0, 'candidate_corrections_requested': 0}
    (BASE / 'INDEPENDENT_BINDINGS.json').write_text(json.dumps(binding, indent=2) + '\n')

try:
    run()
except Exception as error:
    check('checker.exception', False, {'type': type(error).__name__, 'message': str(error)})

report = {'schema': 1, 'scope': 'Current source and literal interfaces with exact checked parent reuse', 'passed': sum(r['pass'] for r in RECORDS), 'failed': sum(not r['pass'] for r in RECORDS), 'checks': RECORDS, 'native_executions': 0, 'author_checker_executions': 0, 'historical_suite_executions': 0}
(BASE / 'INDEPENDENT_DATA.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'passed': report['passed'], 'failed': report['failed'], 'failures': [r for r in RECORDS if not r['pass']]}))
raise SystemExit(1 if report['failed'] else 0)
