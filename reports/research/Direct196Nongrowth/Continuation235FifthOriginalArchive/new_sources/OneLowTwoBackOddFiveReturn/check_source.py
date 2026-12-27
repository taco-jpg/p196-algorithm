#!/usr/bin/env python3
"""Author source/API/DATA checks and direct checks of the supplied rows only.

No Lean, kernel checker, native workflow, binary object or provider-original action.
"""
import argparse
import json
import re
from pathlib import Path
from data_parser import pin, decls, binders, expand
from build_source import MODULE, PARENT, FRONTIER, NOTEN, PUBLIC, COPIES, alpha_definitions

CONTEXT = {
    'Parent.lean.txt': (38622, '48ed65d6ae5e21b414a9ba4ee93ea180df1b6914fbb05db422dd6399a1e28786', '95249084798e40b01611ef7713b8637556774cd3'),
    'OneTenR1.lean.txt': (36375, 'cfb8d989962ef8ce63a5e70fbf3efa1512dde76299ffa64ccd9f4447e1f092c3', '46f00954d43d47ce075155c2f9c2d01e85b59efd'),
    'FirstDeparture.lean.txt': (7278, '0dcc50f87242c63de06f779a1a00eb637927b0c7f29efdce5a61ddd8527c4cfb', 'f2eebfb8aac46fca99994a83cca5bd34535b3929'),
    'NineCorridor.lean.txt': (13652, '0f1f0cff1af9014e54467b89acd93e76bbe1b870a25c9016419ef3e7430c01dd', '2ef17c7a5b8dada7caa0db4f8e1c779072f6c56f'),
    'Boundary.lean.txt': (11946, '296eb0bc699a74268615efed62b6e11f384d8645a07e0125d96b5cf4b0ec17fb', '139d6701dc53c4101444fd641a96917c2d38aa4b'),
    'NoTen.lean.txt': (9724, '7f0c931eba1d358784b64334ff3593b0d73a03bfb1ecf9629272e925aafde7f8', '74bc1e13caf566eae80cecdfab4faecaa3c32dd4'),
    'SeventeenFollowing.lean.txt': (17633, '7751909effb0e632aae6c2f8204810f3d49f91eb7c77e8bf6c2e0aa946e52889', '1594aff08d7fbc74d94a872158bfecc8def2572e'),
    'Foundation.lean.txt': (218799, 'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57', '8a865176625283648a8a20dd2411ed77670eb0a2'),
}
PARENT_FIVE = [[10, 1, 4, 9, 1, 1, 1], [11, 2, 5, 10, 0, 0, 0],
               [11, 2, 5, 11, 0, 0, 1], [11, 3, 7, 14, 1, 0, 0]]
RETURN = [[14, 9, 9, 9, 0, 1, 1], [16, 14, 9, 9, 1, 1, 1]]


def check(root):
    read = lambda name: (root / name).read_text()
    checks = []

    def require(name, condition, evidence=None):
        item = {'name': name, 'passed': bool(condition)}
        if evidence is not None:
            item['evidence'] = evidence
        checks.append(item)
        if not condition:
            raise AssertionError(name)

    source = read('OneLowTwoBackOddFiveReturn.lean.txt')
    audit = read('ImportedAudit.lean.txt')
    ds = decls(source)
    metadata = json.loads(read('ENDPOINTS.json'))
    construction = json.loads(read('CONSTRUCTION.json'))
    parent_source = read('context/Parent.lean.txt')
    parent = decls(parent_source)
    point = ds[PUBLIC[0]]['text']
    transport = ds[PUBLIC[1]]['text']
    selected = ds[PUBLIC[2]]['text']
    for name, values in CONTEXT.items():
        require('Exact context ' + name, pin(read('context/' + name)) ==
                dict(zip(['bytes', 'sha256', 'git_blob'], values)))
    require('Genuine parent 533+23 review is held byte-exact', pin(read('context/ParentReview.json')) == {
        'bytes': 446126, 'sha256': '522183c6ce72e14cb4ff6059c7a56ce9ab33e7b8c7da1dd879395dd99fa58771',
        'git_blob': '1b6e9b32ce963bf6a8dd8cecc92e62fb80ce2a3b'})
    parent_meta = json.loads(read('context/ParentEndpoints.json'))
    require('Parent metadata binds actual source', parent_meta['source'] == pin(parent_source))
    binding = json.loads(read('context/OneTenR1ApiBinding.json'))
    require('Current parent dependency binding is unchanged', pin(read('context/OneTenR1ApiBinding.json')) == {
        'bytes': 5055, 'sha256': '48a0deb2acc34550729388e40253bc151bf1185156d6fa8bd1addfeaf6c481aa',
        'git_blob': '61a6ba705bb277d0f9538d77dcc8b235ff144854'})
    require('Descendant is not rewritten by the R1 API binding', binding['descendant_source_changes'] == 0)
    require('Exactly two literal imports', re.findall(r'^import (\S+)$', source, re.M) == [PARENT, FRONTIER])
    require('No public RL-one supplier is applied', 'physical_seventeen_nine' not in source)
    require('No SeventeenFollowing import', not any('Seventeen' in n for n in metadata['imports']))
    require('No proof trust escape', not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b', source))
    require('No unsupported contradiction tactic', 'by_contra' not in source)
    for setting in ['autoImplicit false', 'Elab.async false', 'maxRecDepth 100000', 'maxHeartbeats 4000000']:
        require('Preserved proof option ' + setting, 'set_option ' + setting in source)
    require('Exactly three public theorem declarations', [n for n, d in ds.items()
            if d['kind'] == 'theorem' and not d['private']] == PUBLIC)
    require('Complete endpoint counts 15 18 29', [len(binders(ds[n]['header'])[0]) for n in PUBLIC] == [15, 18, 29])
    require('Current source pin', metadata['source'] == pin(source))
    require('Current audit pin', metadata['audit'] == pin(audit))
    require('Metadata source-only', metadata['status'] == 'SOURCE_ONLY_NATIVE_PENDING')
    require('Source reproduces from exact parts', source == construction['header'] +
            '\n'.join(read(n) for n in construction['parts']) + '\nend ' + MODULE + '\n')
    for name, expected in construction['part_pins'].items():
        require('Exact fragment ' + name, pin(read(name)) == expected)

    copied = json.loads(read('COPIED_HELPERS.json'))
    require('Exactly fifteen literal helpers', len(copied['bodies']) == 15)
    for path, names in COPIES.items():
        raw = read(path)
        original = decls(raw)
        for name in names:
            require('Literal helper body ' + name,
                    ds[name]['text'] == original[name]['text'] == copied['bodies'][name])
            require('Literal helper provenance ' + name, copied['origins'][name] == {
                'path': path, 'source': pin(raw), 'declaration': pin(ds[name]['text'])})
            require('Copied helper remains private ' + name, ds[name]['private'])
    require('nine_before_selected private prerequisite is present',
            'strict_of_le_ne j selected h hEqual' in ds['nine_before_selected']['text'] and
            ds['strict_of_le_ne']['private'])
    require('Matched incoming helper prerequisites are complete', all(n in ds for n in
            ['growth_identity', 'back_equation', 'matched_balance', 'incoming_a_base']))
    foundation = read('context/Foundation.lean.txt')
    require('Exact output_bounded API is non-strict upper9',
            'theorem output_bounded (q : Nat → Nat) (i : Nat) : output q i ≤ 9 := by' in foundation)
    for name in ['six_previous_upper', 'six_sixteen_mismatch']:
        require(name + ' matches exact digit API', '(hDigit : digit≤9)' in ds[name]['header'])

    point_header = ds[PUBLIC[0]]['header']
    for cut in ['(hUL : carry u k=1)', '(hUB : carry u (L-k)=1)',
                '(hTL : carry (nextColumns u L) k=0)',
                '(hTB : carry (nextColumns u L) (L-k)=1)',
                '(hRL : carry (nextColumns (nextColumns u L) L) k=0)',
                '(hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)']:
        require('Actual point input ' + cut, cut in point_header)
    require('Point upper16 is explicitly bounded', '(hUpper : u k≤16)' in point_header)
    require('Point has no free scalar carry inputs', not set(binders(point_header)[0]) & {'eta', 'theta', 'phi', 'q'})
    require('Point needs no Q cover', 'hCover' not in binders(point_header)[0])
    require('Both nextWidth proofs use typed actual carry zeros', point.count('exact if_pos (show carry') == 2)
    require('Both actual row admissibilities transported', point.count('NormalizationBridge.admissible_next') == 2)
    for row in ['u', 'T', 'R']:
        require('Actual reflected equation ' + row, 'back_equation ' + row + ' L k' in point)
        require('Actual emission equation ' + row, 'folded_emission_no_overflow ' + row + ' L k' in point)
    require('Actual low-zero T/R arithmetic normalized',
            'rw [hTLAt,Nat.add_zero] at hR' in point and 'rw [hRLAt,Nat.add_zero] at hQ' in point)
    require('Old scalar gets explicitly auxiliary Q expression',
            '(u k) (T k) (R k) ((R k+1)%10+(R k+phi)%10) eta theta phi' in point)
    require('Auxiliary scalar premise discharged by reflexivity',
            'hUpper hEta hTheta hPhi hUBack hT hTBack hR hRBack rfl' in point)
    require('Auxiliary zero is not identified with actual Q', '_hAuxZero' in point and 'have hQNine : Q k=9' in point)
    require('Actual Q is separately derived from low-zero emission',
            'Q k=R k%10+(R k+phi)%10 := hQ' in point)
    require('New point includes both correlated U branches', all(x in ds['OddFiveReturnPoint']['body'] for x in [
        'u k=14 ∧ T k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (k+1)=0',
        'u k=16 ∧ T k=14 ∧ carry u (L-(k+1))=1 ∧ carry T (k+1)=1']))
    require('New point includes common actual Q9 and outgoing cuts', all(x in ds['OddFiveReturnPoint']['body'] for x in [
        'R k=9 ∧ Q k=9', 'carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1',
        'carry u (k+1)=1 ∧ carry R (k+1)=0']))

    equations = []
    declared_parent = [list(map(int, m)) for m in re.findall(
        r'x=(\d+) ∧ t=(\d+) ∧ r=(\d+) ∧ q=(\d+) ∧ eta=(\d+) ∧ theta=(\d+) ∧ phi=(\d+)',
        parent['OddFiveTerminalRows']['body'])]
    require('All four original U5-following rows retained', declared_parent == PARENT_FIVE)
    for label, rows, lows, backs in [('existing', PARENT_FIVE, [0, 1, 0], [1, 0, 0]),
                                   ('return', RETURN, [1, 0, 0], [1, 1, 1])]:
        for index, (x, t, r, q, eta, theta, phi) in enumerate(rows):
            facts = {
                'U back': (x + eta) // 10 == backs[0],
                'T back': (t + theta) // 10 == backs[1],
                'R back': (r + phi) // 10 == backs[2],
                'T actual emission': t == (x + lows[0]) % 10 + (x + eta) % 10,
                'R actual emission': r == (t + lows[1]) % 10 + (t + theta) % 10,
                'Q actual emission': q == (r + lows[2]) % 10 + (r + phi) % 10,
            }
            for name, valid in facts.items():
                require(label + ' supplied row ' + str(index + 1) + ' ' + name, valid)
            outgoing = [(x + lows[0]) // 10, (t + lows[1]) // 10, (r + lows[2]) // 10]
            equations.append({'family': label, 'row': [x, t, r, q, eta, theta, phi],
                              'actual_low': lows, 'actual_back': backs,
                              'outgoing': outgoing, 'next_back': [eta, theta, phi]})
            if label == 'return':
                require('Reused auxiliary Q is zero row ' + str(index + 1),
                        (r + 1) % 10 + (r + phi) % 10 == 0)
                require('Return row common outgoing100/110 row ' + str(index + 1),
                        outgoing == ([1, 0, 0] if x == 14 else [1, 1, 0]))
    require('Strict following row has actual111 inner and outgoing100',
            equations[0]['outgoing'] == [1, 0, 0] and equations[0]['next_back'] == [1, 1, 1])
    require('Each selected following row remains U11', all(row[0] == 11 for row in PARENT_FIVE[1:]))
    require('Selected following Q10/11/14 all remain', [row[3] for row in PARENT_FIVE[1:]] == [10, 11, 14])
    require('U14 actual frame has next100/back011',
            equations[4]['outgoing'] == [1, 0, 0] and equations[4]['next_back'] == [0, 1, 1])
    require('U16 actual next frame has U-low1/U-back1/T-back1',
            equations[5]['outgoing'][0] == 1 and equations[5]['next_back'][:2] == [1, 1])

    mismatch = {'value': 16, 'old_back': 0, 'previous': 6, 'current': 9,
                'current_back': 1, 'current_inner': 1, 'next_low': 0, 'digit': 9}
    require('Supplied U16 mismatch growth balance', 16 + 10 * 0 == 9 + 6 + 1)
    require('Supplied U16 mismatch column balance', 9 + 10 * 0 == 9 + 0)
    require('Supplied U16 mismatch reflected balance', 1 == (9 + 1) // 10)
    require('Strict U16 obstruction is lower14 versus upper9', 14 > 9)
    matched = []
    for old_back, current, back in [(0, 8, 0), (1, 8, 0), (0, 17, 1), (1, 17, 1)]:
        digit = (current + old_back) % 10
        require('Supplied U14 matched growth ' + str((old_back, current)),
                14 + 10 * old_back == digit + (6 + 9 * old_back) + back)
        require('Supplied U14 matched next low ' + str((old_back, current)),
                (current + old_back) // 10 == back)
        require('Supplied U14 retained base8 alias ' + str((old_back, current)), current == 8 + 9 * back)
        matched.append({'old_back': old_back, 'previous': 6 + 9 * old_back,
                        'current': current, 'back': back, 'next_low': back, 'digit': digit})

    require('Physical consumer retains complete incoming result first',
            ds['OddFiveTerminalProgress']['body'].split('∧', 1)[0].endswith('OddFiveTerminalFollowing e u E L p selected '))
    require('Selected equality is returned without claiming strictness',
            '((p+1)=selected ∧ u (p+1)=11' in ds['OddFiveTerminalProgress']['body'] and
            '· exact Or.inl hSelected' in transport)
    require('Strict input position is extracted from parent', 'rcases hPositionAt with ⟨hJStrict,hQJ,hUJ⟩ | hSelected' in transport)
    require('U10 row comes from retained correlated point', 'five_ten_row (u j) (T j) (R j) (Q j)' in transport)
    require('Three output equations have typed actual aliases', all(x in transport for x in [
        'have hOutTJAt : carry T (j+1)=(T j+1)/10 := hOutTJ',
        'have hOutRJAt : carry R (j+1)=R j/10 := hOutRJ',
        'carry u k=u j/10 := hOutUJ']))
    require('Matched incoming previous base6 is derived',
            'e j=(u j-4)+9*carry e (E-j) := hEJ' in transport and
            '_=6+9*carry e (E-j) := by rw [hUJ]' in transport)
    require('Current upper16 is derived by same ancestor growth',
            'six_previous_upper (u k) (output e k)' in transport)
    require('No new future room or cover premise', not set(binders(ds[PUBLIC[1]]['header'])[0]) &
            {'hNextRoom', 'hNextCover', 'hKStrict', 'hUpper', 'hFutureU'})
    for clause in ['have hkLe : k≤selected := Nat.succ_le_of_lt hJStrict',
                   'have hkE : k<E := Nat.lt_of_le_of_lt hkLe hSelectedRoom',
                   'have hKStrict : k<selected := nine_before_selected Q k selected hkLe hQKAt hExitAt',
                   'have hnLe : n≤selected := Nat.succ_le_of_lt hKStrict',
                   'have hnE : n<E := Nat.lt_of_le_of_lt hnLe hSelectedRoom']:
        require('Internal same-selected room ' + clause.split(':', 1)[0], clause in transport)
    require('Next selected equality remains possible', 'n≤selected ∧ n<E' in ds['OddFiveStrictReturn']['body'] and
            not re.search(r'(?:^|[∧\n])\s*n<selected\b', ds['OddFiveStrictReturn']['body']))
    require('U16 uses actual current E bounds and equations', all(x in transport for x in [
        'six_sixteen_mismatch (e k)', 'hOutput hGrowth hColumn hEBack',
        '(he.2.2.1 k hkE)', 'rw [hCurrentLow] at hColumn']))
    require('U16 next upper9 uses actual mismatch history', all(x in transport for x in [
        'have hPrevNine : e (n-1)=9', 'have hPrevBack : carry e (E-(n-1))=1',
        'mismatch_nine_upper (u n) (output e n) (carry e (E-n))']))
    low14 = decls(read('context/NoTen.lean.txt'))['actual_one_low_two_reflected_carries_lower_fourteen']
    require('NoTen public exact nine-argument supplier', not low14['private'] and len(binders(low14['header'])[0]) == 9)
    require('NoTen does not require a T-low premise', '(hTL' not in low14['header'])
    require('NoTen gives actual lower14', binders(low14['header'])[2].strip() == '14≤u i')
    require('NoTen called exactly once with actual next cuts', transport.count(
        'ElevenFiveFourMirroredZeroOneOneNoTen.actual_one_low_two_reflected_carries_lower_fourteen') == 1 and
        'u L n hu hnL hU0 hULN hEtaOne hThetaK' in transport)
    require('No duplicate lower14 scalar proof', 'one_low_two_backs_lower_fourteen' not in ds)
    require('U14 c8 matched incoming supplier is unchanged',
            'matched_incoming e u E L k 6 8' in transport and 'hPrevious hCurrentLow hUK (by decide) (by decide)' in transport)
    require('Both E8 and E17 actual aliases are returned',
            'OddMatchedCases (e k) (carry e (E-k)) (carry e n) 8' in ds['OddFiveStrictReturn']['body'])
    require('Actual return frame includes all eight cuts',
            '⟨hFramePrevious,hFrameLow,hULN,hEtaK,hTLN,hThetaK,hRLN,hPhiK⟩' in transport)
    require('Distance decreases before existing finite theorem',
            'selected-n<selected-p' in ds['OddFiveStrictReturn']['body'] and
            'smaller_selected_distance p n selected hPN hnLe' in transport)
    require('Same original prefix transported to new cursor',
            'hPrefixAt q (Nat.le_trans (Nat.le_of_lt hPN) hNQ) hQSelected' in transport)
    supplier = decls(read('context/FirstDeparture.lean.txt'))['first_non_nine_reduced']
    require('Finite frontier supplier is public full20', not supplier['private'] and len(binders(supplier['header'])[0]) == 20)
    require('Complete frontier conclusion copied literally',
            ds['OddFiveReturnFrontier']['body'] == binders(supplier['header'])[2].strip())
    require('Complete finite result applied once', transport.count('OneLowTwoBackFirstDeparture.first_non_nine_reduced') == 1)
    require('Exact finite20 argument application',
            'he hu hEL heg heu hn0 hnLe hSelectedRoom hU0 hT0 hR0 hFrame hBefore hExitAt' in transport)
    frontier_body = ds['OddFiveReturnFrontier']['body']
    for retained in ['u j≠9', '(∀ k, start≤k → k<j → u k=9)',
                     'Frame e u E L j b', 'BoundaryRows (u j) (T j) (R j) (Q j)',
                     '(j<selected ∧ b=8 ∧ u j=8)', '(j<selected ∧ b=1 ∧ u j=4)',
                     '(j=selected ∧ u j=8)']:
        require('Full frontier retained ' + retained, retained in frontier_body)

    old_args, old_premises, old_result = binders(parent['selected_odd_one_ten_terminal_departures']['header'])
    args, premises, result = binders(ds[PUBLIC[2]]['header'])
    require('All29 original public arguments exact', args == old_args and len(args) == 29)
    require('Every original premise byte-exact', premises == old_premises)
    require('Whole parent conclusion is first conjunct', result.strip().startswith('(' + old_result.strip() + ') ∧'))
    require('Parent used exactly once with all29 original arguments',
            selected.count('selected_odd_one_ten_terminal_departures e u E L i selected') == 1 and
            'hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit' in selected)
    require('Existing U6 terminal equality remains in retained parent',
            'OddSixTerminalExit' in construction['source_definitions'] and
            'j=selected ∧ Q j=10' in construction['source_definitions']['OddSixTerminalExit']['body'])
    require('New U5 guard is conclusion-only', 'u p=5' in construction['literal_new_consequence'] and 'hFive' not in args)
    require('Every old finite stop is universally retained',
            '∀ count, OddOneTenStop e u E L m selected count →' in construction['literal_new_consequence'])
    require('No arbitrary new stop witness is chosen', 'obtain ⟨count' not in selected)
    require('Exact old guards survive the new clause',
            construction['literal_new_consequence'].startswith('(u (i+1)=8 → i+2<selected →'))
    require('Selected original frame unchanged', 'selected_odd_five_terminal_return' in selected and
            'selected<L' not in premises and '(hSelectedRoom : selected<E)' in premises)
    require('Existing non-U5 arms remain available',
            'OddTerminalSuccessor e u E L p selected' in old_result and
            'following_five_of_successor' in selected)

    known = {n: (v['parameters'], v['body']) for n, v in construction['source_definitions'].items()}
    inherited = json.loads(read('context/ParentConstruction.json'))['source_definitions']
    for name, value in inherited.items():
        require('Unchanged inherited predicate ' + name,
                construction['source_definitions'][name] == value)
    for path, names in [('context/NineCorridor.lean.txt', ['Frame']),
                        ('context/Boundary.lean.txt', ['BoundaryRows'])]:
        supplied = decls(read(path))
        for name in names:
            require('Exact new audit supplier definition ' + name,
                    known[name] == (binders(supplied[name]['header'])[0], supplied[name]['body']))
    audited, mappings = alpha_definitions(known)
    require('Every frontier quantified binder is alpha-renamed', all(n in mappings['OddFiveReturnFrontier'] for n in ['j', 'b', 'k']))
    require('Exact recorded audit substitutions', construction['audit_local_binder_renamings'] == mappings)
    require('Exactly full3 audit examples', len(re.findall(r'^example ', audit, re.M)) == 3)
    require('Exactly full3 axiom queries', re.findall(r'^#print axioms (\S+)$', audit, re.M) == [MODULE + '.' + n for n in PUBLIC])
    for name, endpoint in zip(PUBLIC, metadata['endpoints']):
        expected, order = expand(ds[name]['header'], audited)
        require('Literal current source type ' + name, endpoint['source_type'] == ds[name]['header'])
        require('Complete expanded type ' + name, endpoint['expanded_type'] == expected)
        require('Complete unfolding order ' + name, endpoint['unfolded_definitions'] == order)
        require('Exact complete argument names ' + name, endpoint['argument_names'] == binders(ds[name]['header'])[0])
        require('Complete type example appears once ' + name, audit.count(endpoint['complete_audit_example']) == 1)
        require('No named predicate survives expanded type ' + name,
                not re.search(r'\b(?:' + '|'.join(map(re.escape, known)) + r')\b', expected))
        require('Full endpoint applied in audit ' + name,
                MODULE + '.' + name + ' ' + ' '.join(endpoint['argument_names']) in endpoint['complete_audit_example'])
    api = json.loads(read('API_MAP.json'))
    for fq, record in api['public_calls'].items():
        actual = decls(read(record['context']))[fq.rsplit('.', 1)[-1]]
        require('Complete public API type ' + fq, record['complete_type'] == actual['header'])
        require('Complete public API arguments ' + fq, record['argument_names'] == binders(actual['header'])[0])
        require('Public API visibility ' + fq, not actual['private'])

    findings = [
        'The complete original29 parent and every original premise are retained as the first conjunct.',
        'The existing U6 same-selected Q10 arm remains a terminal result, not an exclusion.',
        'The new consequence is guarded only by the existing U8/strict-cursor guards and conclusion-side U5.',
        'The immediate selected equality keeps U11 and all Q10/Q11/Q14 alternatives with the entire old following result.',
        'The strict U10 row supplies actual low100/back111 at the next column; previous matched E6/15 gives upper16.',
        'Exactly one old private scalar is copied literally and called with an auxiliary R-low-one expression.',
        'The actual low-zero Q column is independently computed as9; the auxiliary zero is not relabeled.',
        'The two supplied correlated rows U14/U16 are checked directly, without any assignment census.',
        'U16 forces exact E9/back1/nextlow0 mismatch by the actual ancestor equations.',
        'Q9 at that column implies strictness before the same selected exit; all subsequent room is internal.',
        'The U16 next column has upper9 by E growth and lower14 by the existing exact public NoTen theorem.',
        'U14 gives both E8/E17 aliases with matched next-low carry; all actual cuts yield the known Frame.',
        'The returning cursor may equal selected; it is only bounded by less-than E.',
        'The selected-distance decreases strictly, and the existing finite frontier is called with the same selected index.',
        'The complete frontier result, prefix, correlated boundary rows and three reduced exit alternatives are retained.',
        'All fifteen private copies have exact source/declaration provenance; the NoTen and finite-frontier proofs are not duplicated.',
        'Three literal audits expand every named predicate and rename all quantifier binders, including both j and b.',
        'The unpublished digit-bound draft was corrected to the actual output_bounded upper9 API before freeze.',
        'Typed nextWidth and actual carry aliases are explicit; there is no new proof-hint resource increase.',
        'This is source/DATA validation only; no native compilation, kernel replay, admission, provider intake or ref change is claimed.',
    ]
    report = {
        'schema': 'p196-odd-five-return-author-source-data-review-v1',
        'status': 'PASS_SOURCE_DATA_ONLY_NATIVE_PENDING',
        'module': MODULE, 'source': pin(source), 'audit': pin(audit),
        'full_endpoint_count': 3, 'argument_counts': [15, 18, 29],
        'check_count': len(checks), 'finding_count': len(findings),
        'checks': checks, 'findings': findings, 'supplied_row_equations': equations,
        'supplied_mismatch': mismatch, 'supplied_matched_aliases': matched,
        'execution': {'data_checker': 'actual Python', 'scalar_assignment_search': False,
                      'native_processes': 0, 'old_native': 0, 'provider_original_reads': 0,
                      'binary_reads': 0, 'ref_changes': 0},
    }
    (root / 'AUTHOR_CHECKS.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'checks': len(checks), 'findings': len(findings),
                      'source': report['source'], 'audit': report['audit']}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('root', nargs='?', default='.')
    check(Path(parser.parse_args().root))
