#!/usr/bin/env python3
"""Independent DATA review of the frozen paired-U14 generic and actual sources.

Uses only Python's standard library. Does not execute the author builder, Lean,
lean4checker, a shell, a provider API, a native stage, or a Git operation.
The source/API and mathematical findings are independent static review; the
portable checks authenticate and reproduce their complete supplied context.
"""
import argparse
import base64
import hashlib
import json
import re
import zlib
from pathlib import Path


def pin(value):
    b = value.encode('utf-8') if isinstance(value, str) else value
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def tokens(s):
    return re.findall(r"[\w']+|[^\w\s]", s, flags=re.UNICODE)


def flat(s):
    return ' '.join(tokens(s))


def strip_comments(s):
    out, i, depth = [], 0, 0
    while i < len(s):
        if s.startswith('/-', i):
            depth += 1
            out.append(' ')
            i += 2
        elif depth and s.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            out.append('\n' if s[i] == '\n' else ' ')
            i += 1
        elif s.startswith('--', i):
            j = s.find('\n', i)
            i = len(s) if j < 0 else j
        else:
            out.append(s[i])
            i += 1
    assert depth == 0
    return ''.join(out)


def declaration(s, name):
    m = re.search(r'(?m)^(?:private\s+)?(?:theorem|def)\s+' + re.escape(name) + r'\b', s)
    assert m is not None, name
    n = re.search(r'(?m)^(?:(?:private\s+)?(?:theorem|def)\s|#print\s|end\s|namespace\s)', s[m.end():])
    return s[m.start():m.end() + n.start() if n else len(s)].strip()


def header(s, name):
    d = declaration(s, name)
    m = re.match(r'(?:private\s+)?(?:theorem|def)\s+' + re.escape(name), d)
    delimiter = ':= by' if re.match(r'(?:private\s+)?theorem\s', d) else ':='
    return d[m.end():d.index(delimiter)].strip()


def split_header(h):
    i, names, groups = 0, [], []
    while True:
        while i < len(h) and h[i].isspace():
            i += 1
        if i >= len(h) or h[i] == ':':
            break
        assert h[i] in '({[', h[i:i+60]
        start, stack = i, [h[i]]
        i += 1
        pairs = {')': '(', '}': '{', ']': '['}
        while stack:
            ch = h[i]
            if ch in '({[':
                stack.append(ch)
            elif ch in ')}]':
                assert stack.pop() == pairs[ch]
            i += 1
        group = h[start:i]
        lhs = group[1:-1].split(':', 1)[0].strip()
        names += lhs.split()
        groups.append(group)
    assert h[i] == ':'
    return {'names': names, 'groups': groups, 'binders': h[:i].strip(), 'result': h[i+1:].strip()}


def body(s, name):
    return declaration(s, name).split(':=', 1)[1].strip()


def atom(s, start):
    i = start
    while i < len(s) and s[i].isspace():
        i += 1
    a = i
    if s[i] in '([{':
        stack, pairs = [s[i]], {')': '(', ']': '[', '}': '{'}
        i += 1
        while stack:
            if s[i] in '([{':
                stack.append(s[i])
            elif s[i] in ')]}':
                assert stack.pop() == pairs[s[i]]
            i += 1
    else:
        m = re.match(r"[\w'.]+", s[i:])
        assert m, s[i:i+40]
        i += len(m.group())
    return s[a:i], i


def substitute(s, mapping):
    pat = r'(?<![\w\'])(' + '|'.join(map(re.escape, sorted(mapping, key=len, reverse=True))) + r')(?![\w\'])'
    return re.sub(pat, lambda m: mapping[m.group()], s)


def expand_application(s, name, parameters, definition_body):
    pat = re.compile(r'(?<![\w.])' + re.escape(name) + r'(?![\w.])')
    count = 0
    while True:
        m = pat.search(s)
        if not m:
            return s, count
        i, args = m.end(), []
        for _ in parameters:
            a, i = atom(s, i)
            args.append(a)
        replacement = '(' + substitute(definition_body, dict(zip(parameters, args))) + ')'
        s = s[:m.start()] + replacement + s[i:]
        count += 1


def audit_statement(audit):
    m = re.search(r'(?m)^example\b', audit)
    assert m is not None
    return audit[m.end():audit.index(':= by', m.end())].strip()


def calls(s, marker, count):
    i = s.index(marker) + len(marker)
    args = []
    for _ in range(count):
        a, i = atom(s, i)
        args.append(a)
    return args


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('inputs')
    ap.add_argument('output_dir')
    args = ap.parse_args()
    input_bytes = Path(args.inputs).read_bytes()
    env = json.loads(input_bytes)
    raw = zlib.decompress(base64.b64decode(env['data']))
    assert pin(raw) == env['uncompressed']
    data = json.loads(raw)
    C = {'generic': [], 'actual': []}
    def ck(scope, name, good, evidence=None):
        assert bool(good), name
        item = {'name': name, 'passed': True}
        if evidence is not None:
            item['evidence'] = evidence
        for target in ('generic', 'actual') if scope == 'both' else (scope,):
            C[target].append(item)
    I = {key: d['content'] for key, d in data['inputs'].items()}
    expected_git = {
        'generic_packet': '3d7186600e6ae485995047638a126bd3e40bf582',
        'actual_packet': 'f9108b0092269710f5f3e17202583b92acb0a790',
        'admission250': '3354cfb98fc52dcf76cf7aa4b4c4a2810cce625a',
        'foundation': '8a865176625283648a8a20dd2411ed77670eb0a2',
        'paired_first_exit': 'f576502bf38b08fdad11601b6569ae6722a59d38',
    }
    for key, value in I.items():
        ck('both', 'Complete input pin: ' + key,
           pin(value) == {k: data['inputs'][key][k] for k in ('bytes', 'sha256', 'git_blob')}
           and pin(value)['git_blob'] == expected_git[key], pin(value))
    P = {k: json.loads(I[k+'_packet']) for k in ('generic', 'actual')}
    F = {}
    for scope, packet in P.items():
        F[scope] = {}
        for name, entry in packet['files'].items():
            ck(scope, 'Complete packet file: ' + name,
               pin(entry['content']) == {k: entry[k] for k in ('bytes', 'sha256', 'git_blob')}, pin(entry['content']))
            F[scope][name] = entry['content']
        ck(scope, 'Exact packet file count', len(F[scope]) == (29 if scope == 'generic' else 26))
        ck(scope, 'Packet full endpoint count', packet['full_endpoint_count'] == 1)
    G, A = F['generic'], F['actual']
    gn = 'physical_paired_fourteen_successor'
    an = 'actual196_q_sixteen_five_nine_swapped_r_five_four_paired_fourteen_successor'
    S = {k: F[k][P[k]['source_path']] for k in P}
    AU = {k: F[k][P[k]['audit_path']] for k in P}
    MD = {k: json.loads(F[k]['ENDPOINTS.json']) for k in P}
    N = {'generic': gn, 'actual': an}
    H = {k: header(S[k], N[k]) for k in P}
    HS = {k: split_header(H[k]) for k in P}
    EP = {k: MD[k]['endpoints'][0] for k in P}
    expected_args = {
        'generic': 'e u E L p selected he hu hEL heg heu hU0 hT0 hR0 hp0 hRoom hOne hPrevious hLow hFourteen hUL hUB hTL hTB hRL hRB hBefore hExit hRun'.split(),
        'actual': 't d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal'.split(),
    }
    import_expected = {
        'generic': ['P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance'],
        'actual': ['P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedThirteenReturn', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFourteenSuccessor'],
    }
    for scope in P:
        ck(scope, 'Exact new source pin', pin(S[scope]) == P[scope]['source'] == MD[scope]['source'])
        ck(scope, 'Exact new audit pin', pin(AU[scope]) == P[scope]['audit'] == MD[scope]['audit'])
        ck(scope, 'Complete independently parsed public header', H[scope] == EP[scope]['source_type'])
        ck(scope, 'Complete public argument order', HS[scope]['names'] == expected_args[scope] == EP[scope]['argument_names'], expected_args[scope])
        ck(scope, 'Full public argument count', len(HS[scope]['names']) == EP[scope]['argument_count'] == (29 if scope == 'generic' else 13))
        ck(scope, 'Single public theorem only', re.findall(r'(?m)^theorem\s+(\w+)', S[scope]) == [N[scope]])
        ck(scope, 'Literal imports', re.findall(r'(?m)^import\s+(\S+)', S[scope]) == import_expected[scope], import_expected[scope])
        ck(scope, 'Namespace matches module', re.findall(r'(?m)^namespace\s+(\S+)', S[scope]) == [MD[scope]['module']])
        ck(scope, 'No holes, custom axioms, unsafe definitions, native tactics',
           re.search(r'\b(?:sorry|admit|axiom|opaque|unsafe|native_decide|sorryAx)\b', strip_comments(S[scope])) is None)
        ck(scope, 'Audit has no holes, custom axioms or native tactics',
           re.search(r'\b(?:sorry|admit|axiom|opaque|unsafe|native_decide|sorryAx)\b', strip_comments(AU[scope])) is None)
        for option in ('set_option autoImplicit false', 'set_option Elab.async false',
                       'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000'):
            ck(scope, 'Source and audit option: ' + option, option in S[scope] and option in AU[scope])
        ck(scope, 'Exact complete expanded audit statement', audit_statement(AU[scope]) == EP[scope]['full_expanded_type'])
        ck(scope, 'Whole audit example is present', EP[scope]['audit_example'] in AU[scope])
        ck(scope, 'Audit domain identical to source domain', split_header(audit_statement(AU[scope]))['binders'] == HS[scope]['binders'])
        ck(scope, 'Exactly one full example and one axiom query', len(re.findall(r'(?m)^example\b', AU[scope])) == 1 and len(re.findall(r'(?m)^#print axioms ', AU[scope])) == 1)
        ck(scope, 'Audit applies the exact whole endpoint',
           flat('exact '+MD[scope]['module']+'.'+N[scope]+' '+' '.join(expected_args[scope])) in flat(AU[scope]))
    ck('actual', 'Nested generic packet is byte-identical', A['context/generic_SOURCE_PACKET.json'] == I['generic_packet'])
    ck('both', 'Complete generic proof fragment is present', G['PublicProof.lean.inc'].strip() in S['generic'])
    ck('actual', 'Complete actual selected proof fragment is present', A['SelectedProof.lean.inc'].strip() in S['actual'])

    # Independent definition expansion, retaining all parentheses and binders.
    core = G['context/FourteenPhysicalCore.lean.txt']
    rows_source = G['context/OneLowTerminalRows.lean.txt']
    exclusion = G['context/SevenFifteenFollowing.lean.txt']
    lower = G['context/FourteenAdvance.lean.txt']
    inherited = G['context/PairedThirteenReturn.lean.txt']
    current_frame = G['context/EightSeventeenCurrentFrame.lean.txt']
    expansion = body(S['generic'], 'PairedFourteenSuccessorProfile')
    exp_table = [
        ('MirroredFourteenFollowingProfile', core),
        ('MirroredOneLowRows', rows_source),
        ('MirroredOneLowIncoming', core),
        ('FourteenReturnedNine', S['generic']),
    ]
    for name, origin in exp_table:
        dh = split_header(header(origin, name))
        expansion, count = expand_application(expansion, name, dh['names'], body(origin, name))
        ck('both', 'Independent full definition expansion: ' + name, count == 1)
    actual_generic_expansion = split_header(audit_statement(AU['generic']))['result']
    ck('generic', 'Whole generic audit is independently expanded from exact definitions', tokens(expansion) == tokens(actual_generic_expansion))
    for name, _ in exp_table:
        ck('generic', 'No hidden abbreviated conclusion: ' + name, name not in actual_generic_expansion)

    # Literal helpers are independently sliced from complete origin bodies.
    origins = {'generic_parent_source': inherited, 'twelve_exclusion_source': exclusion, 'current_frame_source': current_frame}
    helpers = json.loads(G['LITERAL_HELPER_PROVENANCE.json'])
    ck('generic', 'Exactly sixteen literal helper records', len(helpers) == 16)
    for h in helpers:
        source = origins[h['source_key']]
        ck('generic', 'Helper origin source: ' + h['name'], pin(source) == h['source'])
        raw_helper = source[h['source_start']:].encode('utf-8')[:h['body']['bytes']].decode('utf-8')
        ck('generic', 'Literal helper body and position: ' + h['name'],
           pin(raw_helper) == h['body'] and raw_helper in S['generic'] and
           declaration(source, h['name']) == declaration(S['generic'], h['name']))
    ck('generic', 'New helper fragment exact', G['NewHelpers.lean.inc'].strip() in S['generic'])
    ck('generic', 'Point-position fragment exact', G['PointPositions.lean.inc'].strip() in S['generic'])
    ck('actual', 'Actual new-helper fragment exact', A['NewHelpers.lean.inc'].strip() in S['actual'])

    # Exact supplier types and argument application vectors.
    api = json.loads(G['IMPORTED_API_BINDINGS.json'])
    suppliers = {
        'actual_reflected_mirrored_one_low_rows': rows_source,
        'physical_mirrored_fourteen_e_only_rows': core,
        'physical_one_low_twelve_impossible': exclusion,
        'physical_low_one_one_zero_lower_eight': lower,
    }
    supplier_table = []
    for item in api['public_suppliers']:
        source, name = suppliers[item['name']], item['name']
        sh = header(source, name)
        sa = split_header(sh)
        ck('generic', 'Supplier full source pin: ' + name, pin(source) == item['source'])
        ck('generic', 'Supplier complete public type: ' + name, sh == item['complete_source_type'])
        ck('generic', 'Supplier exact argument order/count: ' + name, sa['names'] == item['argument_names'] and len(sa['names']) == item['count'])
        supplier_table.append({'module': item['module'], 'name': name, 'source': pin(source),
                               'argument_names': sa['names'], 'argument_count': len(sa['names']),
                               'complete_public_type': sh})
    call_specs = [
        ('OneLowTwoBackFourteenPhysicalCore.physical_mirrored_fourteen_e_only_rows', 23,
         'e u E L p he hu hEL heg heu hU0 hT0 hR0 hRoom hMatchedP.1 hMatchedP.2 hUL hUB hTL hTB hRL hRB hCover'.split()),
        ('OneLowTwoBackSevenFifteenFollowing.physical_one_low_twelve_impossible', 23,
         'e u E L q q selected he hu hEL heg heu hU0 hT0 hR0 hRoom hRows hIncoming'.split() + ['(Nat.le_refl q)', 'hQOrder', 'hExit', 'hRunAt', 'hTwelve']),
        ('ElevenFiveFourMirroredFourteenAdvance.physical_low_one_one_zero_lower_eight', 15,
         'u L r hu hrL hU0 hT0 hR0 hULR hUBR hTLR hTBR hRLR hRBR hEight'.split()),
    ]
    for marker, n, expected in call_specs:
        observed = calls(S['generic'], marker, n)
        ck('generic', 'Complete supplier call vector: ' + marker, [tokens(x) for x in observed] == [tokens(x) for x in expected], observed)
    ck('generic', 'Only stronger selected-context U12 exclusion is applied', 'physical_fifteen_incoming_twelve_exit_impossible' not in S['generic'])
    ck('generic', 'Core whole profile is retained', 'exact ⟨hCore,hQOrder,hNotTwelve,hPositions,hFollowing⟩' in S['generic'])
    ck('generic', 'Rows and ancestor have exact core projections', ' := hCore.2.2.2.1' in S['generic'] and ' := hCore.2.2.2.2' in S['generic'])
    ck('generic', 'U12 room is retained p+2<E at q=p+1', 'let q := p+1' in S['generic'] and '(hRoom : p+2<E)' in H['generic'] and '(hRoom : q+1<E)' in header(exclusion, 'physical_one_low_twelve_impossible'))
    ck('generic', 'No selected<E, A-base, or future-U9 domain premise', all(x not in HS['generic']['names'] for x in ['a', 'A', 'hSelectedRoom', 'hNextNine']) and 'selected<E' not in HS['generic']['binders'])

    # Check exactly the seven supplied correlated rows; no assignment search.
    row_data = json.loads(G['DECLARED_ROWS_ONLY.json'])['rows']
    declared = body(rows_source, 'MirroredOneLowRows')
    scalar_groups = re.findall(r'\(([^()]*)\)', declared)
    scalar_vars = 'x t r q eta theta phi ul tl rl'.split()
    scalar_rows = []
    for group in scalar_groups:
        cells = dict(re.findall(r'\b(\w+)\s*=\s*(\d+)\b', group))
        if set(cells) == set(scalar_vars):
            scalar_rows.append([int(cells[k]) for k in scalar_vars])
    ck('generic', 'Inherited table has six complete correlated rows', len(scalar_rows) == 6)
    supplied_rows = []
    for j, row in enumerate(row_data):
        xs, ys = [row['u'], row['t'], row['r']], [row['t'], row['r'], row['q']]
        if j < 6:
            ck('generic', 'Supplied tuple is literal inherited row: ' + row['name'],
               [row['u'], row['t'], row['r'], row['q']] + row['inner'] + row['next'] == scalar_rows[j])
        equations = []
        for k in range(3):
            equations.extend([
                {'equation': 'emission_'+str(k), 'lhs': ys[k], 'rhs': (xs[k]+row['low'][k]) % 10 + (xs[k]+row['inner'][k]) % 10},
                {'equation': 'reflected_'+str(k), 'lhs': row['back'][k], 'rhs': (xs[k]+row['inner'][k]) // 10},
                {'equation': 'outgoing_'+str(k), 'lhs': row['next'][k], 'rhs': (xs[k]+row['low'][k]) // 10},
            ])
        ck('generic', 'All nine actual carry/emission equations: ' + row['name'], all(t['lhs'] == t['rhs'] for t in equations), equations)
        supplied_rows.append({**row, 'equations': equations})
    ck('generic', 'Exactly seven supplied rows, no census', len(row_data) == 7)
    survivor_expected = [(11, 4, 9, 9, 'strict'), (13, 7, 15, 10, 'equal'), (13, 7, 15, 11, 'equal'), (13, 8, 17, 14, 'equal'), (14, 9, 9, 9, 'strict')]
    survivor_actual = [(r['u'], r['t'], r['r'], r['q'], 'strict' if r['q'] == 9 else 'equal') for r in row_data[:6] if r['u'] != 12]
    ck('generic', 'All five position survivors in exact order', survivor_actual == survivor_expected, survivor_expected)
    profile = body(S['generic'], 'PairedFourteenSuccessorProfile')
    for u, t, r, q, position in survivor_expected:
        text = ('q<selected' if position == 'strict' else 'q=selected') + f' ∧ u q={u} ∧ T q={t} ∧ R q={r} ∧ Q q={q}'
        ck('generic', 'Correlated full position retained: '+str((u,t,r,q,position)), text in profile)
    ck('generic', 'All six inherited row cuts retained in core', 'MirroredFourteenFollowingProfile e u E L p' in profile)
    ck('generic', 'Selected equality remains three disjoint rows', profile.count('q=selected') == 3)
    ck('generic', 'Return is conditional on Uq14', '(u q=14 →' in profile)
    ck('generic', 'Both returned E aliases remain', '(e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0)' in S['generic'] and '(e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1)' in S['generic'])
    ck('generic', 'Lower-seven uses both E8 and E17', '(previous=8 ∧ oldBack=0) ∨ (previous=17 ∧ oldBack=1)' in declaration(S['generic'], 'growth_lower_seven'))
    ck('generic', 'U7 contradiction uses actual T-back zero', '0=(y+theta)/10' in header(S['generic'], 'lower_eight_from_seven') and 'hTBackR hTF' in S['generic'])
    ck('generic', 'U7 has only T15/T16 on bounded actual inner carry', [(7+1)%10+(7+eta)%10 for eta in (0,1)] == [15,16])
    ck('generic', 'Nongrowth width is normalized explicitly', 'exact if_pos (show carry u L=0 from hU0)' in S['generic'])
    ck('generic', 'All-nine proof derives selected strictness from same exit', 'selected_nine_strict Q r selected hROrder hExit hQRNine' in S['generic'])
    ck('generic', 'Room proof uses u1=7, admissible symmetry, and Ur9',
       all(x in declaration(S['generic'], 'nine_room') for x in ['have hIndex : L-1-r=1 := by omega', 'hu.2.2.2.1 r hrL', 'rw [hIndex,hOne] at hMirror', '(hNine.symm.trans hMirror)']))
    ck('generic', 'Rank strictly decreases by the SAME two-column move', 'selected-((p+1)+1)<selected-p' in header(S['generic'], 'two_step_rank') and 'two_step_rank selected p hRBefore' in S['generic'])
    ck('generic', 'Return vector preserves all point, E, room, rank facts', 'exact ⟨hRBefore,hRoomR,hRank,hPointR,hMatchedR.1,hMatchedR.2,hRCases⟩' in S['generic'])

    # Full parent inversion and independently reconstructed added audit result.
    delta = json.loads(A['CONCLUSION_DELTA.json'])
    parent_source, parent_audit = A['context/parent_source.lean.txt'], A['context/parent_audit.lean.txt']
    parent_name = delta['original_public_name']
    parent_header = header(parent_source, parent_name)
    parent_meta = json.loads(A['context/parent_ENDPOINTS.json'])['endpoints'][0]
    ck('actual', 'Parent source and audit pins', pin(parent_source) == delta['parent_source'] and pin(parent_audit) == delta['parent_audit'])
    ck('actual', 'Parent exact metadata header/audit', parent_header == parent_meta['source_type'] and audit_statement(parent_audit) == parent_meta['full_expanded_type'])
    ck('actual', 'All original thirteen domain arguments byte-identical', HS['actual']['binders'] == split_header(parent_header)['binders'])
    ck('actual', 'New tail occurs exactly once', H['actual'].count(delta['new_tail']) == 1 and parent_header.count(delta['old_tail']) == 1)
    ck('actual', 'Entire new public type inverses to complete old type', H['actual'].replace(delta['new_tail'], delta['old_tail']) == parent_header)
    ck('actual', 'Entire audit statement inverses to complete old audit',
       audit_statement(AU['actual']).replace(delta['new_full_audit_extension'], delta['old_full_audit_extension']) == audit_statement(parent_audit))
    ck('actual', 'Whole audit textual inverse including import and endpoint',
       AU['actual'].replace(delta['new_full_audit_extension'], delta['old_full_audit_extension'])
       .replace(delta['module'], delta['oldmodule']).replace(delta['current_public_name'], delta['original_public_name']) == parent_audit)
    expected_actual_profile = 'let fourteenStop := k+2*pairCount+1;\nfourteenStop<selected → u fourteenStop=14 →\n(' + substitute(expansion, {'e': '(columnSum e E)', 'p': 'fourteenStop'}) + ')'
    ck('actual', 'Added actual profile independently expands generic definitions', tokens(expected_actual_profile) == tokens(delta['expanded_profile']))
    ck('actual', 'Complete expanded added profile appears in audit', flat(delta['expanded_profile']) in flat(AU['actual']))
    ck('actual', 'Only conclusion-side strict-U14 guard is added', body(S['actual'], 'PairedFourteenActualProfile') == 'p<selected → u p=14 → PairedFourteenSuccessorProfile e u E L p selected')
    ck('actual', 'No room/carry/U1 premise added to actual domain', HS['actual']['names'] == expected_args['actual'])
    ck('actual', 'Entire same parent endpoint is invoked with original13',
       flat(delta['oldmodule'].split('.')[-1] + '.' + parent_name + ' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal') in flat(S['actual']))
    ck('actual', 'Whole outer parent retained', 'refine ⟨hparent.1,?_⟩' in S['actual'])
    ck('actual', 'Same x/r and full first-four parent fields reconstructed',
       'refine ⟨hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,' in S['actual'])
    ck('actual', 'Older-F producer fields all returned literally',
       'refine ⟨hEightSeed,hPhaseFour,hFA,hfg,hag,heg,hfa,hae,heu,hFrame,' in S['actual'])
    for term in ['A=F+1', 'carry (columnSum f F) F=1', '(∀ j, j<A → nextColumns (columnSum f F) F j=columnSum a A j)',
                 '(∀ j, j<E → nextColumns (columnSum a A) A j=columnSum e E j)', '(∀ j, j<L → nextColumns (columnSum e E) E j=u j)']:
        ck('actual', 'Exact older ancestor statement retained: ' + term, term in H['actual'] and term in parent_header)
    ck('actual', 'Original run n and all its exits remain',
       'n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal,hFiveFollowing,hReturned,hReturnedWidth,hFourFollowing,hMirrored,?_⟩' in S['actual'])
    ck('actual', 'Same selected universal certificate retained', 'intro selected hSelectedExit' in S['actual'] and 'hOldSelected selected hSelectedExit' in S['actual'])
    ck('actual', 'Same pairCount and every complete prior field retained',
       'refine ⟨hStrict,pairCount,hStop,hTerminal,hRoom,hFirstAncestor,hTwelveSelected,hThirteenReturn,?_⟩' in S['actual'])
    ck('actual', 'No new existential selected/count selection', 'Classical.choose' not in S['actual'] and 'choose ' not in S['actual'])
    ck('actual', 'Original prefix yields U1 by list projections',
       'have hTail := (List.cons.inj hp).2' in S['actual'] and 'exact (List.cons.inj hTail).1' in S['actual'] and 'have hUOne : u 1=7 := original_prefix_one u hp' in S['actual'])
    ck('actual', 'Original literal actual196 prefix remains', '[1,7,15,11,6,14]' in HS['actual']['binders'])
    ck('actual', 'Same room is projected without new hypothesis', 'have hRoomAt : p+2<E := hRoom' in S['actual'])
    first_exit = I['paired_first_exit']
    ck('actual', 'Paired stop first conjunct is the actual frame', 'MirroredPairFrame e u E L previous ∧' in body(first_exit, 'MirroredPairedStop'))
    ck('actual', 'Exact frame first two fields support previous/low projections',
       body(first_exit, 'MirroredPairFrame').startswith('e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) ∧'))
    ck('actual', 'p-1 and frame index are explicitly equated', 'Nat.add_sub_cancel (k+2*pairCount) 1' in S['actual'] and 'MirroredPairFrame (columnSum e E) u E L (k+2*pairCount) := hStop.1' in S['actual'])
    terminal = A['context/PairedTerminal.lean.txt']
    strict_rows = body(terminal, 'MirroredStrictTerminalRows')
    ck('actual', 'Strict U14 original ports are exactly 110/101', '(x=14 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=1 ∧ rl=0)' in strict_rows)
    ck('actual', 'Terminal helper excludes only incompatible U12/U13 under local U14 guard',
       'rcases hRows with h12 | h13 | h14' in S['actual'] and 'exact ⟨hUL,hUB,hTL,hTB,hRL,hRB⟩' in S['actual'])
    ck('actual', 'Selected equality arm is excluded only inside strict local implication',
       'exact False.elim ((Nat.ne_of_lt hBefore) hEqual)' in S['actual'] and 'intro hBefore hFourteen' in S['actual'])
    ck('actual', 'Actual E admissibility uses same t-1 canonical witness',
       'NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he' in S['actual'])
    ck('actual', 'Selected eleven-field certificate is copied before projection',
       'have hSelectedCopy := hSelectedExit' in S['actual'] and '_hSLow,_hSBack,_hZLow,_hZBack,hNine⟩ := hSelectedCopy' in S['actual'])
    ck('actual', 'Prefix at new stop follows original selected prefix with k≤p<j',
       'hNine j (Nat.le_trans hKP (Nat.le_of_lt hj)) hBeforeSelected' in S['actual'])
    actual_call = calls(S['actual'], '  exact physical_paired_fourteen_successor', 29)
    expected_actual_call = ['(columnSum e E)'] + 'u E L p selected heAdm hu hLE heg heu hcU hcT hcR hp0 hRoomAt hUOne hPrevious hLow hFourteenAt hUL hUB hTL hTB hRL hRB hBeforeAt hExit'.split() + ['(fun j hj hBeforeSelected =>\n      hNine j (Nat.le_trans hKP (Nat.le_of_lt hj)) hBeforeSelected)']
    ck('actual', 'Complete generic29 caller vector', [tokens(s) for s in actual_call] == [tokens(s) for s in expected_actual_call], actual_call)
    ck('actual', 'Inherited audit namespaces preserved',
       set(re.findall(r'(?m)^open (.+)$', parent_audit)).issubset(set(re.findall(r'(?m)^open (.+)$', AU['actual']))))
    ck('actual', 'Known alternatingPhase scope is open in full audit',
       'open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun' in AU['actual'])
    parent_review = json.loads(A['context/parent_INDEPENDENT_REVIEW.json'])
    ck('actual', 'Exact independently reviewed U13 parent is retained',
       parent_review['source'] == pin(parent_source) and parent_review['audit'] == pin(parent_audit) and parent_review['status'].startswith('PASS'))

    # Current admission is a separate authority from historical source metadata.
    admission = json.loads(I['admission250'])
    ck('both', 'Genuine current Root admission250', admission['status'] == 'ADMITTED' and admission['accepted_before'] == 244 and admission['accepted_after'] == 250)
    admitted = {m['module']: m for m in admission['modules']}
    admitted_contexts = {
        'P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows': rows_source,
        'P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore': core,
        'P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing': exclusion,
        'P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenReturn': inherited,
    }
    for mod, source in admitted_contexts.items():
        rec = admitted[mod]
        ck('both', 'Current admitted exact supplier source: ' + mod, rec['source'] == pin(source) and rec['status'].startswith('ADMITTED'))
    for item in supplier_table[:3]:
        rec = admitted[item['module']]
        matches = [e for e in rec['full_endpoint_table'] if e['name'].split('.')[-1] == item['name']]
        ck('generic', 'Current admitted endpoint count/type scope: ' + item['name'], len(matches) == 1 and matches[0]['argument_count'] == item['argument_count'])
        ck('generic', 'Current admitted whole public type: ' + item['name'],
           matches[0]['full_source_type'] == item['complete_public_type'])
    deps = json.loads(G['DEPENDENCY_STATUS.json'])
    ck('both', 'Historical pending admission status not rewritten', deps['root_supplier_admission'] == 'PENDING_SEPARATE_ROOT_BINDING_AT_INPUT_FREEZE')
    ck('both', 'Lower-eight accepted source pin matches exact included context', deps['accepted_lower_eight']['source'] == pin(lower))
    ck('both', 'New sources are absent from prior supplier admission', MD['generic']['module'] not in admitted and MD['actual']['module'] not in admitted)
    ck('both', 'Prior original review preserved exactly', pin(G['context/EXISTING_SUPPLIER_ORIGINAL_REVIEW.json']) == deps['compiled_supplier_review'])
    ck('both', 'No new Lean execution or binary validation performed', True,
       'This checker is source/DATA only. Supplier acceptance is read from exact Root admission250; object-byte checks are not repeated.')

    generic_findings = [
        {'id': 'G01', 'finding': 'The exact generic domain has 29 arguments and no older A/F frame, selected<E, or future-U9 premise. The explicit u1=7 premise is used only for the returned room collision.'},
        {'id': 'G02', 'finding': 'At p>0, prior matched E8/17 and Up14 yield the exact E_p6/15 matched carry frame by the literal reviewed growth/reflection helper, with d8 and c6.'},
        {'id': 'G03', 'finding': 'p<selected gives q=p+1≤selected. The same selected-Q exit and strict prefix yield the complete Q9/10/11/14 cover at q, including q=selected.'},
        {'id': 'G04', 'finding': 'The complete physical23 core is used at the same e,u,E,L,p and all six actual low/back cuts. Its entire E profile and six correlated rows remain in the result.'},
        {'id': 'G05', 'finding': 'The complete selected-context exclusion23, not the historical weaker E15 full24 interface, is used at start=q,current=q. Its room q+1<E is exactly the retained p+2<E. No premise is discarded.'},
        {'id': 'G06', 'finding': 'Exactly the U12 row is removed. The five survivors are strict U11/Q9, selected U13/Q10, selected U13/Q11, selected U13/Q14, and strict U14/Q9, with their actual T/R values preserved.'},
        {'id': 'G07', 'finding': 'Each position assertion follows logically: Q9 cannot equal the chosen non9 selected value, while any earlier Q10/11/14 contradicts the same Q9 prefix. This preserves all equality alternatives.'},
        {'id': 'G08', 'finding': 'Under the further Uq14 guard, the inherited row supplies actual next low110/back001 at r=q+1, plus E_q8/back0 or E_q17/back1. Neither alias is silently selected.'},
        {'id': 'G09', 'finding': 'The exact growing identity rewrites to U_r=output(E,r)+8-oldBack+nextBack. With oldBack0 or1 it implies U_r≥7. For U_r7, actual low1 and inner bit give T_r15 or16, contradicting actual T-back0. Thus U_r≥8.'},
        {'id': 'G10', 'finding': 'The admitted lower-eight point15 is applied with the exact same u,L,r and low110/back001. All U/T/R/Q=9 and all six outgoing cuts are returned literally; no point table is reproved.'},
        {'id': 'G11', 'finding': 'Matched E growth at r with d8,c1 retains E_r1/back0/nextlow0 or E_r10/back1/nextlow1. It does not claim return to E8/17 or a closed recurrence.'},
        {'id': 'G12', 'finding': 'q<selected gives r≤selected, and Q_r9 makes r<selected. Therefore the Nat selected-distance strictly decreases from p to r=p+2 without underflow ambiguity.'},
        {'id': 'G13', 'finding': 'The original room supplies r<E. If r+1=E, L=E+1 implies L-1-r=1, so admissible symmetry identifies U_r with U1=7, contradicting U_r9. Hence r+1<E is derived, without selected<E.'},
        {'id': 'G14', 'finding': 'Sixteen helper declarations are byte-identical to complete retained origin sources. New helpers only project existing disjunctions, selected order, reflection indices and room; no additional scalar census is used.'},
        {'id': 'G15', 'finding': 'The complete generic audit is independently expanded from the exact new definitions and imported row/ancestor definitions. All 29 binders, five survivor arms and full inherited six-row profile match.'},
        {'id': 'G16', 'finding': 'Only the seven supplied tuples are numerically checked, nine equations each. This confirms their correlations and does not claim global orbit realization or independently exhaust unlisted assignments.'},
        {'id': 'G17', 'finding': 'The frozen pending supplier metadata is historical. Genuine Root admission250 now binds the exact physical point/core/exclusion sources, separately from this new source-only review.'},
        {'id': 'G18', 'finding': 'The new module remains uncompiled by this review. The checked proof composition and source/API verdict are not a Lean kernel acceptance or a whole P196 result.'},
    ]
    actual_findings = [
        {'id': 'A01', 'finding': 'All 13 original actual196 arguments are byte-identical to the independently reviewed U13 parent. The new U14 guard occurs only inside the conclusion at the retained stop.'},
        {'id': 'A02', 'finding': 'Replacing the one appended successor profile with the old tail gives the exact whole parent public type. The inverse on the full audit including its import and endpoint name is byte-exact.'},
        {'id': 'A03', 'finding': 'The complete older F→A→E→U histories, canonical witnesses, width relations and original carry clocks remain present. No predecessor relation is inferred or discarded.'},
        {'id': 'A04', 'finding': 'The same x,r,n,selected and pairCount are retained. The proof returns all earlier exits, points, parent stop, ordered pair history, first ancestor, U12 result and U13 result before adding the new implication.'},
        {'id': 'A05', 'finding': 'The actual hp still equals [1,7,15,11,6,14]. Two List.cons projections supply U1=7 internally; no new actual-domain room or prefix guard is introduced.'},
        {'id': 'A06', 'finding': 'Under strict p<selected and Up14, the exact retained terminal table gives low110/back101. The selected-equality branch is ruled out only inside this local implication and remains in the outer parent.'},
        {'id': 'A07', 'finding': 'The same parent supplies p+2<E. The paired stop frame at k+2*pairCount supplies previous E8/17 and its matching low carry after the exact p-1 index identity.'},
        {'id': 'A08', 'finding': 'The actual canonical E witness yields Admissible E(columnSum e E), while original hLE,heg,heu and hcU/T/R supply the same generic clocks and row relation.'},
        {'id': 'A09', 'finding': 'A copied original 11-field selected certificate provides the non9 selected value and complete Q9 prefix. k≤p<j transports that prefix to every required generic index without changing selected.'},
        {'id': 'A10', 'finding': 'The single 29-argument generic call is checked in exact order, including all six projected cuts and the derived room/prefix. No additional point theorem is reproved in the actual wrapper.'},
        {'id': 'A11', 'finding': 'The new audit fragment is independently generated by substituting the exact actual E row and stop into the fully expanded generic result. Its full parent portion is inverse-exact, not a truncated restatement.'},
        {'id': 'A12', 'finding': 'The inherited audit namespaces, including UniformNineRun for alternatingPhase, are retained. The whole audit contains one full example and the exact endpoint axiom query.'},
        {'id': 'A13', 'finding': 'All five current successor rows, both returned E1/E10 aliases, and the strict/equality distinction remain in the actual conclusion. The U11 branch is not advanced by this result.'},
        {'id': 'A14', 'finding': 'The added returned all-nine point and rank decrease do not replace the original first-U-non9 witness or prove recurrence. All prior selected and pair records remain authoritative.'},
        {'id': 'A15', 'finding': 'The retained actual U13 parent is source-reviewed byte-for-byte. This review adds no unverified claim about native admission of the new generic or actual module.'},
        {'id': 'A16', 'finding': 'All exact raw source, audit, metadata, parent/context and provenance bodies are included in the compressed reproducible input envelope. The checker needs no network, original acquisition or native executable.'},
        {'id': 'A17', 'finding': 'Current Root250 physical-supplier admission is separately bound by its genuine immutable record. Earlier pending fields are retained as freeze-time history and not silently edited.'},
        {'id': 'A18', 'finding': 'No source correction is identified in the reviewed pair. This is a complete independent source/API/math review, with Lean compilation and whole-type native audit still separate.'},
    ]
    report_common = {
        'schema': 'p196-independent-paired-fourteen-successor-source-review-v1',
        'status': 'PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY',
        'reviewer': '/root/direct196_frontier', 'source_author': '/root/support_witness_lean',
        'complete_inputs': {'envelope': pin(input_bytes), 'uncompressed': pin(raw)},
        'current_supplier_admission': {'pin': pin(I['admission250']), 'commit': '725b5f317d1b1c50a87846c07d39d4296ed045f0',
            'publication_receipt': '264adf7f0303a4338557466f9b30044593dd6bc6', 'acceptance_authority': 'Root only'},
        'source_correction_required': False,
        'reviewer_harness_history': {
            'prior_DATA_run': 'Stopped at a reviewer header-parser assertion before any verdict or report was produced.',
            'cause': 'The actual public conclusion contains let := expressions; the first draft used first := rather than the theorem proof delimiter := by.',
            'correction': 'The extractor now uses := by for theorem headers and := for definition headers. No source/audit/body was changed.',
            'original_checker': {'bytes': 40615, 'sha256': '078727cfa44cdc8723b98ec1bf421f4621e129d9067ab773adffbbe97d8944b0', 'git_blob': 'ed71edb39e0e18a06d089a357dbca0e1471313a9'},
            'complete_history_artifact': 'REVIEWER_HISTORY.json'},
        'execution': {'kind': 'portable Python DATA validation', 'native_executions': 0,
            'provider_original_acquisitions': 0, 'ref_mutations': 0, 'object_bytes_rechecked': False,
            'author_builder_executed': False, 'scalar_assignment_search': False,
            'limitation': 'Static mathematical/API review and exact text/data validation are not Lean compilation or a new theorem admission.'},
    }
    reports = {}
    for scope, findings in [('generic', generic_findings), ('actual', actual_findings)]:
        reports[scope] = {**report_common, 'scope': scope, 'packet': pin(I[scope+'_packet']),
            'module': MD[scope]['module'], 'source': pin(S[scope]), 'audit': pin(AU[scope]),
            'full_endpoint_count': 1, 'argument_counts': [len(HS[scope]['names'])],
            'check_count': len(C[scope]), 'checks': C[scope],
            'finding_count': len(findings), 'findings': findings,
            'full_endpoint_table': [{'name': N[scope], 'argument_names': HS[scope]['names'],
                'argument_count': len(HS[scope]['names']), 'complete_source_type': H[scope],
                'complete_expanded_audit_type_pin': pin(EP[scope]['full_expanded_type']),
                'complete_audit_input': scope+'_packet.files.ImportedAudit.lean.txt.content'}],
            'complete_new_public_proof': declaration(S[scope], N[scope]).split(':= by', 1)[1],
            'supplier_table': supplier_table if scope == 'generic' else [{'name': gn, 'source': pin(S['generic']), 'argument_count': 29}],
            'supplied_row_equations': supplied_rows if scope == 'generic' else None,
            'parent_retention': {'source': pin(parent_source), 'audit': pin(parent_audit),
                'entire_type_inverse_exact': True, 'entire_audit_inverse_exact': True,
                'same_selected': True, 'same_pairCount': True, 'older_F_retained': True} if scope == 'actual' else None}
    output = Path(args.output_dir)
    output.mkdir(parents=True, exist_ok=True)
    for scope, report in reports.items():
        dest = output/(scope+'_review.json')
        dest.write_text(json.dumps(report, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')
    summary = {'status': 'PASS', 'native_executions': 0,
        'generic': {'checks': len(C['generic']), 'findings': len(generic_findings), **pin((output/'generic_review.json').read_bytes())},
        'actual': {'checks': len(C['actual']), 'findings': len(actual_findings), **pin((output/'actual_review.json').read_bytes())}}
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()
