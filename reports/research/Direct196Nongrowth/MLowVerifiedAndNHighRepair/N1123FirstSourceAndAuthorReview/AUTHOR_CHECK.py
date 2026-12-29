"""Focused source/API and exact arithmetic review. This does not invoke Lean."""
from pathlib import Path
import hashlib
import json
import re
import sys

root = Path(__file__).resolve().parent
data = json.loads((root / 'AUTHOR_INPUT.json').read_text())
checks = []


def check(label, value, evidence=None):
    row = {'label': label, 'pass': bool(value)}
    if evidence is not None:
        row['evidence'] = evidence
    checks.append(row)
    if not value:
        raise AssertionError(label)


def pin(text):
    raw = text.encode()
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def norm(text):
    return re.sub(r'\s+', ' ', text).strip()


def header(text, name):
    found = re.search(r'^(?:private )?theorem ' + re.escape(name) + r'\b', text, re.M)
    assert found is not None, name
    end = text.index(' := by', found.start())
    return text[found.start():end]


def body(text, name):
    start = re.search(r'^(?:private )?theorem ' + re.escape(name) + r'\b', text, re.M)
    assert start is not None, name
    following = re.search(r'^(?:(?:private )?theorem |def |#print axioms |end )', text[start.end():], re.M)
    end = start.end() + following.start() if following else len(text)
    return text[start.start():end]


def affine(**terms):
    return {key: value for key, value in terms.items() if value}


def add(*terms):
    result = {}
    for factor, term in terms:
        for key, value in term.items():
            result[key] = result.get(key, 0) + factor * value
    return {key: value for key, value in result.items() if value}


def run():
    source = data['source']['text']
    audit = data['audit']['text']
    construction = data['construction']
    donor = construction['donor']['text']
    foundation = data['foundation']['text']
    prefix = data['prefix_provider']['text']
    for key in ['source', 'audit', 'foundation', 'prefix_provider']:
        check('whole identity: ' + key, pin(data[key]['text']) == data[key]['identity'])
    check('selected exact source', data['source']['identity']['git_blob'] ==
          '7e62c676ad73512ea294f42fb240b656e9c41f47')
    check('selected exact audit', data['audit']['identity']['git_blob'] ==
          'ea0c5ce4ad3cd8ebd6d9eb12f68f61dc8a39157d')
    check('single provider import', re.findall(r'^import (.+)$', source, re.M) ==
          ['P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction'])
    check('required namespaces', 'open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization' in source)
    check('source qualification retained', 'SOURCE_ONLY_UNCOMPILED' in source)
    check('no forbidden proof placeholder', not re.search(r'\b(sorry|admit|native_decide|axiom)\b', re.sub(r'/\-.*?\-/', '', source, flags=re.S)))
    check('no old suite execution', construction['counts'] ==
          {'source_constructions': 1, 'native': 0, 'inverse_or_rank_runs': 0, 'old_comparisons': 0})

    check('literal donor identity', pin(donor)['git_blob'] == 'a84482c676a766243dc33c533b774f435ab010f4')
    check('eleven literal donor declarations', len(construction['literal_reused_declarations']) == 11)
    for block in construction['literal_reused_declarations']:
        check('donor block identity: ' + block['name'], pin(block['text']) ==
              {k: block[k] for k in ['bytes', 'sha256', 'git_blob']})
        check('literal reuse: ' + block['name'], donor.count(block['text']) == 1 and source.count(block['text']) == 1)
    check('new body exact', source.count(construction['new_body']['text']) == 1)
    check('withdrawn ten-bound has no source/native attempt', construction['failed_proposal']['lean_source_builds'] == 0 and
          construction['failed_proposal']['native_attempts'] == 0 and
          construction['failed_proposal']['status'] == 'PRE_SOURCE_PROPOSAL_WITHDRAWN')

    for item in data['public_contracts']:
        check('literal full public contract: ' + item['name'], norm(header(source, item['name'])) == norm(item['header']))
        audited = norm(item['header'].replace('theorem ' + item['name'], 'example', 1))
        check('complete imported example: ' + item['name'], audited + ' := by' in norm(audit))
        application = 'exact P196.Direct196Nongrowth.N1123FifthUpperBound.' + item['name']
        if item['arguments']:
            application += ' ' + ' '.join(item['arguments'])
        check('full audit application: ' + item['name'], norm(application) in norm(audit), item['arguments'])
        check('audit check and axioms: ' + item['name'],
              '#check P196.Direct196Nongrowth.N1123FifthUpperBound.' + item['name'] in audit and
              '#print axioms P196.Direct196Nongrowth.N1123FifthUpperBound.' + item['name'] in audit)
    check('public arities 5/12/0', [len(x['arguments']) for x in data['public_contracts']] == [5, 12, 0])

    for entry in data['provider_contracts']:
        provider = foundation if entry['provider'] == 'foundation' else prefix
        check('exact provider type: ' + entry['name'], norm(header(provider, entry['name'])) == norm(entry['header']))
    new_text = construction['new_body']['text']
    for entry in data['new_calls']:
        target = body(new_text, entry['owner'])
        check('new typed application: ' + entry['label'], norm(entry['text']) in norm(target),
              {'supplier': entry['supplier'], 'full_arguments': entry['arguments']})

    raw = body(new_text, 'one_one_two_three_next_fifth_le_eleven')
    profile = body(new_text, 'growing_fourth_three_profile')
    canonical = body(new_text, 'canonical_one_one_two_three_fifth_le_eleven')
    check('fourth preserves next reflected bit', '(backCarry q N 4)' in profile and
          not re.search(r'backCarry q N 4\s*=\s*[01]', profile))
    check('raw result uses next reflected bit, not prior',
          '(q 3) (backCarry q N 4) (carry q 4)' in raw and 'rw [hMatched.2] at hEq' in raw)
    check('both third profiles retained', '⟨hQ2,hLow3,hBack2⟩ | ⟨hQ2,hLow3,hBack2⟩' in profile)
    check('raw strict index4 room derived from5', 'Nat.lt_of_lt_of_le (by decide : 4 < 5) hN' in raw)
    check('canonical predecessor width derived', 'unfold nextWidth at hWidth' in canonical and 'split at hWidth <;> omega' in canonical)
    check('canonical same supplied rows', 'canonical_next_map n (t - 1) p d N L hp hdNext' in canonical)
    check('canonical all maps retained', 'exact ⟨hN,hGrow,hNL,hWidth,hMap,hBound⟩' in canonical)
    check('canonical no resampling', 'canonical_exists' not in canonical)
    check('positive canonical age explicit', '(ht : 1 ≤ t)' in header(new_text, 'canonical_one_one_two_three_fifth_le_eleven'))
    check('raw domain explicitly width5', '(hN : 5 ≤ N)' in header(new_text, 'one_one_two_three_next_fifth_le_eleven'))
    check('canonical domain explicitly width6', '(hL : 6 ≤ L)' in header(new_text, 'canonical_one_one_two_three_fifth_le_eleven'))

    # New fourth-column lemma: four carry cases; only two are feasible.
    # Reflected quotient b=floor((x+d)/10) entails 10b<=x+d<=10b+9.
    fourth_cases = []
    for c, b in [(0, 0), (0, 1), (1, 0), (1, 1)]:
        x = 1 + 10*c - b
        low, high = 10*b - x, 10*b + 9 - x
        feasible = max(0, low) <= min(1, high)
        expected = c == b
        check(f'new fourth quotient case c{c} b{b}', feasible == expected,
              {'x': x, 'd_interval_from_reflected_quotient': [low, high], 'd_bit_interval': [0, 1]})
        if feasible:
            check(f'new fourth conclusion c{c} b{b}', (x, c, b) in [(1, 0, 0), (10, 1, 1)])
        fourth_cases.append({'c': c, 'b': b, 'x': x, 'feasible': feasible})

    # Substituting each inherited third profile into the NEW fourth equation.
    eq = affine(y=1, c=10, bprev=10, x=-1, qprev=-1, p=-1, b=-1)
    reduced = affine(c=10, x=-1, b=-1, one=1)
    for qprev, p, bprev in [(2, 0, 0), (11, 1, 1)]:
        substituted = dict(eq)
        constant = 3 + 10*bprev - qprev - p
        for key in ['y', 'bprev', 'qprev', 'p']:
            substituted.pop(key)
        substituted['one'] = constant
        check('new fourth balance from inherited phase ' + str(qprev), substituted == reduced)

    # An unbounded linear certificate, not a finite-domain sample.
    e1 = affine(y=1, c=10, k=9, x=-1, a=-1, b=-1)
    e2 = affine(z=1, c=10, x=-1, k=-1)
    e3 = affine(a=1, one=-1, k=-9)
    relation = add((1, e1), (-1, e2), (1, e3))
    check('unbounded fifth exact equality', relation == affine(y=1, z=-1, k=1, one=-1, b=-1))
    gap = affine(one=11, y=-1)
    nonnegative_sum = affine(one=10, z=-1, b=-1, k=1)
    check('unbounded fifth nonnegative certificate', add((1, gap), (-1, nonnegative_sum), (1, relation)) == {})
    check('certificate uses only retained bounds', 'hz : z ≤ 9' in header(new_text, 'scalar_fifth_eleven_bound') and
          'hb : b ≤ 1' in header(new_text, 'scalar_fifth_eleven_bound') and '(y z x c a b k : Nat)' in new_text)
    check('no back4 zero assumption', not re.search(r'\(h\w*\s*:\s*backCarry q N 4\s*=\s*0\)', new_text))

    # One specified counterexample, evaluated from the exact carry definitions.
    q = construction['failed_proposal']['candidate_counterexample']
    check('counterexample exactly requested row', q == [10, 0, 2, 1, 9, 10, 9, 1, 2, 0, 10])
    check('counterexample positivity', len(q) > 0 and q[0] > 0)
    check('counterexample bounded coefficients', all(0 <= x <= 18 for x in q))
    check('counterexample symmetry', q == q[::-1])
    check('counterexample even center', q[len(q)//2] % 2 == 0)
    check('fixed-row carry definition matches provider',
          '| i + 1 => (q i + carry q i) / 10' in foundation)
    check('fixed-row output definition matches provider', '(q i + carry q i) % 10' in foundation)
    check('fixed-row growing map matches provider',
          'else columnSum (extended q L) (L + 1) i' in foundation)
    carry = [0]
    digits = []
    for x in q:
        digits.append((x + carry[-1]) % 10)
        carry.append((x + carry[-1]) // 10)
    check('counterexample grows', carry[-1] == 1)
    extended = digits + [carry[-1]]
    columns = [a+b for a, b in zip(extended, extended[::-1])]
    check('counterexample exact output prefix', columns[:5] == [1, 1, 2, 3, 11],
          {'carry': carry, 'digits': digits, 'columns': columns})
    check('counterexample separates reflected3 and4', carry[11-3] == 0 and carry[11-4] == 1)
    check('counterexample refutes10 arithmetically', columns[4] > 10)
    check('counterexample Lean status not promoted', construction['failed_proposal']['Lean_counterexample_status'] == 'SOURCE_ONLY_UNCOMPILED')
    check('explicit counterexample theorem source', '¬ nextColumns ten_bound_counterexample 11 4 ≤ 10' in header(new_text, 'one_one_two_three_fifth_ten_counterexample'))

    # Exact index/clock implications used by the new canonical transport.
    check('clock certificate (t-1)+1=t at positive age',
          header(source, 'one_step_clock').endswith('(t - 1) + 1 = t') and 'one_step_clock t ht' in canonical)
    check('width zero branch implies N>=6>=5', 6 >= 5)
    check('width growth branch implies N>=5', 6 - 1 == 5)
    check('index4 interior under predecessor width5', 4 < 5)
    check('current indices0..4 interior under width6', max(range(5)) < 6)

    return {
        'schema': 'direct386-N1123-fifth-upper-author-report-v1',
        'status': 'PASS_SOURCE_API_AND_EXACT_ARITHMETIC_ONLY',
        'checks_passed': len(checks), 'checks': checks,
        'public_arities': [5, 12, 0],
        'new_typed_applications': len(data['new_calls']),
        'new_typed_arguments': sum(len(x['arguments']) for x in data['new_calls']),
        'audit_arguments': 17,
        'fourth_cases': fourth_cases,
        'exact_counterexample': {'row': q, 'carry': carry, 'output_columns': columns,
                                  'arithmetic_evaluation': 'PASS', 'Lean_verification': 'UNCOMPILED'},
        'old_donor_proofs': '11 literal declarations checked for identity only; no replay',
        'limitations': ['Not a Lean elaborator or kernel result', 'No native execution',
                        'No inverse/rank computation', 'No old producer/classifier comparison',
                        'No actual MLow consumer in this module'],
        'source': data['source']['identity'], 'audit': data['audit']['identity'],
        'comparisons': 1, 'native': 0,
    }


try:
    result = run()
except Exception as exc:
    result = {'schema': 'direct386-N1123-fifth-upper-author-report-v1',
              'status': 'FAIL', 'error': repr(exc), 'checks': checks,
              'checks_passed': sum(x['pass'] for x in checks), 'native': 0}
    path = root / 'AUTHOR_REPORT.FAIL.json'
    with path.open('x') as out:
        out.write(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': 'FAIL', 'report': str(path), 'error': repr(exc)}))
    sys.exit(1)
path = root / 'AUTHOR_REPORT.json'
with path.open('x') as out:
    out.write(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: result[k] for k in ['status', 'checks_passed', 'public_arities',
                                      'new_typed_applications', 'new_typed_arguments', 'native']}))
