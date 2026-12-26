"""Reproduce the source-only U4/Q9 classification packet. No Lean process is run."""
from pathlib import Path
import ast
import hashlib
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFourNineFollowing'
PARENT = 'P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun'
NAME = 'same_rows_swapped_r_four_nine_following'
ENDPOINT = MOD + '.' + NAME
SOURCE_NAME = 'ElevenSixFourteenSwappedRFourNineFollowing.lean.txt'
FRAGMENTS = [
    'PROFILES.lean.txt', 'SCALAR.lean.txt', 'PHYSICAL.lean.txt',
    'ODD_OUTGOING.lean.txt', 'F_CENTER.lean.txt', 'A_AND_CENTER.lean.txt',
    'FOLLOWING.lean.txt', 'PUBLIC_ENDPOINT.lean.txt',
]


def pin(raw):
    b = raw.encode('utf-8') if isinstance(raw, str) else raw
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def dump(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def context(name, upstream, expected):
    target = ROOT / 'context' / name
    raw = target.read_text() if target.exists() else upstream.read_text()
    assert pin(raw)['sha256'] == expected, name
    target.parent.mkdir(exist_ok=True)
    target.write_text(raw)
    return raw


def atom(s, p):
    while s[p].isspace():
        p += 1
    start = p
    if s[p] == '(':
        level = 0
        while p < len(s):
            level += (s[p] == '(') - (s[p] == ')')
            p += 1
            if level == 0:
                return s[start:p], p
        raise AssertionError('Unclosed argument')
    m = re.match(r"[A-Za-z_][A-Za-z0-9_']*|[0-9]+", s[p:])
    assert m, s[p:p+100]
    return m.group(), p + len(m.group())


def expand(raw, definitions):
    rx = re.compile(r'\b(' + '|'.join(sorted(definitions, key=len, reverse=True)) + r')\b')
    used = []
    while m := rx.search(raw):
        assert len(used) < 500, 'Expansion did not terminate'
        d = definitions[m.group()]
        args, end = [], m.end()
        for _ in d['parameters']:
            a, end = atom(raw, end)
            args.append(a)
        body = '(\n' + ''.join('let ' + p + ' := ' + a + ';\n'
                               for p, a in zip(d['parameters'], args))
        body += re.sub(r'^(\s*let [^\n]+)$', r'\1;', d['body'], flags=re.M) + '\n)'
        used.append({'name': m.group(), 'arguments': args})
        raw = raw[:m.start()] + body + raw[end:]
    return raw, used


def balanced(raw):
    pairs = {'(': ')', '[': ']', '{': '}', '⟨': '⟩'}
    stack = []
    for c in raw:
        if c in pairs:
            stack.append(pairs[c])
        elif c in pairs.values():
            if not stack or stack.pop() != c:
                return False
    return not stack


generic = context('SwappedRNineRun.lean.txt',
    BASE / 'swapped_r_nine_run/ElevenSixFourteenSwappedRNineRun.lean.txt',
    'b152915a56d9e3a3963c3b0df4547edf98c01955965d82bb2538b5981dd16446')
generic_meta = context('SwappedRNineRun.ENDPOINTS.json',
    BASE / 'swapped_r_nine_run/ENDPOINTS.json',
    'e2e082009f52964f45c41726020f43cf48c7c9fab85c81d1789f78af9d3d3de8')
generic_expansions = context('SwappedRNineRun.TYPE_EXPANSIONS.json',
    BASE / 'swapped_r_nine_run/TYPE_EXPANSIONS.json',
    '0b253c4bae6415e536cac55d102c06f728ce321f32a2d17d1fdeeb4fbd56d372')
ordinary = context('OrdinaryNinePrefix.accepted.lean.txt',
    BASE / 'original_ordinary_prefix_r1_5509/actual_source.lean.txt',
    '701aa35aeeb9f470d92f6257930117f9adcd34041a5c8505bc6d4b45e930ec8b')
foundation = context('Foundation.accepted.lean.txt',
    BASE / 'verification_route/accepted_foundation_api.lean.txt',
    'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')
guard_path = ROOT / 'lean_source.py'
if not guard_path.exists():
    guard_path.write_text((BASE / 'swapped_r_five_return/lean_source.py').read_text())
assert pin(guard_path.read_bytes())['sha256'] == '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
spec = importlib.util.spec_from_file_location('four_next_source_guard', guard_path)
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)

symbolic_raw = (ROOT / 'SYMBOLIC_PACKET.json').read_text()
assert pin(symbolic_raw) == {
    'bytes': 31239,
    'sha256': '5cf3abc33a04b6f7c3c7f3f3a0808fd6794beff1fe133c6e863727e0d6a2a028',
    'git_blob': 'e50e04df23ef4a9d08ff7ef422e41be6e3261f6c'}
symbolic = json.loads(symbolic_raw)
for n, raw in symbolic['files'].items():
    assert pin(raw) == symbolic['file_pins'][n], n
assert (ROOT / 'PROSPECTIVE_DERIVATION.md').read_text() == symbolic['files']['modified_four_next/PROSPECTIVE_DERIVATION.md']
assert (ROOT / 'SUPPLIED_ROW_SUBSTITUTIONS.json').read_text() == symbolic['files']['modified_four_next/SUPPLIED_ROW_SUBSTITUTIONS.json']

start = generic.index('private theorem back_equation ')
end = generic.index('private theorem middle_phase_of_nine ', start)
helpers = generic[start:end]
assert re.findall(r'^private theorem (\w+)', helpers, re.M) == ['back_equation', 'growth_identity']
(ROOT / 'COPIED_HELPERS.lean.txt').write_text(helpers)
fragments = {n: (ROOT / n).read_text() for n in FRAGMENTS}
profiles = fragments['PROFILES.lean.txt']
public = fragments['PUBLIC_ENDPOINT.lean.txt']
opens = (
    'open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\n'
    'open DecimalPrefixObstruction\n'
    'open ' + PARENT + '\n'
    'open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix\n'
    'set_option autoImplicit false\n'
    'set_option Elab.async false\n'
    'set_option maxRecDepth 100000\n'
    'set_option maxHeartbeats 4000000\n\n')
prelude = (
    'import ' + PARENT + '\n\n'
    '/-! The following column after the modified U4/Q9 exit.\n'
    'The SAME first-exit witness and every old profile remain in the endpoint.\n'
    'Six correlated outgoing rows leave one possible new odd-center U5/Q1 family,\n'
    'with seven necessary SAME F profiles. No realization or earlier F producer is asserted. -/\n'
    'namespace ' + MOD + '\n' + opens)
sections = [{'label': 'prelude', 'text': prelude},
            {'label': 'copied_helpers', 'text': helpers + '\n'}]
sections += [{'label': n, 'text': fragments[n]} for n in FRAGMENTS]
sections += [{'label': 'axiom_audit_and_namespace_end',
              'text': '#print axioms ' + NAME + '\n\nend ' + MOD + '\n'}]
source = ''.join(x['text'] for x in sections)

original_type = public.split('theorem ' + NAME + '\n', 1)[1].split(' := by\n', 1)[0]
parent_type = generic.split('theorem same_rows_swapped_r_first_exit\n', 1)[1].split(' := by\n', 1)[0]
premises = original_type.split(' :\n', 1)[0]
parent_premises = parent_type.split(' :\n', 1)[0]
arguments, p = [], 0
while p < len(premises):
    while p < len(premises) and premises[p].isspace():
        p += 1
    if p == len(premises):
        break
    group, p = atom(premises, p)
    assert group[0] == '(' and group[-1] == ')'
    arguments += group[1:-1].split(':', 1)[0].split()

definitions = json.loads(generic_expansions)['definitions']
new_names = ['FourNineFollowingTuples', 'FourNineEProfile', 'FourNineFCenterFamilies',
             'FourNineOddCenterProfile', 'FourNineFollowingProfile']
profile_declarations = []
for block in re.split(r'(?=^def )', profiles, flags=re.M):
    if not block.strip():
        continue
    declaration = block.rstrip()
    name = re.match(r'def (\w+)', declaration).group(1)
    prefix, body = declaration.split(' : Prop :=\n', 1)
    parameters = []
    for g in re.findall(r'\(([^()]*)\)', prefix):
        parameters += g.split(':', 1)[0].split()
    definitions[name] = {'parameters': parameters, 'body': body,
                         'declaration': declaration}
    profile_declarations.append(name)
expanded, replacements = expand(original_type, definitions)
expanded = re.sub(r'(?<![\w.])alternatingPhase\b', PARENT + '.alternatingPhase', expanded)
audit_header = 'import ' + MOD + '\n' + opens
example = 'example\n' + expanded + ' := by\n  exact ' + ENDPOINT + ' ' + ' '.join(arguments) + '\n'
audit = audit_header + example + '\n#print axioms ' + ENDPOINT + '\n'
meta = {
    'module': MOD, 'imports': [PARENT], 'endpoints': [ENDPOINT],
    'audit_layout': 'batched', 'audit_header': audit_header,
    'type_examples': [example], 'source': pin(source), 'audit': pin(audit),
    'status': 'SOURCE_ONLY_SAME_WITNESS_U4_Q9_FOLLOWING_SIX_ROWS_SEVEN_F_FAMILIES',
    'independent_source_review': None, 'canonical_native_receipt': None,
}
(ROOT / SOURCE_NAME).write_text(source)
(ROOT / 'ImportedAudit.lean.txt').write_text(audit)
dump('ENDPOINTS.json', meta)
dump('TYPE_EXPANSIONS.json', {
    'definitions': definitions, 'original_type': original_type,
    'parent_first_exit_type': parent_type, 'expanded_type': expanded,
    'replacements': replacements, 'arguments': arguments})

checks = []


def check(name, condition):
    checks.append({'name': name, 'passed': bool(condition)})


for n, raw in symbolic['files'].items():
    check('pinned symbolic input ' + n, pin(raw) == symbolic['file_pins'][n])
check('full pinned parent source', pin(generic)['bytes'] == 51722)
check('full pinned accepted ordinary-prefix source', pin(ordinary)['bytes'] == 3782)
check('full pinned accepted Foundation API source', pin(foundation)['bytes'] == 218799)
check('one direct existing import', guard.imports(source) == [PARENT])
check('only one public theorem endpoint', re.findall(r'^theorem (\w+)', source, re.M) == [NAME])
check('five intended Prop definitions', profile_declarations == new_names)
decls = re.findall(r'^(?:private )?(?:theorem|def) (\w+)', source, re.M)
check('unique declaration names', len(decls) == len(set(decls)))
check('exact two helper bodies copied from parent', helpers in generic and helpers in source)
check('helper split preserves declaration order', helpers.index('back_equation') < helpers.index('growth_identity'))
check('no other copied private helper', len(re.findall(r'^private theorem ', helpers, re.M)) == 2)
check('exact original public premise text', premises == parent_premises)
check('complete original result retained as literal prefix', original_type.startswith(parent_type + ' ∧\n'))
check('same first-exit theorem called exactly once', public.count('same_rows_swapped_r_first_exit ') == 1)
check('same witness returned without substitution', 'refine ⟨r,hr,hFrameR,hExitR,hBefore,hPoints,hBoundary,?_⟩' in public)
check('new conclusion conditional on U4 and Q9',
      '(u (i+r+1)=4 →\n        nextColumns (nextColumns (nextColumns u L) L) L (i+r+1)=9 →' in original_type)
check('old terminal remains before new implication',
      original_type.index('OddCenterExitProfile') < original_type.index('FourNineFollowingProfile'))
check('old Q1 excluded only inside appended Q9 proof',
      public.index('intro hU4 hQ9') < public.index('have hQOne'))
check('old last point supplied at same r', '(hPoints r (by omega)) hU4 hQ9' in public)
check('no new carry choices in public premise', not any(x in premises for x in ['eta', 'theta', 'phi', 'delta', 'gamma']))
check('no producer-to-F assumption added', 'hProducer' not in premises and 'GrowingBoundary' not in source)
check('no orbit or pre-F inversion in source', not re.search(r'\borbit\b|preimage|inverse_query', guard.strip(source)))
check('no assignment enumeration in source', not re.search(r'#eval|native_decide|interval_cases|List\.range|Finset\.range|decide\b', guard.strip(source)))
check('no new recursive induction', not re.search(r'\binduction\b', guard.strip(source)))
check('native limits remain original options', 'set_option maxHeartbeats 4000000\n' in source and 'set_option maxRecDepth 100000\n' in source)

step = fragments['FOLLOWING.lean.txt']
physical = fragments['PHYSICAL.lean.txt']
odd = fragments['ODD_OUTGOING.lean.txt']
fcenter = fragments['F_CENTER.lean.txt']
acenter = fragments['A_AND_CENTER.lean.txt']
scalar = fragments['SCALAR.lean.txt']
for s in ['carry u j=0', 'carry u (L-j)=0', 'carry T j=0',
          'carry T (L-j)=1', 'carry R j=1', 'carry R (L-j)=0']:
    check('following entry uses actual ' + s, s in step)
check('retained complete incoming A/E profile', 'hFourIncoming hU4' in step and 'hBefore,hAtMost,hFour' in step)
check('ordinary-prefix offset is one', 'hSmall hPorts 1 hjL' in step)
check('ordinary-prefix interval is exactly the prior Q9', 'have hEq : n=v := by omega\n      subst n\n      exact hQ9' in step)
check('ordinary full ports and step profile returned', 'hNext.1,hNext.2' in step)
check('following room derived internally', 'have hAtMost : j≤A/2 := by dsimp [j,v]; omega' in step)
check('Q admissibility from three actual next transitions', step.count('NormalizationBridge.admissible_next') == 3)
check('three scalar reflected recurrences from actual rows', physical.count('back_equation ') == 4)
check('three actual NG emissions', physical.count('folded_emission_no_overflow') == 3)
check('scalar cutoff x>=4 uses SAME E growth', 'hULower : 4≤u j := by omega' in physical and 'growth_identity e E j' in physical)
check('all next reflected bits carry-bounded', all('carry_bounded ' + n + ' ' in physical for n in ['u','T','R','e']))
check('next low cuts are actual recurrences', all(s in physical for s in [
    'carry u (j+1)=u j/10', 'carry T (j+1)=T j/10', 'carry R (j+1)=(R j+1)/10']))
check('scalar divides at the exceptional t9 boundary', 'by_cases hT9 : t=9' in scalar)
check('scalar divides at the exceptional r9 boundary', 'by_cases hR9 : r=9' in scalar)
check('scalar uses original Q five-value cover', 'rcases hCover with hQ0 | hQ1 | hQ2 | hQ4 | hQ9' in scalar)
check('E scalar retains bound and both recurrences', all(s in scalar for s in ['(hp : p≤18)', '(hBack : b=(p+c)/10)', '(hLow : ell=(p+1)/10)']))
check('E scalar only splits decimal threshold', 'by_cases hSmall : p≤8' in scalar)
check('even center uses exact reflected/low index collision', 'hIndex : L-(j+1)=j+1' in physical)
check('odd center derives SAME E reflection', 'he.2.2.2.1 (j+1) hjE' in odd)
check('odd center applies one even-growth and three odd-NG APIs', odd.count('even_center_overflow ') == 1 and odd.count('odd_center_no_overflow ') == 3)
check('odd center cuts use actual carry recursion', 'carry p (L-(j+1))=(p (j+1)+carry p (j+1))/10' in odd)
check('odd center retains U5 Q1', 'hu5,ht10,hr0,hq1' in odd)
check('odd center retains E0 or E9', 'hUC0,hTC0,hRC2,hQC4,hECases,hMirror' in odd)
check('A parity is actual Admissible center parity', 'ha.2.2.2.2 j hjA (by omega)' in acenter)
check('A phase proof retains temporary eighteen alias', '(k=5 ∧ a (j-1)=18 ∧ a j=0' in acenter)
check('A phase proof uses actual column and growth equations', 'column_equation a j' in acenter and 'growth_identity a A j' in acenter)
check('F j>=3 derived from same index and hi0', 'hfg hfa (by omega) hShort' in acenter and '(hi0 : 1≤i) (hJ : j=(i+1)+1)' in acenter)
check('F reflections use actual admissibility', fcenter.count('hf.2.2.2.1') == 2)
check('F center uses accepted even-growth API', 'even_center_overflow f j' in fcenter)
check('F previous growth uses same f->a map', 'rw [hfa (j-1) (by omega),hBackPrev,hBack,hPredPred]' in fcenter)
check('F actual delta bound retained', 'carry f (j-2)≤1' in profiles and 'hdelta := carry_bounded f F' in fcenter)
check('F actual delta recurrence retained', 'carry f (j-1)=(f (j-2)+carry f (j-2))/10' in profiles)
check('F scalar uses both actual outer recurrences', '(hEll : ell=(y+delta)/10)' in fcenter and '(hGamma : gamma=(y+b)/10)' in fcenter)
check('F classification uses central zero and ten separately', 'hZeroCases : aj=0' in fcenter and 'hDigit : (m+c)%10=5' in fcenter)
check('F eighteen exclusion follows same physical equations', '18+10*gamma=ell+y' in fcenter and '18+10*gamma=y+1' in fcenter)
check('F family fifth row alone selects delta', profiles.count('carry f (j-2)=0') == 1)
check('profile makes no universal center gap claim', 'j<A/2 ∨ (j=A/2 ∧ FourNineOddCenterProfile' in profiles)

supplied = json.loads((ROOT / 'SUPPLIED_ROW_SUBSTITUTIONS.json').read_text())
rows = supplied['rows']
frows = supplied['Frows']
check('six supplied outgoing rows retained', len(rows) == 6)
check('seven supplied F families retained', len(frows) == 7)
scalar_result = scalar.split('private theorem e_following_scalar', 1)[0].split(' :\n', 1)[1].split(' := by\n', 1)[0]
tuples_def = definitions['FourNineFollowingTuples']['body']
for idx, row in enumerate(rows, 1):
    x,t,r,q,eta,theta,phi,ul,tl,rl = row
    conditions = {
        'U reflected': (x+eta)//10 == 0,
        'T reflected': (t+theta)//10 == 1,
        'R reflected': (r+phi)//10 == 0,
        'U emission': t == x%10+(x+eta)%10,
        'T emission': r == t%10+(t+theta)%10,
        'R emission': q == (r+1)%10+(r+phi)%10,
        'U next low': ul == x//10,
        'T next low': tl == t//10,
        'R next low': rl == (r+1)//10,
        'ordinary Q cover': q in [0,1,2,4,9],
        'even-center mismatch': (eta,theta,phi) != (ul,tl,rl),
        'same scalar conclusion': f'x={x} ∧ t={t} ∧ r={r} ∧ q={q} ∧ eta={eta} ∧ theta={theta} ∧ phi={phi} ∧ ul={ul} ∧ tl={tl} ∧ rl={rl}' in scalar_result,
        'same physical conclusion': f'u j={x} ∧ T j={t} ∧ R j={r} ∧ Q j={q} ∧\n    carry u (L-(j+1))={eta} ∧ carry T (L-(j+1))={theta} ∧ carry R (L-(j+1))={phi} ∧\n    carry u (j+1)={ul} ∧ carry T (j+1)={tl} ∧ carry R (j+1)={rl}' in tuples_def,
    }
    for label, ok in conditions.items():
        check(f'supplied outgoing row {idx}: {label}', ok)
fdef = definitions['FourNineFCenterFamilies']['body']
for idx, row in enumerate(frows, 1):
    k,av,aj,m,y,ell,c,b = row
    gamma = (y+b)//10
    conditions = {
        'central low recurrence': c == (m+ell)//10,
        'next low recurrence': b == (m+c)//10,
        'actual center emission': aj == 2*((m+c)%10),
        'actual previous growth': av+10*gamma == (m+ell)%10+y+b,
        'retained phase and nine predecessor': k in [4,5] and av == 9,
        'same physical family': f'k={k} ∧ a j={aj} ∧ f (j-1)={m} ∧ f (j-2)={y} ∧\n      carry f (j-1)={ell} ∧ carry f j={c} ∧ carry f (j+1)={b} ∧ carry f (j+2)={gamma}' in fdef,
        'delta recurrence not arbitrarily strengthened': (ell == (y+0)//10 and ell != (y+1)//10) if idx == 5 else (10*ell <= y and y+1 < 10*(ell+1)),
    }
    for label, ok in conditions.items():
        check(f'supplied F family {idx}: {label}', ok)

for n in new_names:
    check('new definition appears literally in source: ' + n, definitions[n]['declaration'] in source)
for n, d in definitions.items():
    if n in new_names:
        continue
    origin = ordinary if n in ['OrdinaryNinePorts','OrdinaryNineStepProfile'] else generic
    check('inherited definition literal: ' + n, d['declaration'].strip() in origin)
check('every task Prop abbreviation expanded in audit', all(not re.search(r'\b'+re.escape(n)+r'\b', expanded) for n in definitions))
check('all original public arguments in order', example.endswith(' '.join(arguments) + '\n'))
check('one complete explicit imported example', len(re.findall(r'^example$', audit, re.M)) == 1)
check('one imported axiom query', len(re.findall(r'^#print axioms ', audit, re.M)) == 1)
check('single terminal LF in example', example.endswith('\n') and not example.endswith('\n\n'))
check('native audit renderer exact', audit == audit_header + '\n'.join(meta['type_examples']) + '\n' + ''.join('#print axioms '+n+'\n' for n in meta['endpoints']))
check('trimmed audit renderer exact', audit == audit_header + '\n\n'.join(s.rstrip() for s in meta['type_examples']) + '\n\n' + '\n'.join('#print axioms '+n for n in meta['endpoints']) + '\n')
check('source lexical exclusions', not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit lexical exclusions', not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
check('source delimiters balanced', balanced(guard.strip(source)))
check('audit delimiters balanced', balanced(guard.strip(audit)))
check('all profile function arguments have declared binders', len(arguments) == len(set(arguments)))
ast.parse(Path(__file__).read_text())
check('Python generator syntax parsed', True)

overlap = json.loads((ROOT / 'OVERLAP.json').read_text())
check('current direction issue505 recorded', overlap['issue'] == 505)
check('scope reads have complete bounded49 snapshot', overlap['comment_count'] == 49 and len(overlap['comments']) == 49)
check('current lane comment retained', 8076037049 in [int(c['id']) for c in overlap['comments']])
check('no new external announcement invented', overlap['no_external_post'] is True)
check('no native receipt fabricated', meta['canonical_native_receipt'] is None)
check('no independent reviewer fabricated', meta['independent_source_review'] is None)
failed = [c['name'] for c in checks if not c['passed']]
assert not failed, failed

activity = {
    'compiler_processes': 0, 'checker_processes': 0,
    'accepted_dependency_rebuilds': 0, 'generated_controller_executions': 0,
    'assignment_searches': 0, 'inverse_orbit_queries': 0, 'ref_mutations': 0,
    'canonical_acceptance_claim': False,
}
dump('AUTHOR_CHECKS.json', {
    'status': 'PASS_STATIC_CONSTRUCTION_AND_SUPPLIED_ROWS_ONLY_NATIVE_PENDING',
    'count': len(checks), 'checks': checks, 'source': pin(source), 'audit': pin(audit),
    'limits': 'Checks do not certify Lean elaboration, kernel replay, completeness of a finite search, or complete-word realization.',
    **activity})
dump('CONSTRUCTION.json', {
    'module': MOD, 'source_sections': sections,
    'source': pin(source), 'audit': pin(audit),
    'original_type': original_type, 'expanded_type': expanded,
    'parent_premises_exact': premises == parent_premises,
    'whole_parent_conclusion_prefix_exact': original_type.startswith(parent_type + ' ∧\n'),
    'copied_helpers': pin(helpers), 'profile_names': new_names,
})
inputs = json.loads((ROOT / 'INPUTS.json').read_text())
dump('PROVENANCE.json', {
    'status': 'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_NATIVE_PENDING',
    'author': 'verification_route', 'symbolic_derivation_author': 'direct196_frontier',
    'source': pin(source), 'audit': pin(audit),
    'dependencies': [inputs['parent'], inputs['ordinary_prefix']],
    'foundation_api': pin(foundation),
    'copied_private_helpers': {'names': ['back_equation','growth_identity'],
                               'pin': pin(helpers), 'source': pin(generic), 'body_changes': 0},
    'new_endpoint': ENDPOINT,
    'scope': 'Same first-exit witness plus conditional U4/Q9 following six rows, retained odd U5/Q1 center and seven necessary SAME F families.',
    'preserved': ['complete original premises', 'all previous run and point profiles',
                  'original odd Q1 terminal', 'actual delta recurrence',
                  'no extra producer-to-F', 'no complete-word realization claim'],
    'source_review': None, 'canonical_run': None,
    'construction_only': True, **activity})
names = [SOURCE_NAME, 'ImportedAudit.lean.txt', 'ENDPOINTS.json', 'COPIED_HELPERS.lean.txt']
names += FRAGMENTS
names += ['ARGUMENT.md','INPUTS.json','OVERLAP.json','SYMBOLIC_PACKET.json',
          'PROSPECTIVE_DERIVATION.md','SUPPLIED_ROW_SUBSTITUTIONS.json',
          'TYPE_EXPANSIONS.json','AUTHOR_CHECKS.json','CONSTRUCTION.json','PROVENANCE.json',
          'build_source.py','lean_source.py']
names += ['context/' + n for n in [
    'SwappedRNineRun.lean.txt', 'SwappedRNineRun.ENDPOINTS.json',
    'SwappedRNineRun.TYPE_EXPANSIONS.json','OrdinaryNinePrefix.accepted.lean.txt',
    'Foundation.accepted.lean.txt']]
files = {n: (ROOT / n).read_text() for n in names}
dump('SOURCE_PACKET.json', {
    'schema': 'p196-swapped-r-four-nine-following-source-v1',
    'status': 'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_NATIVE_PENDING',
    'module': MOD, 'files': files, 'pins': {n: pin(s) for n,s in files.items()},
    'file_count': len(files), 'author_check_count': len(checks),
    'source': pin(source), 'audit': pin(audit), **activity})
dump('FREEZE.json', {
    'module': MOD, 'source': pin(source), 'audit': pin(audit),
    'metadata': pin((ROOT/'ENDPOINTS.json').read_bytes()),
    'packet': pin((ROOT/'SOURCE_PACKET.json').read_bytes()),
    'files': len(files), 'checks': len(checks), **activity})
print((ROOT/'FREEZE.json').read_text())
