from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
data = json.loads((ROOT / 'ASSEMBLY_INPUTS.json').read_text())
MOD = data['module']
NAMES = data['endpoint_names']


def pin(text):
    b = text.encode('utf-8') if isinstance(text, str) else text
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def dump(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def atom(s, p):
    while p < len(s) and s[p].isspace():
        p += 1
    start = p
    if s[p] == '(':
        depth = 0
        while True:
            depth += (s[p] == '(') - (s[p] == ')')
            p += 1
            if depth == 0:
                return s[start:p], p
            assert p < len(s), 'unclosed argument'
    m = re.match(r"[A-Za-z_][A-Za-z0-9_']*", s[p:])
    assert m, s[p:p+70]
    return m.group(), p+len(m.group())


def expand_type(raw, definitions):
    names = sorted(definitions, key=len, reverse=True)
    rx = re.compile(r'\b(' + '|'.join(names) + r')\b')
    count = 0
    while m := rx.search(raw):
        count += 1
        assert count <= 1000
        definition = definitions[m.group()]
        args, end = [], m.end()
        for _ in definition['parameters']:
            arg, end = atom(raw, end)
            args.append(arg)
        body = '(\n' + ''.join('let '+p+' := '+a+';\n'
                              for p, a in zip(definition['parameters'], args))
        body += re.sub(r'^(\s*let [^\n]+)$', r'\1;', definition['body'], flags=re.M) + '\n)'
        raw = raw[:m.start()] + body + raw[end:]
    while m := re.search(r'(?<![\w.])alternatingPhase\b', raw):
        a, p = atom(raw, m.end())
        b, p = atom(raw, p)
        raw = raw[:m.start()]+'(P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase '+a+' '+b+')'+raw[p:]
    return raw, count


def binder_names(s):
    out, p = [], 0
    while p < len(s):
        while p < len(s) and s[p].isspace():
            p += 1
        if p == len(s):
            break
        assert s[p] == '('
        group, p = atom(s, p)
        out.extend(group[1:-1].split(':')[0].strip().split())
    return out


source = data['prelude']
source += ''.join(data['fragments'][k].rstrip()+'\n\n' for k in data['fragment_order'])
source += 'end '+MOD+'\n\n'
source += '\n'.join('#print axioms '+MOD+'.'+n for n in NAMES)+'\n'
assert pin(source) == data['expected_source']
definitions = data['expected_declarations']
examples, entries = [], []
for name in NAMES:
    begin = source.index('theorem '+name+'\n') + len('theorem '+name+'\n')
    end = source.index(' := by\n', begin)
    original = source[begin:end]
    premises = original.split(' :\n', 1)[0]
    args = binder_names(premises)
    expanded, count = expand_type(original, definitions)
    example = 'example\n'+expanded+' := by\n  exact '+MOD+'.'+name+' '+' '.join(args)+'\n'
    examples.append(example)
    entries.append({'name': name, 'original_type': original, 'expanded_type': expanded,
                    'arguments': args, 'replacement_count': count})
header = ('import '+MOD+'\n'
          'open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\n'
          'open DecimalPrefixObstruction\n'
          'set_option autoImplicit false\nset_option Elab.async false\n'
          'set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n')
prints = ''.join('#print axioms '+MOD+'.'+name+'\n' for name in NAMES)
audit = header+'\n'.join(examples)+'\n'+prints
assert pin(audit) == data['expected_audit']
metadata = {
    'module': MOD,
    'imports': ['P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport',
                'P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix'],
    'endpoints': [MOD+'.'+name for name in NAMES],
    'audit_layout': 'batched', 'audit_header': header, 'type_examples': examples,
    'source': pin(source), 'audit': pin(audit),
    'status': 'SOURCE_ONLY_MODIFIED_R_FINITE_RUN_ODD_Q1_TERMINAL_RETAINED_CANONICAL_PENDING'}
raw_meta = json.dumps(metadata, ensure_ascii=False, indent=2)+'\n'
assert pin(raw_meta) == data['expected_metadata']
(ROOT / 'ElevenSixFourteenSwappedRNineRun.lean.txt').write_text(source)
(ROOT / 'ImportedAudit.lean.txt').write_text(audit)
(ROOT / 'ENDPOINTS.json').write_text(raw_meta)
dump('TYPE_EXPANSIONS.json', {'definitions': definitions, 'endpoints': entries})
for key in data['fragment_order']:
    (ROOT / ('fragment_'+key+'.lean.txt')).write_text(data['fragments'][key])

checks = []


def check(label, ok):
    checks.append({'name': label, 'passed': bool(ok)})


check('exact source reproduced from frozen fragments', pin(source) == data['expected_source'])
check('exact full3 audit independently reproduced', pin(audit) == data['expected_audit'])
check('exact executable metadata independently reproduced', pin(raw_meta) == data['expected_metadata'])
check('native batched renderer exact', audit == header+'\n'.join(examples)+'\n'+prints)
check('trimmed two-LF renderer exact', audit == header+'\n\n'.join(e.rstrip() for e in examples)+'\n\n'+prints)
check('all metadata examples end in exactly one LF', all(e.endswith('\n') and not e.endswith('\n\n') for e in examples))
check('three public endpoints only', re.findall(r'^theorem (\w+)', source, re.M) == NAMES)
check('three full type examples only', len(re.findall(r'^example$', audit, re.M)) == 3)
check('three source axiom audits', len(re.findall(r'^#print axioms ', source, re.M)) == 3)
check('three imported axiom audits', len(re.findall(r'^#print axioms ', audit, re.M)) == 3)
for name in definitions:
    check('expanded predicate '+name, not re.search(r'\b'+name+r'\b', audit))
check('phase recurrence publicly qualified without false definitional Nat.rec claim', not re.search(r'(?<![\w.])alternatingPhase\b', audit) and MOD+'.alternatingPhase' in audit)
check('imports only transport and accepted prefix', re.findall(r'^import (.+)', source, re.M) == metadata['imports'])
check('no GrowingBoundary import', 'GrowingBoundary' not in source)
check('no numerical trajectory or inverse computation', not re.search(r'#eval|native_decide', source))
check('no proof placeholders', not re.search(r'\b(?:sorry|admit)\b|^axiom ', source, re.M))
check('no metaprogram declaration bypass', not re.search(r'\b(?:unsafe|run_meta|run_elab|addDecl|setEnv|modifyEnv|implemented_by)\b', source))
check('outgoing covers exactly six existing tuples', data['fragments']['defs'].count(' ∧ Q j=') == 6)
check('public U5 consequence has no incoming range premise', 'hui :' not in entries[2]['original_type'])
check('ordinary prefix derives first next Q cover', 'hPorts 1 (by omega)' in data['fragments']['point'])
check('ordinary prefix derives U5 following Q cover', 'hQg hS0 hZ0 hSmall hPorts 1' in data['fragments']['fiveFollowing'])
check('initial Q-nine retained in frame', 'OrdinaryNinePorts Q L i ∧ Q i=9' in data['fragments']['defs'])
check('all eight ordinary ports retained', 'OrdinaryNinePorts' in entries[0]['original_type'] or 'SwappedRFrame' in entries[0]['original_type'])
check('finite theorem retains every preceding point profile', '∀ j, j≤r → SwappedRPoint' in entries[1]['original_type'])
check('finite theorem retains first-exit property', '∀ j, j<r → u (i+j+1)=9' in entries[1]['original_type'])
check('finite theorem keeps either four or five exit', 'u (i+r+1)=4 ∨ u (i+r+1)=5' in entries[1]['original_type'])
check('odd-center alternative retained explicitly', 'OddCenterExitProfile' in entries[1]['original_type'])
check('odd-center exact Q1 and Q-center4 retained', 'Q (i+1)=1' in definitions['OddCenterExitProfile']['body'] and 'Q ((i+1)+1)=4' in definitions['OddCenterExitProfile']['body'])
check('all three SAME F profiles retained', definitions['OddCenterExitProfile']['body'].count('f (i-1)=') == 3)
check('even state contradiction uses actual R cuts', 'rw [hIndex] at hRB' in data['fragments']['run'])
check('odd state contradiction uses actual E cuts', 'rw [hIndex] at hEBackNext' in data['fragments']['run'])
check('no unsupported odd-center exclusion', 'hAt,hTerminal' in data['fragments']['finite'])
check('actual three F-growth equations retained', all(x in data['fragments']['fCenter'] for x in ['hCenter0','hbetaEquation','hGrowth']))
check('U5 following retains SAME A14/E4/U10', 'a j=14 ∧ e j=4 ∧ u j=10' in definitions['FiveFollowingProfile']['body'])
check('no added finite phase or carry search', 'interval_cases' not in source and 'decide' not in source)
check('source canonical acceptance not claimed', 'CANONICAL_PENDING' in metadata['status'])
report = {'status': 'AUTHOR_STATIC_CHECKS_ONLY', 'passed': all(c['passed'] for c in checks),
          'count': len(checks), 'checks': checks,
          'source': pin(source), 'audit': pin(audit), 'metadata': pin(raw_meta),
          'execution_scope': 'This static generator only; authoritative native diagnostics are recorded separately.',
          'compiler_processes': 0, 'checker_processes': 0, 'old_native_executions': 0,
          'assignment_searches': 0, 'inverse_orbit_queries': 0, 'ref_mutations': 0}
dump('AUTHOR_CHECKS.json', report)
assert report['passed'], [c['name'] for c in checks if not c['passed']]
print(json.dumps({'checks':len(checks),'source':pin(source),'audit':pin(audit),'metadata':pin(raw_meta)}))
