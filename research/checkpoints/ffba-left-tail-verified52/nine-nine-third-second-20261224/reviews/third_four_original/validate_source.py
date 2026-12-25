#!/usr/bin/env python3
"""Text/hash review receipt only; never imports or executes Lean tooling."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/ffba608bf883')
STAGE = Path('/workspace/library-files/.p196-ffba-runtime39-private/continuation40')
OUT = Path(__file__).parent
SOURCE = ROOT / 'p196-runtime/root40/source/RootEightPhaseNineteenThirdFour.lean'
SOURCE_SHA = '18669186cc61f728787c4c1a41172a9ddffdd82a6959f5bc4fb4e11c5db822aa'
CORE_SHA = 'e26f92131230118a2892686c77cb94c04f2beae79d8183f4b1256de3c3b2ab8b'
PREFIX = 'P196.UniformCapLeftTailDynamics.'
API_MODULES = [
    PREFIX + 'RootEightPhaseFifteenTwelveNineNineLater',
    PREFIX + 'RootEightPhaseFifteenTwelveOneSecondPhysical',
    PREFIX + 'RootEightPhaseFifteenTwelveOneSecond',
    PREFIX + 'RootEightPhaseFifteenNineteenHeadPhysical',
    PREFIX + 'RootEightPhaseNineteenHeadPhysical',
    PREFIX + 'RootEightPhaseEighteenPhysical',
    PREFIX + 'RootEightPhaseTwentyPhysical',
    PREFIX + 'RootEightPhaseTwentyPrefix',
    'P196.N152CarrySeparation.NeutralRunInverse',
    'P196.N152CarrySeparation.CarrySeparation',
    'P196.N152CarrySeparation.TraceExit',
]

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def encoded(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode()

checks = []
def check(name, value):
    checks.append({'name': name, 'passed': bool(value)})
    if not value:
        raise AssertionError(name)

raw = SOURCE.read_bytes()
text = raw.decode('utf-8')
check('exact candidate source SHA256', digest(raw) == SOURCE_SHA)
check('exact candidate UTF8 size', len(raw) == 12850)
core_raw = (STAGE / 'core516.json').read_bytes()
check('adopted core516 exact SHA256', digest(core_raw) == CORE_SHA)
core = json.loads(core_raw)
rows = {row['module']: row for row in core['pairs']}
check('516 unique accepted module tuples', len(rows) == len(core['pairs']) == 516)
check('only declared direct import', re.findall(r'^import ([^\n]+)$', text, re.M) == [API_MODULES[0]])
check('exact public endpoint order', re.findall(r'^theorem (\w+)', text, re.M) == [
    'phase19_four_five_third', 'returning_nine_nine_third_four'])
check('exact private scalar endpoint', re.findall(r'^private theorem (\w+)', text, re.M) == ['third_scalar'])
check('two advertised axiom print commands', re.findall(r'^#print axioms (.+)$', text, re.M) == [
    'PhaseNineteenThirdFour.phase19_four_five_third',
    'PhaseNineteenThirdFour.returning_nine_nine_third_four'])
for option in ['set_option autoImplicit false', 'set_option Elab.async false',
               'set_option maxRecDepth 10000', 'set_option maxHeartbeats 4000000']:
    check(option, option in text)
check('no sorry/admit/axiom declaration', re.search(r'\b(?:sorry|admit)\b|^\s*(?:unsafe\s+)?axiom\s', text, re.M) is None)

required = {
    'same complete phase20 terminal': '(hm20 : phase20Prefix W=S++[16])',
    'same complete phase22 consumed head': '(hm22 : phase22Prefix D=10::C)',
    'source low1 reverse0': '(hWform : W=N152CarrySeparation.NeutralRunInverse.aligned (13::3::a::H) 1 0)',
    'phase21 low0 reverse1': '(hDform : D=N152CarrySeparation.NeutralRunInverse.aligned S 0 1)',
    'actual third source carry': '(hScarry : exitCarry S.tail.tail.reverse 1=1)',
    'actual later head premise': '(hChead : C.headD 0=6)',
    'actual H reverse0 carry': 'let e := exitCarry H.reverse 0',
    'actual K reverse0 carry': 'let r := exitCarry K.reverse 0',
    'actual T reverse1 carry': 'let b := exitCarry T.reverse 1',
    'actual M reverse1 carry': 'let d := exitCarry M.reverse 1',
    'full source W prefix': 'have hWword : W=7::7::w::K := by',
    'complete shifted word': 'have hfull20 : (7::14::s::L)=S++[16] := by',
    'length from complete phase20 equation': 'have hl := congrArg List.length hm20',
    'no assumed third cell': 'have hSlen : 3≤S.length := by',
    'actual D prefix': 'have hDword : D=15::9::v::M := by',
    'actual quotient p': 'let p := (v+d)/10',
    'actual quotient forced by consumed word': 'have hp1 : p=1 := by omega',
    'same third cell projection into C': 'have hh := congrArg (fun X : List Nat => X.tail.tail.headD 0) hm22',
    'same accepted B999 consumer': 'Q V B htrace hlater h12 h9 h99 hport',
    'same private ports arguments': 'htrace.2.2.2.1 h12 hBt',
    'original two traces retained': 'refine ⟨htrace,hlater,?_,hnew.2⟩',
    'true current raw argument order': 'ha hH hWbound hS hD hWactual hm20actual hDform hm22 hScarry hChead',
}
for name, snippet in required.items():
    check(name, snippet in text)
check('no invented H or T nonemptiness premise', all(s not in text for s in ['H≠[]', 'T≠[]', 'H ≠ []', 'T ≠ []']))

apis = {}
bindings = []
for module in API_MODULES:
    path = STAGE / 'lean' / Path(*module.split('.')).with_suffix('.lean')
    content = path.read_bytes()
    row = rows[module]
    check(module + ' accepted source hash', digest(content) == row['source_sha256'])
    imports = re.findall(r'^import ([^\n]+)$', content.decode(), re.M)
    check(module + ' recorded import order', imports == row['imports'])
    check(module + ' accepted object metadata pin', bool(re.fullmatch('[0-9a-f]{64}', row['object_sha256'])))
    apis[module] = content
    bindings.append({**row, 'source_bytes': len(content), 'source_path': str(path),
                     'snapshot': 'api/' + module + '.lean.txt', 'object_read': False})

phys = apis[API_MODULES[1]].decode()
raw_api = apis[API_MODULES[2]].decode()
bnb = apis[API_MODULES[0]].decode()
check('exact private row-ports owner/name',
      'private theorem twelve_one_row_ports (a e c x b : Nat)' in phys and
      '(hx : x=12) (hb : b=1) : a=13 ∧ c=0' in phys)
check('private alias targets accepted defining module',
      '`P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecondPhysical\n'
      '    `UniformCapLeftTailDynamics.twelve_one_row_ports' in text)
check('accepted reverse-digits macro exported',
      'macro "ffba_twelve_nine_nine_reverse_digits_cons" : term =>' in bnb)
check('accepted private reverse-digits declaration',
      'private theorem reverse_digits_cons' in raw_api and
      '(a+exitCarry A.reverse c)%10::(digits A.reverse c).reverse' in raw_api)
check('B999 imports exact private-name support', 'import Lean.PrivateName\n' in bnb)

headers = {}
for name in ['phase19_four_five_third', 'returning_nine_nine_third_four']:
    match = re.search(r'^theorem ' + name + r'\n[\s\S]*? := by\n', text, re.M)
    check(name + ' complete header recovered', match is not None)
    headers[name] = match.group(0).removesuffix(' := by\n')

findings = [
    {'topic': 'Accepted API authority', 'result':
     'The sole direct import is the exact accepted B999 source62b. Eleven defining/support source texts match ordered core516 tuples. Object hashes are metadata only; no object file was read.'},
    {'topic': 'Phase19 to phase20', 'result':
     'The actual H.reverse inlet0 outlet is e. Full aligned(13::3::a::H,1,0) gives W=7::7::w::K with w=2*a+e 和 K=aligned H 0 0. The bounds for e 和 r come from those actual bounded words.'},
    {'topic': 'Complete phase20 boundary', 'result':
     'The shifted full equation retains S++[16]. Its length establishes at least three actual S cells before decomposing S=7::14::s::T. Neither H nor T is assumed nonempty; no terminal cell is silently reused as a source cell.'},
    {'topic': 'Phase21 alignment', 'result':
     'The actual outlet on (s::T).reverse at inlet1 is1. With b=exitCarry T.reverse1, the full alignment yields D=15::9::v::M, v=(s+1)%10+(s+b)%10 和 M=aligned T ((s+1)/10) 1. The high inlet remains1.'},
    {'topic': 'Actual phase22 carry', 'result':
     'The complete phase22 equation is10::C. Its second output, using C.head=6, forces p=(v+d)/10=1, where d is the actual M.reverse inlet1 outlet. The proof does not replace this quotient by an unrelated carry bit.'},
    {'topic': 'Scalar implication', 'result':
     'The a=5 arm makes s at most9; the source quotient1 forces s=9,b=1, hence v=0, contradicting the actual later quotient1. The a=4 arm has s in15/16/17 和 v in11..16. The bounded-bit case proof matches these premises.'},
    {'topic': 'C second projection', 'result':
     'After consumed head10, the third phase22 output is C.tail.head. The actual p=1 makes its high contribution(9+p)%10=0, so that cell is(v+1)%10. The bounds11..16 yield2..7 with the correct index.'},
    {'topic': 'Same-Q physical consumer', 'result':
     'The B999 result supplies the ten retained fields in the stated order. SourceSecondState at B.second9 supplies the actual reverse outlet1. The private ports theorem therefore gives Q19.head13. All h18/h20 tuple projections match their exact defining trace APIs, preserving original Q,V,B 和 both original traces.'},
    {'topic': 'Source proof/API inspection', 'result':
     'The private-name owner for twelve_one_row_ports 和 the accepted reverse-digits macro match their defining source modules. The local q/p names are definitions of the same quotient expressions used by h7r/h9r. No concrete source correction was identified.'},
]

review = {
    'status': 'PASS_STATIC_SOURCE_MATHEMATICS_AND_API',
    'reviewer': '/root/environment_recovery',
    'source': {'path': str(SOURCE), 'module': PREFIX + 'RootEightPhaseNineteenThirdFour',
               'sha256': SOURCE_SHA, 'bytes': len(raw), 'endpoints': list(headers)},
    'accepted_context': {'core_path': str(STAGE / 'core516.json'), 'core_sha256': CORE_SHA,
                         'accepted_count': 516, 'adoption_only': True},
    'scope': 'Complete raw theorem 和 same-Q consumer, all genuine carry inlets/outlets, short-word boundaries, private API resolution 和 physical projections.',
    'findings': findings,
    'corrections_requested': [],
    'validation': {'kind': 'Python source-text/hash/metadata checks only', 'checks_passed': len(checks)},
    'execution': {'lean_calls': 0, 'compiler_calls': 0, 'checker_calls': 0,
                  'proof_replays': 0, 'numeric_searches': 0, 'object_file_reads': 0,
                  'archive_reads': 0, 'gate_calls': 0, 'intake_calls': 0},
    'status_boundary': 'This is a source-only independent review. Own Lean elaboration, replay 和 axiom audit remain pending. Active continuation40 selection 和 original39 evidence are unchanged.'
}
validation = {'status': 'PASS', 'count': len(checks), 'checks': checks,
              'candidate_sha256': SOURCE_SHA, 'objects_read': 0,
              'source_only': True, 'script_sha256': digest(Path(__file__).read_bytes())}
input_binding = {'candidate': review['source'], 'accepted_core_sha256': CORE_SHA,
                 'dependencies': bindings, 'object_hash_authority': 'adopted core516 metadata only'}

files = {
    'RootEightPhaseNineteenThirdFour.lean': raw,
    'review.json': encoded(review),
    'validation.json': encoded(validation),
    'input_bindings.json': encoded(input_binding),
    'endpoint_headers.json': encoded(headers),
}
files.update({row['snapshot']: apis[row['module']] for row in bindings})
for relative, content in files.items():
    destination = OUT / relative
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open('xb') as stream:
        stream.write(content)
    assert destination.read_bytes() == content
inventory = {'files': [{'path': name, 'sha256': digest(content), 'bytes': len(content)}
                       for name, content in sorted(files.items())],
             'validator': {'path': 'validate_source.py', 'sha256': digest(Path(__file__).read_bytes()),
                           'bytes': len(Path(__file__).read_bytes())}}
with (OUT / 'inventory.json').open('xb') as stream:
    stream.write(encoded(inventory))
print(json.dumps({'status': review['status'], 'checks': len(checks),
                  'review': str(OUT / 'review.json'), 'review_sha256': digest(files['review.json']),
                  'review_bytes': len(files['review.json']), 'packet_files': len(files)+2,
                  'source_sha256': SOURCE_SHA, 'compiler_calls': 0, 'object_reads': 0}))
