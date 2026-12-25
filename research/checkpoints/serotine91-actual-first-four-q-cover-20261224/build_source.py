from pathlib import Path
import ast
import hashlib
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
PARENT_DIR = BASE / 'actual_uniform_center'
PREFIX_DIR = BASE / 'ordinary_nine_prefix'
PARENT_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFour'
PARENT_NAME = 'actual196_q_sixteen_five_nine_first_four_before_e_center'
PREFIX_MOD = 'P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix'
MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFourQCover'
NAME = 'actual196_q_sixteen_five_nine_first_four_next_q_profile'
ENDPOINT = MOD + '.' + NAME
SOURCE_NAME = 'ElevenSixFourteenQSixteenFiveNineFirstFourQCover.lean.txt'

def pin(raw):
    b = raw.encode('utf-8') if isinstance(raw, str) else raw
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def dump(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')

parent = (PARENT_DIR / 'ElevenSixFourteenQSixteenFiveNineFirstFour.lean.txt').read_text()
parent_meta = json.loads((PARENT_DIR / 'ENDPOINTS.json').read_text())
parent_construction = json.loads((PARENT_DIR / 'CONSTRUCTION.json').read_text())
prefix = (PREFIX_DIR / 'Q1127161716OrdinaryNinePrefix.lean.txt').read_text()
prefix_meta = json.loads((PREFIX_DIR / 'ENDPOINTS.json').read_text())
prefix_expansions = json.loads((PREFIX_DIR / 'PREDICATE_EXPANSIONS.json').read_text())
third = (BASE / 'incoming_seventh/dependencies/ActualElevenFifthThirdGrowth.lean.txt').read_text()
assert pin(parent)['sha256'] == '51e87e41a703f34f77235b635c8df9908451db888c45237931d612ccfe770cdb'
assert pin(prefix)['sha256'] == '593479641f6fd5163f43a3f91be2e8f1c4f9fe0d3f004fcd75d23afcb5e6ae59'

parent_decl = parent.split('theorem ' + PARENT_NAME + '\n', 1)[1].split(' := by\n', 1)[0]
premises, parent_goal = parent_decl.split(' :\n', 1)
parent_example_decl = parent_meta['type_examples'][0].removeprefix('example\n').split(' := by\n', 1)[0]
audit_premises, expanded_parent_goal = parent_example_decl.split(' :\n', 1)
assert premises == audit_premises

widths_and_room = '''        E=A+1 ∧ L=E+1 ∧
        x+1<A ∧ x+1<E ∧ x+1<L ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
        Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1)'''
added = parent_construction['added_conclusion'].rstrip() + ' ∧\n' + widths_and_room
expanded_added = parent_construction['expanded_added_conclusion'].rstrip() + ' ∧\n' + widths_and_room
for pred, key in [('OrdinaryNinePorts', 'ports'), ('OrdinaryNineStepProfile', 'profile')]:
    body = prefix_expansions[key]
    body = re.sub(r'\bq\b', 'Q', body)
    body = re.sub(r'\bi\b', '(x+1)', body)
    expanded_added = expanded_added.replace('Q1127161716OrdinaryNinePrefix.' + pred + ' Q L (x+1)', '(' + body + ')')

imports = [PARENT_MOD, PREFIX_MOD]
opens = '''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
header = '\n'.join('import ' + m for m in imports) + '''

/-! The SAME selected first-four witness supplies its following ordinary Q profile.
The entire prior actual conclusion, selected exit, and predecessor rows are retained. -/
namespace ''' + MOD + '\n' + opens + '\n'

helpers = '''private theorem same_incoming_widths
    (t : Nat) (f a e d : Nat → Nat) (F A E L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f F)
    (ha : Canonical (orbit 196 (t-2)) a A)
    (he : Canonical (orbit 196 (t-1)) e E)
    (hd : Canonical (orbit 196 t) d L) (hL : 6≤L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]=[1,7,15,11,6,14]) :
    E=A+1 ∧ L=E+1 := by
  have hcurrent5 := congrArg (fun w : List Nat => w.take 5) hp
  change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
    columnSum d L 3,columnSum d L 4]=[1,7,15,11,6] at hcurrent5
  have hthree := ActualElevenFifthThirdGrowth.actual196_three_incoming_growths
    t f a e d F A E L 6 hf ha he hd hL (by decide) (by decide) hcurrent5
  exact ⟨hthree.1.2.2.1,hthree.1.2.2.2.1⟩

private theorem selected_exit_room
    (x A E L : Nat) (hEA : E=A+1) (hLE : L=E+1)
    (hcenter : x<(E-1)/2) : x+1<A ∧ x+1<E ∧ x+1<L := by
  omega

private theorem selected_boundary_index (x : Nat) (hx : 13≤x) :
    13+(x-12)=x+1 := by
  omega

'''

body = '''  have hparent := ElevenSixFourteenQSixteenFiveNineFirstFour.actual196_q_sixteen_five_nine_first_four_before_e_center
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  refine ⟨hparent,?_⟩
  intro h16 hU10 hQ11 f a e F A E hf ha he
  change Q 5=16 at h16
  change u 10=5 at hU10
  change Q 11=9 at hQ11
  obtain ⟨hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles⟩ :=
    hparent.2 h16 hU10 hQ11 f a e F A E hf ha he
  obtain ⟨hEA,hLE⟩ := same_incoming_widths t f a e d F A E L hf ha he hd hL hp
  obtain ⟨hroomA,hroomE,hroomL⟩ := selected_exit_room x A E L hEA hLE hcenter
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  have hThirteen := hparent.1
  have hIncoming := hThirteen.1
  have hNine := hIncoming.1
  have hNext := hNine.1
  have hAttachment := hNext.1
  have hTwelve := hNine.2 h16 hU10 hQ11
  have hQ12 : Q 12=9 := hTwelve.1.2.2.2.1
  have hStep12 := hTwelve.2.1
  obtain ⟨hQB13,hSB13,hZB13,_hS12,_hZ12,_hW12,hQL13,hSL13,hZL13⟩ :=
    hStep12.2.2.2 hQ12
  have hStep11 := (hNext.2 h16 hU10).1
  have hQB12 : carry Q (L-12)=0 := (hStep11.2.2.2 hQ11).1
  have hGeneric := (hAttachment.2.2 h16).1
  have hSmall : ∀ j, j<L+1 → W j≤9 := hGeneric.2.1
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have wU : nextWidth u L=L := by simp [nextWidth,hcU]
  have wT : nextWidth T L=L := by simp [nextWidth,hcT]
  have wR : nextWidth R L=L := by simp [nextWidth,hcR]
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  have hStart : Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L 13 := by
    unfold Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts
    exact ⟨hQ12,hQL13,hQB12,hQB13,hSL13,hSB13,hZL13,hZB13⟩
  have hIndex : 13+(x-12)=x+1 := selected_boundary_index x hx13
  have hEndRoom : 13+(x-12)<L := by simpa only [hIndex] using hroomL
  have hQPrefix : ∀ j, 13≤j → j<13+(x-12) → Q j=9 := by
    intro j hj13 hjend
    have hjnext : j<x+1 := by simpa only [hIndex] using hjend
    have hjx : j≤x := Nat.le_of_lt_succ hjnext
    obtain ⟨_hu,_hub,_ht,_htb,_hr,_hrb,hQj,_htl,_hrl,_hul⟩ :=
      hProfiles j hj13 hjx
    exact hQj
  have hBoundary := Q1127161716OrdinaryNinePrefix.ordinary_nine_prefix_boundary
    Q L 13 hQAdm (by decide) hcQ hcS hcZ hSmall hStart
    (x-12) hEndRoom hQPrefix
  have hAt : Q1127161716OrdinaryNinePrefix.OrdinaryNinePorts Q L (x+1) ∧
      Q1127161716OrdinaryNinePrefix.OrdinaryNineStepProfile Q L (x+1) := by
    simpa only [hIndex] using hBoundary
  exact ⟨hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,
    hEA,hLE,hroomA,hroomE,hroomL,hAt.1,hAt.2⟩
'''

goal = '    (\n' + parent_goal + '\n    ) ∧ (\n' + added + '\n    )'
expanded_goal = '    (\n' + expanded_parent_goal + '\n    ) ∧ (\n' + expanded_added + '\n    )'
source = header + helpers + 'theorem ' + NAME + '\n' + premises + ' :\n' + goal + ' := by\n' + body
source += '\n#print axioms ' + NAME + '\n\nend ' + MOD + '\n'
audit_header = 'import ' + MOD + '\n' + opens + '\n'
example = 'example\n' + premises + ' :\n' + expanded_goal + ' := by\n  exact ' + ENDPOINT + ' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
audit = audit_header + example + '\n#print axioms ' + ENDPOINT + '\n'
metadata = {'module': MOD, 'imports': imports, 'endpoints': [ENDPOINT], 'audit_layout': 'batched',
    'audit_header': audit_header, 'type_examples': [example], 'source': pin(source), 'audit': pin(audit),
    'status': 'SOURCE_ONLY_COMPLETE_PARENT_SAME_SELECTED_EXIT_NATIVE_PENDING'}
(ROOT / SOURCE_NAME).write_text(source)
(ROOT / 'ImportedAudit.lean.txt').write_text(audit)
dump('ENDPOINTS.json', metadata)
(ROOT / 'PARENT_PUBLIC_TYPE.lean.txt').write_text(parent_decl + '\n')
(ROOT / 'ADDED_CONCLUSION.lean.txt').write_text(added + '\n')
(ROOT / 'PUBLIC_PROOF.lean.txt').write_text(body)
(ROOT / 'PRIVATE_HELPERS.lean.txt').write_text(helpers)

context = ROOT / 'context'
context.mkdir(exist_ok=True)
context_files = {
    'FirstFour.lean.txt': parent,
    'FirstFour.ENDPOINTS.json': (PARENT_DIR / 'ENDPOINTS.json').read_text(),
    'OrdinaryNinePrefix.lean.txt': prefix,
    'OrdinaryNinePrefix.ENDPOINTS.json': (PREFIX_DIR / 'ENDPOINTS.json').read_text(),
    'OrdinaryNinePrefix.PREDICATE_EXPANSIONS.json': (PREFIX_DIR / 'PREDICATE_EXPANSIONS.json').read_text(),
    'ActualElevenFifthThirdGrowth.accepted.lean.txt': third,
}
for name, value in context_files.items():
    (context / name).write_text(value)

guard_raw = (PREFIX_DIR / 'lean_source.py').read_text()
(ROOT / 'lean_source.py').write_text(guard_raw)
spec = importlib.util.spec_from_file_location('first_four_q_cover_lexical_guard', ROOT / 'lean_source.py')
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)
checks = []
def check(name, value):
    checks.append({'name': name, 'passed': bool(value)})

check('parent source exact16218/51e87e41', pin(parent)['bytes'] == 16218)
check('generic reviewed source exact3812/59347964', pin(prefix)['bytes'] == 3812)
check('original public arguments byte-identical', source.split('theorem ' + NAME + '\n', 1)[1].split(' :\n', 1)[0] == premises)
check('complete parent source conclusion verbatim first conjunct', goal.startswith('    (\n' + parent_goal + '\n    ) ∧ (\n'))
check('complete expanded parent audit conclusion verbatim first conjunct', expanded_goal.startswith('    (\n' + expanded_parent_goal + '\n    ) ∧ (\n'))
check('original selected-exit conclusion retained verbatim before additions', added.startswith(parent_construction['added_conclusion'].rstrip() + ' ∧\n'))
check('original selected-exit expanded audit retained', expanded_added.startswith(parent_construction['expanded_added_conclusion'].rstrip() + ' ∧\n'))
check('exact two direct imports', guard.imports(source) == imports)
check('full audit imports new target only', guard.imports(audit) == [MOD])
check('one public endpoint', len(re.findall(r'^theorem ', source, re.M)) == 1)
check('three narrow private transport/index helpers', len(re.findall(r'^private theorem ', source, re.M)) == 3)
check('one full imported type', len(re.findall(r'^example\b', audit, re.M)) == 1)
check('all custom public predicates expanded', not re.search(r'\b(?:NineRunState|OutgoingNineProfile|OrdinaryNinePorts|OrdinaryNineStepProfile)\b', example))
check('both exact width equalities retained', 'E=A+1 ∧ L=E+1' in added)
check('all incoming/current following-column room retained', 'x+1<A ∧ x+1<E ∧ x+1<L' in added)
check('complete final ports and step profile retained', 'OrdinaryNinePorts Q L (x+1)' in added and 'OrdinaryNineStepProfile Q L (x+1)' in added)
check('same selected witness extracted once', body.count('hparent.2 h16 hU10 hQ11 f a e F A E hf ha he') == 1)
check('same selected witness returned unchanged', 'hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,' in body)
check('same supplied f/a/e used for widths', 'same_incoming_widths t f a e d F A E L hf ha he hd hL hp' in body)
check('accepted width projection exact API', 'hthree.1.2.2.1,hthree.1.2.2.2.1' in helpers and 'V = U+1' in third)
check('same actual Q admissibility through three existing transitions', body.count('NormalizationBridge.admissible_next') == 3)
check('ports use retained step12 and step11 exact projections', 'hStep12.2.2.2 hQ12' in body and '(hStep11.2.2.2 hQ11).1' in body)
check('all eight initial actual ports in accepted order', 'hQ12,hQL13,hQB12,hQB13,hSL13,hSB13,hZL13,hZB13' in body)
check('global third-successor smallness reused', 'have hSmall : ∀ j, j<L+1 → W j≤9 := hGeneric.2.1' in body)
check('same outgoing profiles supply every Q coefficient', 'hProfiles j hj13 hjx' in body and 'exact hQj' in body)
check('generic prefix called once at exact13 and x-12', body.count('ordinary_nine_prefix_boundary') == 1 and '(x-12) hEndRoom hQPrefix' in body)
check('no new scalar modulo/division classification', '/10' not in helpers + body and '%10' not in helpers + body)
check('no new induction/selector/census', not re.search(r'\b(?:induction|choose|Classical\.choose|native_decide)\b', helpers + body))
check('all omega confined to isolated index helpers', body.count('omega') == 0 and helpers.count('omega') == 2)
check('source protected lexical guard', not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit protected lexical guard', not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
check('native full1 audit renderer exact', audit == audit_header + '\n'.join(metadata['type_examples']) + '\n' + ''.join('#print axioms ' + n + '\n' for n in metadata['endpoints']))
check('canonical full1 audit renderer exact', audit == audit_header + example.rstrip() + '\n\n#print axioms ' + ENDPOINT + '\n')
check('example has exactly one terminal LF', example.endswith('\n') and not example.endswith('\n\n'))
check('source balanced parentheses', source.count('(') == source.count(')'))
check('audit balanced parentheses', audit.count('(') == audit.count(')'))
ast.parse(Path(__file__).read_text())
check('pure text generator syntax parsed', True)
assert all(c['passed'] for c in checks), [c for c in checks if not c['passed']]

construction = {'schema': 'p196-selected-first-four-q-cover-construction-v1', 'module': MOD,
    'parent_public_arguments': premises, 'retained_parent_goal': parent_goal,
    'retained_expanded_parent_goal': expanded_parent_goal, 'added_conclusion': added,
    'expanded_added_conclusion': expanded_added, 'source_sections': [header, helpers,
    'theorem ' + NAME + '\n' + premises + ' :\n' + goal + ' := by\n', body,
    '\n#print axioms ' + NAME + '\n\nend ' + MOD + '\n'],
    'source': pin(source), 'audit': pin(audit), 'context_pins': {k: pin(v) for k,v in context_files.items()}}
dump('CONSTRUCTION.json', construction)
findings = [
    'The complete FirstFour source conclusion and complete expanded imported type are retained verbatim as the first conjunct.',
    'The selected x/r is obtained once from the existing actual theorem and returned with every original run, state, position, and outgoing-profile field.',
    'The same supplied canonical f,a,e rows give E=A+1 and L=E+1 through accepted ActualElevenFifthThirdGrowth; no replacement history is selected.',
    'The strict E-center bound and those width equalities yield x+1<A, x+1<E, and x+1<L internally.',
    'Three actual nongrowth carries identify the admissible U,T,R,Q widths as L by the existing admissible_next theorem.',
    'The retained step12 nine arm supplies six low/reflected ports at13; retained step11 supplies the previous Q upper cut at12.',
    'The retained actual Q12=9 completes exactly the eight initial OrdinaryNinePorts at13.',
    'The retained generic actual attachment supplies global smallness of the same third successor W.',
    'Every original OutgoingNineProfile at13 through x contains the actual Q coefficient9, including the selected U-four column itself.',
    'The prefix length x-12 ends at13+(x-12)=x+1. The half-open Q-nine prefix is precisely the already retained interval13 through x.',
    'The generic transport is called once on the same Q and returns both full boundary ports and full correlated step profile.',
    'The result supplies the after-four Q cover0/1/2/4/9 and incoming room without assuming a nine at the following column or a new age/future condition.',
]
dump('MATHEMATICAL_FINDINGS.json', {'count': len(findings), 'findings': findings})
dump('AUTHOR_CHECKS.json', {'schema': 'p196-selected-first-four-q-cover-author-checks-v1',
    'status': 'PASS_STATIC_SOURCE_AND_FULL_TYPE_NO_NATIVE', 'count': len(checks), 'checks': checks,
    'source': pin(source), 'audit': pin(audit), 'mathematical_findings': len(findings),
    'native_executions': 0, 'old_native_executions': 0, 'ref_mutations': 0})
provenance = {'schema': 'p196-selected-first-four-q-cover-provenance-v1',
    'status': 'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_PARENT_NATIVE_PENDING', 'author': 'direct196_frontier',
    'module': MOD, 'source': pin(source), 'audit': pin(audit),
    'direct_parents': [
        {'module': PARENT_MOD, 'owner': 'b9ff1dff6d29de2ec3625cdc6230fcabe3a584ab',
         'directory': 'research/checkpoints/serotine91-eleven-six-fourteen-q-sixteen-five-nine-first-four-20261224', 'source': pin(parent), 'status': 'REVIEWED_SOURCE_NATIVE_PENDING'},
        {'module': PREFIX_MOD, 'owner': '1a3f246321716627fc2552ee27a112c9f06c51cf', 'directory': 'research/checkpoints/serotine91-ordinary-nine-prefix-20261224', 'source': pin(prefix),
         'independent_review_blob': '0b3e020386da40991c0a619ba86c88c9f76a5a70',
         'independent_review_bytes': 10206,
         'independent_review_sha256': 'db9fe10b56bad201809be8d359c70be2793f56a7c453d461ee61d634e886eb34',
         'status': 'INDEPENDENT_SOURCE_PASS48_PLUS12_NATIVE_PENDING'}],
    'accepted_width_api': {'module': 'P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth', 'source': pin(third)},
    'same_witness_preserved': True, 'new_public_assumptions': [], 'new_scalar_classification': False,
    'new_induction': False, 'native_executions': 0, 'old_native_executions': 0,
    'inverse_orbit_queries': 0, 'ref_mutations': 0}
dump('PROVENANCE.json', provenance)
(ROOT / 'PROOF.md').write_text('''# SAME selected-first-four next-Q attachment

Status: source only. Independent source review and original parent/target native verification remain pending.

The theorem keeps the entire actual FirstFour conclusion. Its strengthened branch obtains exactly the original x/r witness and preserves its state, U-four value, preceding U-nine interval, and outgoing profiles. The same canonical f/a/e/d rows supply E=A+1 and L=E+1 from the accepted three-growth endpoint. Together with x<(E-1)/2, these equalities give room at x+1 in A, E, and L.

The complete retained step12 nine arm and step11 previous-upper cut give the eight ordinary Q ports at13. Canonical U and the original three nongrowth equations make the same Q admissible at L. The existing actual attachment supplies global smallness of W, the same third successor after Q's growth and two nongrowths.

Every retained OutgoingNineProfile on13 through x states Q_j=9. Apply the reviewed generic ordinary prefix transport once at start13 with length x-12. Its boundary index is x+1, so it supplies the complete actual ports and correlated cover/profile there. The final coefficient need not be9: the complete0/1/2/4/9 cover and all2/4/9 consequences are retained.

No scalar carry classification, new induction, inverse query, orbit query, proof execution, or ref mutation is performed by this construction. The isolated arithmetic helpers only normalize natural-number indices and derive room from the already selected center position.
''')
names = [SOURCE_NAME, 'ImportedAudit.lean.txt', 'ENDPOINTS.json', 'PARENT_PUBLIC_TYPE.lean.txt',
    'ADDED_CONCLUSION.lean.txt', 'PUBLIC_PROOF.lean.txt', 'PRIVATE_HELPERS.lean.txt', 'CONSTRUCTION.json',
    'MATHEMATICAL_FINDINGS.json', 'AUTHOR_CHECKS.json', 'PROVENANCE.json', 'PROOF.md', 'build_source.py',
    'lean_source.py'] + ['context/' + n for n in context_files]
files = {n: (ROOT / n).read_text() for n in names}
packet = {'schema': 'p196-selected-first-four-q-cover-source-packet-v1',
    'status': 'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_PARENT_NATIVE_PENDING', 'module': MOD,
    'files': files, 'pins': {n: pin(v) for n,v in files.items()}, 'source': pin(source), 'audit': pin(audit),
    'full_public_types': 1, 'author_checks': len(checks), 'mathematical_findings': len(findings),
    'new_native_executions': 0, 'old_native_executions': 0}
dump('SOURCE_PACKET.json', packet)
print(json.dumps({'source': pin(source), 'audit': pin(audit), 'metadata': pin((ROOT / 'ENDPOINTS.json').read_text()),
    'packet': pin((ROOT / 'SOURCE_PACKET.json').read_text()), 'files': len(files), 'checks': len(checks)}))
