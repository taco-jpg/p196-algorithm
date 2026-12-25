from pathlib import Path
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
PARENT = BASE.parent / 'incoming_seventh'
parent_source = (PARENT / 'ElevenSixFourteenIncomingSeventh.lean.txt').read_text()
parent_metadata = json.loads((PARENT / 'ENDPOINTS.json').read_text())
MODULE = 'P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth'
SHORT = 'ElevenSixFourteenIncomingEighth'


def signature(source, name):
    start = source.index('theorem ' + name) + len('theorem ' + name)
    end = source.index(' := by', start)
    header = source[start:end]
    depth = 0
    groups = []
    group_start = None
    colon = None
    for i, char in enumerate(header):
        if char == '(':
            if depth == 0:
                group_start = i
            depth += 1
        elif char == ')':
            depth -= 1
            if depth == 0:
                groups.append(header[group_start + 1:i])
        elif char == ':' and depth == 0:
            colon = i
            break
    assert colon is not None
    args = []
    for group in groups:
        m = re.match(r'\s*([A-Za-z0-9_ ]+)\s*:', group)
        assert m, group
        args.extend(m.group(1).split())
    return header[:colon].rstrip(), header[colon + 1:].strip(), args


physical_binders, physical_parent, physical_args = signature(
    parent_source, 'physical_three_growths_seventh')
actual_binders, actual_parent, actual_args = signature(
    parent_source, 'actual196_same_predecessors_seventh')
wrapper_binders, _, wrapper_args = signature(
    parent_source, 'actual196_seventh_restriction')


def helper(name):
    pattern = (r'private theorem ' + re.escape(name) +
               r'\b[\s\S]*?(?=\n\n(?:private theorem|theorem))')
    return re.search(pattern, parent_source).group(0)


def continuation(f='f', a='a', e='e', u='u'):
    return f'''7 < F ∧ {e} 6 = 9 ∧ {a} 6 = 13 ∧
    ({f} 6 = 7 ∨ {f} 6 = 16) ∧
    carry {e} 7 = 0 ∧ carry {e} (E-7) = 1 ∧
    carry {a} 7 = 1 ∧ carry {a} (A-6) = 1 ∧
    6 ≤ {a} 7 ∧ {a} 7 ≤ 17 ∧
    9 ≤ {e} 7 ∧ {e} 7 ≤ 12 ∧
    {u} 7 = {e} 7 % 10 ∧ ({u} 7 ≤ 2 ∨ {u} 7 = 9)'''


tail = continuation()
actual_tail = continuation('(columnSum f F)', '(columnSum a A)',
                           '(columnSum e E)', '(columnSum d L)')

prefix = '''import P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh

/-!
Conditional continuation of the SAME three incoming growths. When the current
seventh coefficient is nine, the oldest seventh coefficient is seven or sixteen,
the two intermediate coefficients are thirteen and nine, and the current eighth
coefficient is at most two or is nine. The complete parent conclusion is retained.
The actual statements add no age, future-clock or palindrome premise. Interior
room is proved from the SAME oldest row's outer coefficient and reflection.
Source-only until the parent and this module pass their original native gates.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

'''

physical_private = '''private theorem eighth_from_seventh
    (f a e u : Nat → Nat) (F A E : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hAF : A = F+1) (hEA : E = A+1)
    (hfg : carry f F = 1) (hag : carry a A = 1) (heg : carry e E = 1)
    (hfa : ∀ i, i < A → a i = nextColumns f F i)
    (hae : ∀ i, i < E → e i = nextColumns a A i)
    (heu : ∀ i, i < E+1 → u i = nextColumns e E i)
    (hf0 : f 0 = 18) (hu6 : u 6 = 9)
    (hprevious : ''' + physical_parent + ''') :
    ''' + tail + ''' := by
  obtain ⟨hF7,_hf4,ha5,hf5,ha6Upper,he5,he6Lower,he6Upper,hu6Rem,
    _hu6Cases,haLow6,haBack5,heLow6,heBack5,heBack6⟩ := hprevious
  have e6Nine : e 6 = 9 := by omega
  have fLow5Bound := carry_bounded f F hf.2.2.1 5 (by omega)
  have fLow7Bound := carry_bounded f F hf.2.2.1 7 (by omega)
  have fBack6Bound := carry_bounded f F hf.2.2.1 (F-6) (Nat.sub_le F 6)
  have fBack7Bound := carry_bounded f F hf.2.2.1 (F-7) (Nat.sub_le F 7)
  have aLow7Bound := carry_bounded a A ha.2.2.1 7 (by omega)
  have aBack6Bound := carry_bounded a A ha.2.2.1 (A-6) (Nat.sub_le A 6)
  have aBack7Bound := carry_bounded a A ha.2.2.1 (A-7) (Nat.sub_le A 7)
  have eBack7Bound := carry_bounded e E he.2.2.1 (E-7) (Nat.sub_le E 7)
  have fLow6 : carry f 6 = (f 5 + carry f 5) / 10 := rfl
  have fBack5 := back_equation f F 5 hf (by omega)
  change carry f (F-5) = (f 5 + carry f (F-6)) / 10 at fBack5
  have fBack6 := back_equation f F 6 hf hF7
  change carry f (F-6) = (f 6 + carry f (F-7)) / 10 at fBack6
  have aBack6 := back_equation a A 6 ha (by omega)
  change carry a (A-6) = (a 6 + carry a (A-7)) / 10 at aBack6
  have eBack6 := back_equation e E 6 he (by omega)
  change carry e (E-6) = (e 6 + carry e (E-7)) / 10 at eBack6
  have eLow7Zero : carry e 7 = 0 := by
    change (e 6 + carry e 6) / 10 = 0
    omega
  have eBack7One : carry e (E-7) = 1 := by omega
  have fToA6 := growth_identity f F 6 hf hfg (by decide) hF7
  change nextColumns f F 6 + 10 * carry f (F-5) =
    output f 6 + f 5 + carry f (F-6) at fToA6
  rw [← hfa 6 (by omega)] at fToA6
  have a6Lower : 5 ≤ a 6 := by
    rcases hf5 with hf6 | hf15 <;> omega
  have aToE6 := growth_identity a A 6 ha hag (by decide) (by omega)
  change nextColumns a A 6 + 10 * carry a (A-5) =
    output a 6 + a 5 + carry a (A-6) at aToE6
  rw [← hae 6 (by omega)] at aToE6
  have aOut6Bound := output_bounded a 6
  have aCol6 := column_equation a 6
  change output a 6 + 10 * carry a 7 = a 6 + carry a 6 at aCol6
  have a6Thirteen : a 6 = 13 := by
    by_cases hsmall : a 6 ≤ 8
    · have hzero : carry a (A-6) = 0 := by omega
      omega
    · by_cases hnine : a 6 = 9
      · have hout : output a 6 = 0 := by omega
        omega
      · have hone : carry a (A-6) = 1 := by omega
        omega
  have aLow7One : carry a 7 = 1 := by omega
  have aBack6One : carry a (A-6) = 1 := by omega
  have fCol6 := column_equation f 6
  change output f 6 + 10 * carry f 7 = f 6 + carry f 6 at fCol6
  have f6Balance : f 6 + carry f (F-6) = 7 + 10 * carry f 7 := by
    rcases hf5 with hf6 | hf15 <;> omega
  have f6Cases : f 6 = 7 ∨ f 6 = 16 := by
    have hbit : carry f 7 = 0 ∨ carry f 7 = 1 := by omega
    rcases hbit with hzero | hone
    · left
      omega
    · right
      omega
  have hF8 : 7 < F := by
    by_cases h : 7 < F
    · exact h
    · have hFexact : F = 7 := by omega
      have hs := hf.2.2.2.1 6 hF7
      rw [hFexact] at hs
      change f 6 = f 0 at hs
      rcases f6Cases with hseven | hsixteen <;> omega
  have fToA7 := growth_identity f F 7 hf hfg (by decide) hF8
  change nextColumns f F 7 + 10 * carry f (F-6) =
    output f 7 + f 6 + carry f (F-7) at fToA7
  rw [← hfa 7 (by omega)] at fToA7
  have fOut7Bound := output_bounded f 7
  have a7Lower : 6 ≤ a 7 := by
    rcases f6Cases with hseven | hsixteen <;> omega
  have a7Upper : a 7 ≤ 17 := by
    rcases f6Cases with hseven | hsixteen <;> omega
  have aBack8Bound := carry_bounded a A ha.2.2.1 (A-8) (Nat.sub_le A 8)
  have aLow8Bound := carry_bounded a A ha.2.2.1 8 (by omega)
  have eBack8Bound := carry_bounded e E he.2.2.1 (E-8) (Nat.sub_le E 8)
  have aBack7 := back_equation a A 7 ha (by omega)
  change carry a (A-7) = (a 7 + carry a (A-8)) / 10 at aBack7
  have eBack7 := back_equation e E 7 he (by omega)
  change carry e (E-7) = (e 7 + carry e (E-8)) / 10 at eBack7
  have e7Lower : 9 ≤ e 7 := by omega
  have aToE7 := growth_identity a A 7 ha hag (by decide) (by omega)
  change nextColumns a A 7 + 10 * carry a (A-6) =
    output a 7 + a 6 + carry a (A-7) at aToE7
  rw [← hae 7 (by omega)] at aToE7
  have aOut7Bound := output_bounded a 7
  have aCol7 := column_equation a 7
  change output a 7 + 10 * carry a 8 = a 7 + carry a 7 at aCol7
  have e7Upper : e 7 ≤ 12 := by
    by_cases hsmall : a 7 ≤ 8
    · have hzero : carry a (A-7) = 0 := by omega
      omega
    · by_cases hnine : a 7 = 9
      · have hout : output a 7 = 0 := by omega
        omega
      · have hone : carry a (A-7) = 1 := by omega
        omega
  have eToU7 := growth_identity e E 7 he heg (by decide) (by omega)
  change nextColumns e E 7 + 10 * carry e (E-6) =
    output e 7 + e 6 + carry e (E-7) at eToU7
  rw [← heu 7 (by omega)] at eToU7
  have u7Output : u 7 = output e 7 := by omega
  have eOutput : output e 7 = e 7 % 10 := by
    change (e 7 + carry e 7) % 10 = e 7 % 10
    rw [eLow7Zero,Nat.add_zero]
  have u7Remainder : u 7 = e 7 % 10 := u7Output.trans eOutput
  have u7Cases : u 7 ≤ 2 ∨ u 7 = 9 := by omega
  exact ⟨hF8,e6Nine,a6Thirteen,f6Cases,eLow7Zero,eBack7One,
    aLow7One,aBack6One,a7Lower,a7Upper,e7Lower,e7Upper,u7Remainder,u7Cases⟩

'''

physical_header = ('theorem physical_three_growths_eighth' + physical_binders +
    '\n    (hf0 : f 0 = 18) (hu6 : u 6 = 9) :\n    (' + physical_parent +
    ') ∧\n    ' + tail)
physical_body = ''' := by
  have hprevious := ElevenSixFourteenIncomingSeventh.physical_three_growths_seventh
    f a e u F A E hf ha he hF hAF hEA hfg hag heg hfa hae heu
    hf4 hfdiff ha4 he4 hu5
  refine ⟨hprevious,?_⟩
  exact eighth_from_seventh f a e u F A E hf ha he hAF hEA hfg hag heg
    hfa hae heu hf0 hu6 hprevious

'''

actual_header = ('theorem actual196_same_predecessors_eighth' + actual_binders +
    '\n    (hu6 : columnSum d L 6 = 9) :\n    (' + actual_parent +
    ') ∧\n    ' + actual_tail)
actual_body = ''' := by
  have hprevious := ElevenSixFourteenIncomingSeventh.actual196_same_predecessors_seventh
    t f a e d F A E L hf ha he hd hL hcurrent
  have hcurrent5 := congrArg (fun w : List Nat => w.take 5) hcurrent
  change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
    columnSum d L 3,columnSum d L 4] = [1,7,15,11,6] at hcurrent5
  have hthree := ActualElevenFifthThirdGrowth.actual196_three_incoming_growths
    t f a e d F A E L 6 hf ha he hd hL (by decide) (by decide) hcurrent5
  obtain ⟨hbase,_hap,hF,hf0,hfg,hAF,hLF,_hpairs⟩ := hthree
  unfold ElevenFifthSamePredecessors.FifthHistory at hbase
  obtain ⟨_hA5,_hE6,hEA,hLE,hIncoming,_hep,hag,_hel5,_heb4,_hacases⟩ := hbase
  have heg : carry (columnSum e E) E = 1 := hIncoming.2.2.1
  obtain ⟨z,N,hz,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N := (DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) d z L N hd hz).1
  have ht3 : 3 ≤ t := by omega
  have hstepFA : step (orbit 196 (t-3)) = orbit 196 (t-2) := by
    change orbit 196 (t-3+1) = orbit 196 (t-2)
    have hi : t-3+1 = t-2 := by omega
    rw [hi]
  have hstepAE : step (orbit 196 (t-2)) = orbit 196 (t-1) := by
    change orbit 196 (t-2+1) = orbit 196 (t-1)
    have hi : t-2+1 = t-1 := by omega
    rw [hi]
  have hstepED : step (orbit 196 (t-1)) = orbit 196 t := by
    change orbit 196 (t-1+1) = orbit 196 t
    have hi : t-1+1 = t := by omega
    rw [hi]
  have haStep : Canonical (step (orbit 196 (t-3))) a A := by
    rw [hstepFA]
    exact ha
  have heStep : Canonical (step (orbit 196 (t-2))) e E := by
    rw [hstepAE]
    exact he
  have hdStep : Canonical (step (orbit 196 (t-1))) d L := by
    rw [hstepED]
    exact hd
  have hfa := (next_agrees (orbit 196 (t-3)) f a F A hf haStep).2
  have hae := (next_agrees (orbit 196 (t-2)) a e A E ha heStep).2
  have hed := (next_agrees (orbit 196 (t-1)) e d E L he hdStep).2
  have hfadm := NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f F hf
  have haadm := NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha
  have headm := NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he
  have hphysical := eighth_from_seventh
    (columnSum f F) (columnSum a A) (columnSum e E) (columnSum d L) F A E
    hfadm haadm headm hAF hEA hfg hag heg
    (fun i hi => (hfa i hi).symm)
    (fun i hi => (hae i hi).symm)
    (fun i hi => (hed i (by omega)).symm)
    hf0 hu6 hprevious.2
  exact ⟨hprevious,hphysical⟩

'''

wrapper_header = ('theorem actual196_eighth_restriction' + wrapper_binders +
    '\n    (hu6 : columnSum d L 6 = 9) :\n' +
    '    11 ≤ L ∧ (columnSum d L 7 ≤ 2 ∨ columnSum d L 7 = 9)')
wrapper_body = ''' := by
  obtain ⟨f,F,hf⟩ := canonical_exists (orbit 196 (t-3))
    (orbit_positive 196 (by decide) (t-3))
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit 196 (t-2))
    (orbit_positive 196 (by decide) (t-2))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  obtain ⟨hprevious,hF8,_he6,_ha6,_hf6,_heLow7,_heBack7,
    _haLow7,_haBack6,_ha7lo,_ha7hi,_he7lo,_he7hi,_hrem,hcases⟩ :=
    actual196_same_predecessors_eighth t f a e d F A E L hf ha he hd hL hcurrent hu6
  have hLF : L = F+3 := hprevious.1
  exact ⟨by omega,hcases⟩

'''

names = ['physical_three_growths_eighth', 'actual196_same_predecessors_eighth',
         'actual196_eighth_restriction']
source = (prefix + '\n\n'.join(helper(n) for n in
    ('next_agrees', 'back_equation', 'growth_identity')) + '\n\n' +
    physical_private + physical_header + physical_body +
    actual_header + actual_body + wrapper_header + wrapper_body +
    ''.join('#print axioms ' + n + '\n' for n in names) +
    'end ' + MODULE + '\n')
(BASE / (SHORT + '.lean.txt')).write_text(source)

examples = []
for name in names:
    binders, conclusion, args = signature(source, name)
    header = binders + ' :\n    ' + conclusion
    examples.append('example' + header + ' :=\n  ' + MODULE + '.' + name +
                    ' ' + ' '.join(args) + '\n')

audit_header = parent_metadata['audit_header'].replace(
    'P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh', MODULE)
metadata = {'module': MODULE, 'endpoints': [MODULE + '.' + n for n in names],
            'type_examples': examples, 'audit_header': audit_header,
            'audit_layout': 'batched'}
audit = (audit_header + '\n'.join(examples) + '\n' +
         ''.join('#print axioms ' + name + '\n' for name in metadata['endpoints']))
(BASE / 'ImportedAudit.lean.txt').write_text(audit)
(BASE / 'ENDPOINTS.json').write_text(json.dumps(metadata, ensure_ascii=False, indent=2) + '\n')


def pin(path):
    data = path.read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


provenance = {
    'schema': 'p196-r91-incoming-eighth-source-v1',
    'status': 'SOURCE_ONLY_UNCOMPILED_PENDING_PARENT_AND_INDEPENDENT_REVIEW',
    'module': MODULE,
    'scope': 'SAME three incoming growths for current [1,7,15,11,6,14], conditional on current coefficient6=9. Preserve all15 physical/all16 actual parent facts and derive14 incoming facts through coefficient7; current-only result11<=L and coefficient7<=2 or9. No outgoing T/R/Q assertions.',
    'coordination': {'issue': 481, 'comment': 8045185534,
                     'owner': 'direct196_frontier',
                     'separate_root_scope': 'FutureSeventhCuts outgoing join'},
    'sole_direct_import': 'P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh',
    'parent': {
        'owner_commit': 'f9b937980168491933be13ba9127deeffc5c5be5',
        'source': pin(PARENT / 'ElevenSixFourteenIncomingSeventh.lean.txt'),
        'audit': pin(PARENT / 'ImportedAudit.lean.txt'),
        'metadata': pin(PARENT / 'ENDPOINTS.json'),
        'source_review': pin(PARENT / 'direct_source_review.json'),
        'native_acceptance': None,
        'status': 'STATIC_SOURCE_API_FULL3_REVIEW_PASS_NATIVE_PENDING'
    },
    'genuine_transitive_parent': {
        'module': 'P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth',
        'carrier_commit': 'd3963e30c44bb401433e38640be0ab05cc5c97f5',
        'source': pin(PARENT / 'dependencies' / 'ActualElevenFifthThirdGrowth.lean.txt'),
        'uses': 'SAME f/a/e/d, f0=18, exact widths and three growths. No new rank-table projection.'
    },
    'bounded_arithmetic': {
        'note': pin(BASE.parent / 'r6_reflected_assessment' / 'INDEX7_CALCULATIONS.md'),
        'independent_review': pin(BASE.parent / 'r6_reflected_assessment' /
                                  'support_index7_arithmetic_review.json'),
        'used_part': 'Incoming coefficient6 and coefficient7 identities only.'
    },
    'copied_private_helpers': ['next_agrees', 'back_equation', 'growth_identity'],
    'parent_conclusion_preservation': {'physical': 15, 'actual': 16,
                                     'new_incoming_conjuncts': 14},
    'new_public_assumption': 'current coefficient6=9; the physical theorem also explicitly names f0=18. Actual statements derive f0 internally and add no age or width assumption.',
    'execution': {'new_lean_native_processes': 0, 'old_native_processes': 0,
                  'inverse_or_orbit_queries': 0, 'new_rank_or_state_census': 0,
                  'ref_mutations': 0, 'remote_publication': None},
    'payload_pins': {name: pin(BASE / name) for name in
        (SHORT + '.lean.txt', 'ImportedAudit.lean.txt', 'ENDPOINTS.json')}
}
(BASE / 'PROVENANCE.json').write_text(json.dumps(provenance, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({name: pin(BASE / name) for name in
    (SHORT + '.lean.txt', 'ImportedAudit.lean.txt', 'ENDPOINTS.json', 'PROVENANCE.json')}, indent=2))
