from pathlib import Path
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
PARENT = BASE.parent / 'incoming_eighth'
PARENT_OWNER = '81b36114ec67df8a011b101e999b6a3efaa731c5'
PARENT_MODULE = 'P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth'
SHORT = 'ElevenSixFourteenIncomingNinth'
MODULE = 'P196.Direct196Nongrowth.' + SHORT
source = (PARENT / 'ElevenSixFourteenIncomingEighth.lean.txt').read_text()


def signature(text, name):
    start = text.index('theorem ' + name) + len('theorem ' + name)
    end = text.index(' := by', start)
    header = text[start:end]
    depth, groups, group_start, colon = 0, [], None, None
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


def declaration(text, name):
    pattern = (r'(?:private )?theorem ' + re.escape(name) +
               r'\b[\s\S]*?(?=\n\n(?:private theorem|theorem|#print))')
    m = re.search(pattern, text)
    assert m, name
    return m.group(0)


def outer_tail(text):
    assert text.startswith('(')
    depth = 0
    for i, char in enumerate(text):
        if char == '(':
            depth += 1
        elif char == ')':
            depth -= 1
            if depth == 0:
                assert text[i + 1:].lstrip().startswith('∧')
                return text[i + 1:].lstrip()[1:].strip()
    raise AssertionError('outer pair missing')


pb, pp, pa = signature(source, 'physical_three_growths_eighth')
ab, ap, aa = signature(source, 'actual196_same_predecessors_eighth')
wb, _, wa = signature(source, 'actual196_eighth_restriction')
parent_tail = outer_tail(pp)


def continuation(f='f', a='a', e='e', u='u'):
    return f'''8 < F ∧ {e} 7 = 9 ∧ {a} 7 = 14 ∧
    ({f} 7 = 7 ∨ {f} 7 = 16) ∧
    carry {e} 8 = 0 ∧ carry {e} (E-8) = 1 ∧
    carry {a} 8 = 1 ∧ carry {a} (A-7) = 1 ∧
    6 ≤ {a} 8 ∧ {a} 8 ≤ 17 ∧
    9 ≤ {e} 8 ∧ {e} 8 ≤ 13 ∧
    {u} 8 = {e} 8 % 10 ∧ ({u} 8 ≤ 3 ∨ {u} 8 = 9)'''


tail = continuation()
actual_tail = continuation('(columnSum f F)', '(columnSum a A)',
                           '(columnSum e E)', '(columnSum d L)')

prefix = '''import P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth

/-!
Conditional continuation of the SAME three incoming growths through the ninth
current coefficient. When current coefficients six and seven are both nine,
the oldest eighth coefficient is seven or sixteen, and the two intermediate
eighth coefficients are fourteen and nine. The current ninth coefficient is
at most three or is nine. The complete IncomingEighth conclusion is retained.
The actual statements add no age, future-clock or palindrome premise. Interior
room follows from reflection of the SAME oldest row and its outer coefficient.
Source-only until the parent and this module pass their original native gates.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenIncomingNinth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

'''

private_proof = '''private theorem ninth_from_eighth
    (f a e u : Nat → Nat) (F A E : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hAF : A = F+1) (hEA : E = A+1)
    (hfg : carry f F = 1) (hag : carry a A = 1) (heg : carry e E = 1)
    (hfa : ∀ i, i < A → a i = nextColumns f F i)
    (hae : ∀ i, i < E → e i = nextColumns a A i)
    (heu : ∀ i, i < E+1 → u i = nextColumns e E i)
    (hf0 : f 0 = 18) (hu7 : u 7 = 9)
    (hprevious : ''' + parent_tail + ''') :
    ''' + tail + ''' := by
  obtain ⟨hF8,_he6,ha6,hf6,heLow7,heBack7,haLow7,haBack6,
    ha7Lower,ha7Upper,he7Lower,he7Upper,hu7Rem,_hu7Cases⟩ := hprevious
  have e7Nine : e 7 = 9 := by omega
  have fLow6Bound := carry_bounded f F hf.2.2.1 6 (by omega)
  have fLow8Bound := carry_bounded f F hf.2.2.1 8 (by omega)
  have fBack7Bound := carry_bounded f F hf.2.2.1 (F-7) (Nat.sub_le F 7)
  have fBack8Bound := carry_bounded f F hf.2.2.1 (F-8) (Nat.sub_le F 8)
  have aLow8Bound := carry_bounded a A ha.2.2.1 8 (by omega)
  have aBack7Bound := carry_bounded a A ha.2.2.1 (A-7) (Nat.sub_le A 7)
  have aBack8Bound := carry_bounded a A ha.2.2.1 (A-8) (Nat.sub_le A 8)
  have eBack8Bound := carry_bounded e E he.2.2.1 (E-8) (Nat.sub_le E 8)
  have fLow7 : carry f 7 = (f 6 + carry f 6) / 10 := rfl
  have fBack6 := back_equation f F 6 hf (by omega)
  change carry f (F-6) = (f 6 + carry f (F-7)) / 10 at fBack6
  have fBack7 := back_equation f F 7 hf hF8
  change carry f (F-7) = (f 7 + carry f (F-8)) / 10 at fBack7
  have aBack7 := back_equation a A 7 ha (by omega)
  change carry a (A-7) = (a 7 + carry a (A-8)) / 10 at aBack7
  have eBack7 := back_equation e E 7 he (by omega)
  change carry e (E-7) = (e 7 + carry e (E-8)) / 10 at eBack7
  have eLow8Zero : carry e 8 = 0 := by
    change (e 7 + carry e 7) / 10 = 0
    omega
  have eBack8One : carry e (E-8) = 1 := by omega
  have aToE7 := growth_identity a A 7 ha hag (by decide) (by omega)
  change nextColumns a A 7 + 10 * carry a (A-6) =
    output a 7 + a 6 + carry a (A-7) at aToE7
  rw [← hae 7 (by omega)] at aToE7
  have aOut7Bound := output_bounded a 7
  have aCol7 := column_equation a 7
  change output a 7 + 10 * carry a 8 = a 7 + carry a 7 at aCol7
  have a7Fourteen : a 7 = 14 := by
    by_cases hsmall : a 7 ≤ 8
    · have hzero : carry a (A-7) = 0 := by omega
      omega
    · by_cases hnine : a 7 = 9
      · have hout : output a 7 = 0 := by omega
        omega
      · have hone : carry a (A-7) = 1 := by omega
        omega
  have aLow8One : carry a 8 = 1 := by omega
  have aBack7One : carry a (A-7) = 1 := by omega
  have fToA7 := growth_identity f F 7 hf hfg (by decide) hF8
  change nextColumns f F 7 + 10 * carry f (F-6) =
    output f 7 + f 6 + carry f (F-7) at fToA7
  rw [← hfa 7 (by omega)] at fToA7
  have fCol7 := column_equation f 7
  change output f 7 + 10 * carry f 8 = f 7 + carry f 7 at fCol7
  have f7Balance : f 7 + carry f (F-7) = 7 + 10 * carry f 8 := by
    rcases hf6 with hseven | hsixteen <;> omega
  have f7Cases : f 7 = 7 ∨ f 7 = 16 := by
    have hbit : carry f 8 = 0 ∨ carry f 8 = 1 := by omega
    rcases hbit with hzero | hone
    · left
      omega
    · right
      omega
  have hF9 : 8 < F := by
    by_cases h : 8 < F
    · exact h
    · have hFexact : F = 8 := by omega
      have hs := hf.2.2.2.1 7 hF8
      rw [hFexact] at hs
      change f 7 = f 0 at hs
      rcases f7Cases with hseven | hsixteen <;> omega
  have fToA8 := growth_identity f F 8 hf hfg (by decide) hF9
  change nextColumns f F 8 + 10 * carry f (F-7) =
    output f 8 + f 7 + carry f (F-8) at fToA8
  rw [← hfa 8 (by omega)] at fToA8
  have fOut8Bound := output_bounded f 8
  have a8Lower : 6 ≤ a 8 := by
    rcases f7Cases with hseven | hsixteen <;> omega
  have a8Upper : a 8 ≤ 17 := by
    rcases f7Cases with hseven | hsixteen <;> omega
  have aBack9Bound := carry_bounded a A ha.2.2.1 (A-9) (Nat.sub_le A 9)
  have aLow9Bound := carry_bounded a A ha.2.2.1 9 (by omega)
  have eBack9Bound := carry_bounded e E he.2.2.1 (E-9) (Nat.sub_le E 9)
  have aBack8 := back_equation a A 8 ha (by omega)
  change carry a (A-8) = (a 8 + carry a (A-9)) / 10 at aBack8
  have eBack8 := back_equation e E 8 he (by omega)
  change carry e (E-8) = (e 8 + carry e (E-9)) / 10 at eBack8
  have e8Lower : 9 ≤ e 8 := by omega
  have aToE8 := growth_identity a A 8 ha hag (by decide) (by omega)
  change nextColumns a A 8 + 10 * carry a (A-7) =
    output a 8 + a 7 + carry a (A-8) at aToE8
  rw [← hae 8 (by omega)] at aToE8
  have aOut8Bound := output_bounded a 8
  have aCol8 := column_equation a 8
  change output a 8 + 10 * carry a 9 = a 8 + carry a 8 at aCol8
  have e8Upper : e 8 ≤ 13 := by
    by_cases hsmall : a 8 ≤ 8
    · have hzero : carry a (A-8) = 0 := by omega
      omega
    · by_cases hnine : a 8 = 9
      · have hout : output a 8 = 0 := by omega
        omega
      · have hone : carry a (A-8) = 1 := by omega
        omega
  have eToU8 := growth_identity e E 8 he heg (by decide) (by omega)
  change nextColumns e E 8 + 10 * carry e (E-7) =
    output e 8 + e 7 + carry e (E-8) at eToU8
  rw [← heu 8 (by omega)] at eToU8
  have u8Output : u 8 = output e 8 := by omega
  have eOutput : output e 8 = e 8 % 10 := by
    change (e 8 + carry e 8) % 10 = e 8 % 10
    rw [eLow8Zero,Nat.add_zero]
  have u8Remainder : u 8 = e 8 % 10 := u8Output.trans eOutput
  have u8Cases : u 8 ≤ 3 ∨ u 8 = 9 := by omega
  exact ⟨hF9,e7Nine,a7Fourteen,f7Cases,eLow8Zero,eBack8One,
    aLow8One,aBack7One,a8Lower,a8Upper,e8Lower,e8Upper,u8Remainder,u8Cases⟩

'''

physical_header = ('theorem physical_three_growths_ninth' + pb +
    '\n    (hu7 : u 7 = 9) :\n    (' + pp + ') ∧\n    ' + tail)
physical_body = ''' := by
  have hprevious := ElevenSixFourteenIncomingEighth.physical_three_growths_eighth
    f a e u F A E hf ha he hF hAF hEA hfg hag heg hfa hae heu
    hf4 hfdiff ha4 he4 hu5 hf0 hu6
  refine ⟨hprevious,?_⟩
  exact ninth_from_eighth f a e u F A E hf ha he hAF hEA hfg hag heg
    hfa hae heu hf0 hu7 hprevious.2

'''

actual_header = ('theorem actual196_same_predecessors_ninth' + ab +
    '\n    (hu7 : columnSum d L 7 = 9) :\n    (' + ap + ') ∧\n    ' + actual_tail)
parent_actual = declaration(source, 'actual196_same_predecessors_eighth')
canonical_transport = parent_actual[
    parent_actual.index('  have hcurrent5 :='):
    parent_actual.index('  have hphysical :=')]
actual_body = ''' := by
  have hprevious := ElevenSixFourteenIncomingEighth.actual196_same_predecessors_eighth
    t f a e d F A E L hf ha he hd hL hcurrent hu6
''' + canonical_transport + '''  have hphysical := ninth_from_eighth
    (columnSum f F) (columnSum a A) (columnSum e E) (columnSum d L) F A E
    hfadm haadm headm hAF hEA hfg hag heg
    (fun i hi => (hfa i hi).symm)
    (fun i hi => (hae i hi).symm)
    (fun i hi => (hed i (by omega)).symm)
    hf0 hu7 hprevious.2
  exact ⟨hprevious,hphysical⟩

'''

wrapper_header = ('theorem actual196_ninth_restriction' + wb +
    '\n    (hu7 : columnSum d L 7 = 9) :\n' +
    '    12 ≤ L ∧ (columnSum d L 8 ≤ 3 ∨ columnSum d L 8 = 9)')
wrapper_body = ''' := by
  obtain ⟨f,F,hf⟩ := canonical_exists (orbit 196 (t-3))
    (orbit_positive 196 (by decide) (t-3))
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit 196 (t-2))
    (orbit_positive 196 (by decide) (t-2))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  obtain ⟨hprevious,hF9,_he7,_ha7,_hf7,_heLow8,_heBack8,
    _haLow8,_haBack7,_ha8lo,_ha8hi,_he8lo,_he8hi,_hrem,hcases⟩ :=
    actual196_same_predecessors_ninth t f a e d F A E L hf ha he hd hL hcurrent hu6 hu7
  have hLF : L = F+3 := hprevious.1.1
  exact ⟨by omega,hcases⟩

'''

names = ['physical_three_growths_ninth', 'actual196_same_predecessors_ninth',
         'actual196_ninth_restriction']
headers = [physical_header, actual_header, wrapper_header]
arguments = [pa + ['hu7'], aa + ['hu7'], wa + ['hu7']]
helpers = '\n\n'.join(declaration(source, name) for name in
                      ['next_agrees', 'back_equation', 'growth_identity'])
full = (prefix + helpers + '\n\n' + private_proof + physical_header + physical_body +
        actual_header + actual_body + wrapper_header + wrapper_body +
        '\n'.join('#print axioms ' + name for name in names) +
        '\nend ' + MODULE + '\n')
(BASE / (SHORT + '.lean.txt')).write_text(full)

audit_header = ('import ' + MODULE + '\n' +
    'open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\n' +
    'open DecimalPrefixObstruction SevenColumnProjection\n' +
    'set_option autoImplicit false\nset_option Elab.async false\n' +
    'set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n')
examples = []
for name, header, args in zip(names, headers, arguments):
    examples.append(header.replace('theorem ' + name, 'example', 1) +
                    ' :=\n  ' + MODULE + '.' + name + ' ' + ' '.join(args) + '\n')
audit = audit_header + '\n'.join(examples) + '\n' + '\n'.join(
    '#print axioms ' + MODULE + '.' + name for name in names) + '\n'
(BASE / 'ImportedAudit.lean.txt').write_text(audit)
metadata = {'module': MODULE, 'endpoints': [MODULE + '.' + n for n in names],
            'type_examples': examples, 'audit_header': audit_header, 'audit_layout': 'batched'}
(BASE / 'ENDPOINTS.json').write_text(json.dumps(metadata, indent=2, ensure_ascii=False) + '\n')


def pin(path):
    data = path.read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


provenance = {
    'schema': 'p196-r91-incoming-ninth-source-v1',
    'status': 'SOURCE_ONLY_UNCOMPILED_PENDING_PARENT_AND_INDEPENDENT_REVIEW',
    'module': MODULE,
    'parent_owner': PARENT_OWNER,
    'parent_directory': 'research/checkpoints/serotine91-eleven-six-fourteen-incoming-eighth-20261224',
    'parent_module': PARENT_MODULE,
    'parent_source': pin(PARENT / 'ElevenSixFourteenIncomingEighth.lean.txt'),
    'parent_audit': pin(PARENT / 'ImportedAudit.lean.txt'),
    'parent_metadata': pin(PARENT / 'ENDPOINTS.json'),
    'source': pin(BASE / (SHORT + '.lean.txt')),
    'audit': pin(BASE / 'ImportedAudit.lean.txt'),
    'metadata': pin(BASE / 'ENDPOINTS.json'),
    'public_endpoints': names,
    'complete_parent_preserved': ['physical_three_growths_eighth', 'actual196_same_predecessors_eighth'],
    'new_public_premise': 'The SAME current columnSum d L 7 equals nine; prior U6=9 premise is retained.',
    'new_conclusion': 'Exact e7=9, a7=14, f7 in {7,16}; interior F>=9, exact carry relations, a8 in [6,17], e8 in [9,13], U8=e8%10 and U8<=3 or U8=9.',
    'room': 'F=8 would reflect f7 to f0=18, contradicting f7 in {7,16}. Actual L=F+3 then gives L>=12.',
    'same_rows': ['f at t-3', 'a at t-2', 'e at t-1', 'd at t'],
    'copied_private_helpers': ['next_agrees', 'back_equation', 'growth_identity'],
    'canonical_transport': 'Copied unchanged from the exact parent actual proof; accepted ThirdGrowth supplies widths, carries and f0=18. Qualified numeric196_width_bounds derives the time subtraction room internally.',
    'scope': 'Incoming algebra only; no future-clock, palindrome, new public age premise, trajectory evaluation, inverse query, census, or induction claim.',
    'new_native_executions': 0,
    'old_native_executions': 0,
    'remote_calls_during_source_authoring': 0,
    'branch_mutations': 0,
    'activation_owner': 'root'
}
(BASE / 'PROVENANCE.json').write_text(json.dumps(provenance, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({'source':provenance['source'], 'audit':provenance['audit'],
                  'metadata':provenance['metadata'], 'new_native_executions':0}, indent=2))
