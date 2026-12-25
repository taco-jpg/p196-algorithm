from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent.parent
HERE = Path(__file__).resolve().parent


def pinned(relative, expected):
    path = ROOT / relative
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected, relative
    return raw.decode()


old_zero = pinned(
    'p196_thirteenth_actual_backward_zero/BThirteenthActualBackwardZero.lean.txt',
    '66cbc88e12e781c311497c72864033ec6e3543259dca17b612384f08d65f996b')
old_entry = pinned(
    'p196_original_thirteenth_backward_entry/BOriginalThirteenthBackwardEntry.lean.txt',
    '52744a1b55f04341d640703e917d737b0d72459935007f6652818bfa8e3dc4d0')

# These already source-reviewed helper bodies are private and cannot be imported.
# Preserve their exact text, without independently calculating any transition.
helpers = old_zero[old_zero.index('private theorem width13_lower'):
                   old_zero.index('/-- All m original zero-output steps')]

opens_a = '''open DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow Direct196Overflow.DeltaOneTripleOverflow
open P196Research13.BThirteenthActualSearch
open P196Research13.BThirteenthBackwardBoundary
open P196Research13.BThirteenthBackwardZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
'''

type_a = '''(m : Nat) (q : Nat → Nat → Nat)
    (ha : ∀ j, j < 13 → Admissible (width13 (m + 2) j) (q j))
    (hn : ∀ j, j < 13 → ∀ i, i < width13 (m + 2) (j + 1) →
      nextColumns (q j) (width13 (m + 2) j) i = q (j + 1) i)
    (hp : wordPrefix (q 13) (m + 4) = ZeroGapB.target m 11) :
    BoundedZeroWordPath (segment (q 0) 2 m)
      (ports13 (m + 2) q 2) (ports13 (m + 2) q (m + 2))'''

source_a = '''import P196Research13.BThirteenthActualBackwardZero

/-! The zero path retains its ordered input coefficients from the SAME
original canonical array. This is an additive interface: no previously
frozen source, path type, enumeration or native result is changed.
The copied helper bodies were private in the preceding source and remain
identical; no physical transition or numerical orbit is recomputed.
Source remains pending compilation, replay and complete imported audit. -/
namespace P196Research13.BThirteenthZeroWord
''' + opens_a + '''
inductive BoundedZeroWordPath : List Nat → List State → List State → Prop
  | refl (ss : List State) : BoundedZeroWordPath [] ss ss
  | step {a : Nat} {xs : List Nat} {ss us ts : List State}
      (hb : PortsBounded ss) (hs : PhysicalStep ss a us 0)
      (hp : BoundedZeroWordPath xs us ts) :
      BoundedZeroWordPath (a :: xs) ss ts

''' + helpers + '''/-- Every step is labelled by the corresponding original source column.
The chronological word begins at cut2 and ends immediately before the
original odd centre, with no independent choice of predecessor or label. -/
theorem actual_thirteen_zero_word_path
    ''' + type_a + ''' := by
  have hz (i : Nat) (hlo : 2 ≤ i) (hhi : i < m + 2) : q 13 i = 0 := by
    have h := exported_target_letter (q 13) m i hp (by omega)
    simpa only [if_neg (by omega : ¬ i < 2),if_pos hhi] using h
  have hpath : ∀ (n i : Nat), 2 ≤ i → i + n = m + 2 →
      BoundedZeroWordPath (segment (q 0) i n)
        (ports13 (m + 2) q i) (ports13 (m + 2) q (m + 2)) := by
    intro n
    induction n with
    | zero =>
        intro i hlo heq
        have hi : i = m + 2 := by omega
        subst i
        exact BoundedZeroWordPath.refl _
    | succ n ih =>
        intro i hlo heq
        have hi : i < m + 2 := by omega
        have hstep := actual13_step (m + 2) q ha hn i hi
        rw [hz i hlo hi] at hstep
        exact BoundedZeroWordPath.step
          (actual_ports_bounded (m + 2) q i ha (by omega))
          hstep (ih (i + 1) (by omega) (by omega))
  exact hpath m 2 (by omega) (by omega)

#print axioms actual_thirteen_zero_word_path
end P196Research13.BThirteenthZeroWord
'''

audit_a = '''import P196Research13.BThirteenthActualZeroWord
open P196Research13
open P196Research13.BThirteenthZeroWord
''' + opens_a + '\nexample ' + type_a + ''' :=
  actual_thirteen_zero_word_path m q ha hn hp

#print axioms P196Research13.BThirteenthZeroWord.actual_thirteen_zero_word_path
'''

start = old_entry.index('theorem actual_original_sharp_backward_entry_split\n')
start += len('theorem actual_original_sharp_backward_entry_split\n    ')
stop = old_entry.index(' := by\n', start)
old_type = old_entry[start:stop]
old_suffix = 'normalize (node13 m q 2) ∈ layers13 2))'
assert old_type.endswith(old_suffix)
new_suffix = '''normalize (node13 m q 2) ∈ layers13 2 ∧
          BoundedZeroWordPath (segment (q 0) 2 m)
            (ports13 (m + 2) q 2) (ports13 (m + 2) q (m + 2)) ∧
          wordPrefix (q 0) (m + 2) = [5,14] ++ segment (q 0) 2 m ∧
          halfResidue (wordPrefix (q 0) 2) = 2 ∧
          q 0 (m + 2) = 2 * e13 (m + 2) ∧ e13 (m + 2) < 10 ∧
          rewindResidue (segment (q 0) 2 m) ((11 - e13 (m + 2)) % 11) = 2 ∧
          ((ports13 (m + 2) q 2).map norm,2) ∈
            backwardResidues m ((ports13 (m + 2) q (m + 2)).map norm)
              ((11 - e13 (m + 2)) % 11)))'''
type_b = old_type[:-len(old_suffix)] + new_suffix

opens_b = '''open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow Direct196Overflow.DeltaOneTripleOverflow
open P196Research13.BThirteenthActualSearch
open P196Research13.BThirteenthLargeWidthSearch
open P196Research13.BThirteenthPrefix
open P196Research13.BThirteenthBackwardBoundary
open P196Research13.BThirteenthBackwardZero
open P196Research13.BOriginalThirteenthBackward
open P196Research13.BThirteenthZeroEntry
open P196Research13.BOriginalThirteenthBackwardEntry
open P196Research13.BTwelfthResidueSignature
open P196Research13.BThirteenthZeroWord
open P196Research13.BThirteenthBackwardResidue
open P196Research13.BThirteenthBackwardResidueSearch
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
'''

source_b = '''import P196Research13.BOriginalThirteenthBackwardEntry
import P196Research13.BThirteenthBackwardResidueSearch

/-! The unchanged original sharp hypotheses now retain the ordered source
word, every zero-step label, the original odd centre digit, and the exact
inverse-residue membership together with the existing inlet and restricted
terminal. No graph closure, mask result or P196 exclusion is asserted.
Source remains pending compilation, replay and complete imported audit. -/
namespace P196Research13.BOriginalThirteenthBackwardWord
''' + opens_b + '''
private theorem full_target_prefix (q : Nat → Nat) (m : Nat)
    (hfull : wordPrefix q (2 * m + 9) =
      ZeroGapB.target m 11 ++ [0] ++ ZeroGapB.target m 11) :
    wordPrefix q (m + 4) = ZeroGapB.target m 11 := by
  have h := congrArg (fun w : List Nat => w.take (m + 4)) hfull
  have hprefix : (wordPrefix q (2 * m + 9)).take (m + 4) =
      wordPrefix q (m + 4) := by
    simp only [wordPrefix_eq_range_map,← List.map_take,List.take_range,
      Nat.min_eq_left (by omega : m + 4 ≤ 2 * m + 9)]
  have htarget : (ZeroGapB.target m 11 ++ [0] ++ ZeroGapB.target m 11).take
      (m + 4) = ZeroGapB.target m 11 := by
    rw [← BDeltaOneFullWord.target_length m]
    simp only [List.append_assoc,List.take_left]
  change (wordPrefix q (2 * m + 9)).take (m + 4) =
    (ZeroGapB.target m 11 ++ [0] ++ ZeroGapB.target m 11).take (m + 4) at h
  rw [hprefix,htarget] at h
  exact h

private theorem source_word_split (q : Nat → Nat) (m : Nat)
    (hsource : ∃ a ∈ ([2,3,7,8] : List Nat), wordPrefix q 3 = [5,14,a]) :
    wordPrefix q (m + 2) = [5,14] ++ segment q 2 m ∧
    halfResidue (wordPrefix q 2) = 2 := by
  obtain ⟨a,_,hp⟩ := hsource
  change q 0 :: q 1 :: q 2 :: [] = 5 :: 14 :: a :: [] at hp
  simp only [List.cons.injEq] at hp
  constructor
  · change q 0 :: q 1 :: segment q 2 m = [5,14] ++ segment q 2 m
    rw [hp.1,hp.2.1]
    rfl
  · change residueStep (residueStep 0 (q 0)) (q 1) = 2
    rw [hp.1,hp.2.1]
    rfl

/-- Every input label and the residue calculation come from the SAME original
odd canonical predecessor. All prior rows, full joins, inlet and restricted
terminal fields are preserved, with no additional sharp premise. -/
theorem actual_original_sharp_backward_word_split
    ''' + type_b + ''' := by
  obtain ⟨ht125,hm23,e13,he13,hcases⟩ :=
    actual_original_sharp_backward_entry_split t m d ht hcan hp hc hpal
  refine ⟨ht125,hm23,e13,he13,?_⟩
  rcases hcases with hgrowth | ⟨hc13,q,hq0,hrows,hreach,hqual,hbackward,hsource,hentry⟩
  · exact Or.inl hgrowth
  · have htarget := full_target_prefix (q 13) m hbackward.2.2.2.2.1
    have hpath := actual_thirteen_zero_word_path m q hbackward.1
      hbackward.2.2.1 htarget
    obtain ⟨hword,hresidue2⟩ := source_word_split (q 0) m hsource
    have hw : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
    have heodd : Canonical (orbit 196 (t - 13)) e13 (2 * (m + 2) + 1) := by
      rw [hw]
      exact he13
    have hcanonicalWord : wordPrefix (columnSum e13 (2 * (m + 2) + 1))
        (m + 2) = [5,14] ++ segment (q 0) 2 m := by
      rw [hw,← hq0]
      exact hword
    have hd : e13 (m + 2) < 10 := by
      have hb := he13.2.1 (m + 2) (by omega)
      omega
    have hcenter : q 0 (m + 2) = 2 * e13 (m + 2) := by
      rw [hq0]
      change e13 (m + 2) + e13 (2 * m + 5 - 1 - (m + 2)) = 2 * e13 (m + 2)
      rw [show 2 * m + 5 - 1 - (m + 2) = m + 2 by omega]
      omega
    have hrewind := actual_late_ordinary_rewind (t - 13) (m + 2) e13
      (segment (q 0) 2 m) (by omega) heodd hcanonicalWord
    have hresiduePath := actual_late_residue_path_entry (t - 13) (m + 2) e13
      (segment (q 0) 2 m) (ports13 (m + 2) q 2) (ports13 (m + 2) q (m + 2))
      (by omega) heodd hcanonicalWord hpath
    rw [segment_length] at hresiduePath
    exact Or.inr ⟨hc13,q,hq0,hrows,hreach,hqual,hbackward,hsource,hentry,
      hpath,hword,hresidue2,hcenter,hd,hrewind,hresiduePath⟩

#print axioms actual_original_sharp_backward_word_split
end P196Research13.BOriginalThirteenthBackwardWord
'''

audit_type_b = re.sub(r'\b(h(?:t|can|p|c|pal))\b', r'_\1', type_b)
audit_b = '''import P196Research13.BOriginalThirteenthBackwardWord
open P196Research13
open P196Research13.BOriginalThirteenthBackwardWord
''' + opens_b + '\nexample ' + audit_type_b + ''' :=
  actual_original_sharp_backward_word_split t m d _ht _hcan _hp _hc _hpal

#print axioms P196Research13.BOriginalThirteenthBackwardWord.actual_original_sharp_backward_word_split
'''

outputs = [
    ('p196_thirteenth_actual_zero_word/BThirteenthActualZeroWord.lean.txt', source_a),
    ('p196_thirteenth_actual_zero_word/BThirteenthActualZeroWord.ImportedAudit.lean.txt', audit_a),
    ('p196_original_thirteenth_backward_word/BOriginalThirteenthBackwardWord.lean.txt', source_b),
    ('p196_original_thirteenth_backward_word/BOriginalThirteenthBackwardWord.ImportedAudit.lean.txt', audit_b),
]
records = []
for relative, body in outputs:
    path = ROOT / relative
    assert not path.exists(), relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body)
    raw = path.read_bytes()
    records.append({'path': relative, 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)})

receipt = {
    'status': 'SOURCE_ONLY_NATIVE_PENDING',
    'new_owned_modules': 2,
    'new_owned_endpoints': 2,
    'root_generic_residue_module_separate': 'P196Research13.BThirteenthBackwardResidueSearch',
    'no_previous_source_or_audit_changes': True,
    'word_is_exact_accepted_segment': 'SevenColumnProjection.segment (q 0) 2 m',
    'private_helpers_copied_byte_identically_from_source': '66cbc88e12e781c311497c72864033ec6e3543259dca17b612384f08d65f996b',
    'private_helper_block_sha256': hashlib.sha256(helpers.encode()).hexdigest(),
    'original_sharp_type_preserved_as_conjunct_prefix': True,
    'native_processes': 0,
    'physical_queries': 0,
    'ordinary_orbit_evaluations': 0,
    'files': records,
}
(HERE / 'preparation_receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
