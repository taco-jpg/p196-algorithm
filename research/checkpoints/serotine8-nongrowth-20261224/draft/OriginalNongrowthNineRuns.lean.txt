import P196.Direct196Nongrowth.OriginalNongrowthEmission
import P196.Agent104P620Witness.ActualPrefix
import P196.N152CarrySeparation.NeutralRunInverse

/-!
# Original-source maximal nine intervals after actual nongrowth

INACTIVE SOURCE DRAFT: not compiled or kernel-replayed.

The source predicate uses the literal original segment, four original
reset cuts, and original emissions at both physical exterior positions.
Its definition contains no carry or successor operator.

The physical normalization is supplied by the accepted lowDigits_segment
and highDigits_segment theorems. The existing exact neutral_ports_iff
supplies the run grammar. No neutral transition table, carry propagation
induction, or period-four classification is reproved here.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry
open SevenColumnProjection
open N152CarrySeparation (digits exitCarry)
open N152CarrySeparation.NeutralRunInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Representation compatibility for the two accepted forward-list normalizers. -/
private theorem nine_run_digits_model (A : List Nat) (c : Nat) :
    digits A c = lowDigits A c := by
  induction A generalizing c with
  | nil => rfl
  | cons a A ih =>
      simp only [digits, lowDigits, ih]

/-- Representation compatibility for the accepted reverse-list normalizer.
This changes list presentations only; the physical carry theorem is reused. -/
private theorem nine_run_high_model (A : List Nat) (c : Nat) :
    highDigits A c =
      (exitCarry A.reverse c, (digits A.reverse c).reverse) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
      simp only [highDigits, ih, List.reverse_cons, exit_append, digits_append,
        exitCarry, digits, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.append_nil, List.nil_append, List.cons_append]

private theorem nine_run_segment_entry (q : Nat → Nat) (a n i : Nat)
    (hi : i < n) :
    (segment q a n)[i]'(by simpa only [segment_length] using hi) = q (a + i) := by
  simp only [segment_eq_range_map, List.getElem_map, List.getElem_range',
    Nat.one_mul]

/-- Reflection is used only within the original physical word. No
disjointness between this interval and its reflection is required. -/
private theorem nine_run_segment_reverse
    (q : Nat → Nat) (L a b : Nat) (ha : Admissible L q)
    (hab : a ≤ b) (hb : b ≤ L) :
    (segment q a (b - a)).reverse = segment q (L - b) (b - a) := by
  apply List.ext_getElem
  · simp only [List.length_reverse, segment_length]
  · intro i hi hj
    have hin : i < b - a := by simpa only [segment_length] using hj
    rw [List.getElem_reverse]
    simp only [segment_length]
    rw [nine_run_segment_entry q a (b - a) (b - a - 1 - i) (by omega),
      nine_run_segment_entry q (L - b) (b - a) i hin]
    have hs := ha.2.2.2.1 (a + (b - a - 1 - i)) (by omega)
    have he : L - 1 - (a + (b - a - 1 - i)) = (L - b) + i := by omega
    exact hs.trans (congrArg q he)

private theorem nine_run_segment_bounded
    (q : Nat → Nat) (L a b : Nat) (ha : Admissible L q)
    (hab : a ≤ b) (hb : b ≤ L) :
    ∀ x ∈ segment q a (b - a), x ≤ 18 := by
  intro x hx
  rw [segment_eq_range_map] at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, hij⟩ := List.mem_range'.mp hi
  simp only [Nat.one_mul] at hij
  exact ha.2.2.1 i (by omega)

/-- The accepted list normalizers bind all four cuts to the original
physical word, including zero cuts and intervals crossing the midpoint. -/
private theorem nine_run_segment_actual
    (q : Nat → Nat) (L a b : Nat) (ha : Admissible L q)
    (hg : carry q L = 0) (hab : a ≤ b) (hb : b ≤ L) :
    exitCarry (segment q a (b - a)) (carry q a) = carry q b ∧
    exitCarry (segment q a (b - a)).reverse (carry q (L - b)) =
      carry q (L - a) ∧
    N152CarrySeparation.NeutralRunInverse.aligned
      (segment q a (b - a)) (carry q a) (carry q (L - b)) =
        segment (nextColumns q L) a (b - a) := by
  have hspan : a + (b - a) = b := by omega
  have hhigh := highDigits_segment q L a (b - a) ha.2.2.2.1 (by omega)
  rw [hspan] at hhigh
  have hhighExit :
      exitCarry (segment q a (b - a)).reverse (carry q (L - b)) =
        carry q (L - a) := by
    simpa only [nine_run_high_model] using congrArg Prod.fst hhigh
  have hhighDigits :
      (digits (segment q a (b - a)).reverse (carry q (L - b))).reverse =
        segment (fun i => output q (L - 1 - i)) a (b - a) := by
    simpa only [nine_run_high_model] using congrArg Prod.snd hhigh
  have hmirror := highDigits_segment q L (L - b) (b - a)
    ha.2.2.2.1 (by omega)
  have hcut : L - ((L - b) + (b - a)) = a := by omega
  have hend : L - (L - b) = b := by omega
  rw [hcut, hend, ← nine_run_segment_reverse q L a b ha hab hb] at hmirror
  have hlowExit :
      exitCarry (segment q a (b - a)) (carry q a) = carry q b := by
    simpa only [nine_run_high_model, List.reverse_reverse] using
      congrArg Prod.fst hmirror
  have hlowDigits :
      digits (segment q a (b - a)) (carry q a) =
        segment (output q) a (b - a) := by
    rw [nine_run_digits_model]
    exact lowDigits_segment q a (b - a)
  refine ⟨hlowExit, hhighExit, ?_⟩
  unfold N152CarrySeparation.NeutralRunInverse.aligned
  rw [hlowDigits, hhighDigits]
  apply zip_segments (fun x y => x + y) (output q)
    (fun i => output q (L - 1 - i)) (nextColumns q L)
    a a a (b - a) (b - a) (Nat.le_refl _)
  intro j hj
  simp only [nextColumns, hg, if_true, columnSum, reflected]

private theorem nine_run_segment_constant_iff
    (f : Nat → Nat) (a n v : Nat) :
    segment f a n = List.replicate n v ↔
      ∀ i, a ≤ i → i < a + n → f i = v := by
  have hm :
      (segment f a n = List.replicate n v) ↔
        ∀ i ∈ List.range' a n, f i = v := by
    simpa only [segment_eq_range_map, List.length_range'] using
      (List.map_eq_replicate_iff (l := List.range' a n) (f := f) (b := v))
  refine hm.trans ?_
  constructor
  · intro h i hai hin
    apply h i
    apply List.mem_range'.mpr
    refine ⟨i - a, by omega, ?_⟩
    simp only [Nat.one_mul]
    omega
  · intro h i hi
    obtain ⟨j, hj, hij⟩ := List.mem_range'.mp hi
    simp only [Nat.one_mul] at hij
    exact h i (by omega) (by omega)

/-- A maximal successor-nine interval described only by the complete
original source. The four route ports are fixed by original reset cuts;
the two exterior clauses retain the genuine physical boundaries. -/
def OriginalNongrowthNineRun (q : Nat → Nat) (L a b : Nat) : Prop :=
  a < b ∧ b ≤ L ∧
  (∃ li he le hi,
    OriginalResetCut q a li ∧
    OriginalResetCut q (L - a) he ∧
    OriginalResetCut q b le ∧
    OriginalResetCut q (L - b) hi ∧
    Route (state li he) (segment q a (b - a)) (state le hi)) ∧
  (a = 0 ∨ ∃ v, OriginalNongrowthEmission q L (a - 1) v ∧ v ≠ 9) ∧
  (b = L ∨ ∃ v, OriginalNongrowthEmission q L b v ∧ v ≠ 9)

/-- Exact full-word maximal-run pullback under the actual nongrowth
branch. Literal end boundaries, singleton runs, and reflected overlap
are included without additional width or independent-port premises. -/
theorem original_nongrowth_nine_run_iff
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 0) :
    OriginalNongrowthNineRun q L a b ↔
      MaximalRun (nextColumns q L) L 9 a b := by
  constructor
  · rintro ⟨hab, hb, ⟨li, he, le, hi, hli, hhe, hle, hhi, hroute⟩,
      hleft, hright⟩
    have hli' : carry q a = li :=
      (original_reset_cut_iff q L a li ha (by omega)).mp hli
    have hhe' : carry q (L - a) = he :=
      (original_reset_cut_iff q L (L - a) he ha (by omega)).mp hhe
    have hle' : carry q b = le :=
      (original_reset_cut_iff q L b le ha hb).mp hle
    have hhi' : carry q (L - b) = hi :=
      (original_reset_cut_iff q L (L - b) hi ha (by omega)).mp hhi
    have hactualRoute :
        Route (state (carry q a) (carry q (L - a)))
          (segment q a (b - a))
          (state (carry q b) (carry q (L - b))) := by
      simpa only [hli', hhe', hle', hhi'] using hroute
    have hports := (neutral_ports_iff (segment q a (b - a))
      (carry q a) (carry q (L - a)) (carry q b) (carry q (L - b))
      (carry_bounded q L ha.2.2.1 a (by omega))
      (carry_bounded q L ha.2.2.1 (L - a) (by omega))
      (carry_bounded q L ha.2.2.1 b hb)
      (carry_bounded q L ha.2.2.1 (L - b) (by omega))
      (nine_run_segment_bounded q L a b ha (by omega) hb)).mpr hactualRoute
    have hphysical := nine_run_segment_actual q L a b ha hg (by omega) hb
    have hconstant := hphysical.2.2.symm.trans hports.2.2
    simp only [segment_length] at hconstant
    have hband := (nine_run_segment_constant_iff
      (nextColumns q L) a (b - a) 9).mp hconstant
    have hspan : a + (b - a) = b := by omega
    rw [hspan] at hband
    refine ⟨hab, hb, hband, ?_, ?_⟩
    · rcases hleft with hz | ⟨v, hv, hn⟩
      · exact Or.inl hz
      · right
        have heq := (original_nongrowth_emission_iff q L (a - 1) v
          ha hg hv.1).mp hv
        rw [heq]
        exact hn
    · rcases hright with hz | ⟨v, hv, hn⟩
      · exact Or.inl hz
      · right
        have heq := (original_nongrowth_emission_iff q L b v
          ha hg hv.1).mp hv
        rw [heq]
        exact hn
  · rintro ⟨hab, hb, hband, hleft, hright⟩
    have hphysical := nine_run_segment_actual q L a b ha hg (by omega) hb
    have hconstant :
        segment (nextColumns q L) a (b - a) = List.replicate (b - a) 9 := by
      apply (nine_run_segment_constant_iff (nextColumns q L) a (b - a) 9).mpr
      intro i hai hib
      exact hband i hai (by omega)
    have haligned :
        N152CarrySeparation.NeutralRunInverse.aligned
          (segment q a (b - a)) (carry q a) (carry q (L - b)) =
            List.replicate (segment q a (b - a)).length 9 := by
      simpa only [segment_length] using hphysical.2.2.trans hconstant
    have hroute := (neutral_ports_iff (segment q a (b - a))
      (carry q a) (carry q (L - a)) (carry q b) (carry q (L - b))
      (carry_bounded q L ha.2.2.1 a (by omega))
      (carry_bounded q L ha.2.2.1 (L - a) (by omega))
      (carry_bounded q L ha.2.2.1 b hb)
      (carry_bounded q L ha.2.2.1 (L - b) (by omega))
      (nine_run_segment_bounded q L a b ha (by omega) hb)).mp
        ⟨hphysical.1, hphysical.2.1, haligned⟩
    refine ⟨hab, hb,
      ⟨carry q a, carry q (L - a), carry q b, carry q (L - b),
        ?_, ?_, ?_, ?_, hroute⟩, ?_, ?_⟩
    · exact (original_reset_cut_iff q L a (carry q a) ha (by omega)).mpr rfl
    · exact (original_reset_cut_iff q L (L - a) (carry q (L - a))
        ha (by omega)).mpr rfl
    · exact (original_reset_cut_iff q L b (carry q b) ha hb).mpr rfl
    · exact (original_reset_cut_iff q L (L - b) (carry q (L - b))
        ha (by omega)).mpr rfl
    · by_cases hz : a = 0
      · exact Or.inl hz
      · right
        refine ⟨nextColumns q L (a - 1), ?_, hleft.resolve_left hz⟩
        exact (original_nongrowth_emission_iff q L (a - 1)
          (nextColumns q L (a - 1)) ha hg (by omega)).mpr rfl
    · by_cases hz : b = L
      · exact Or.inl hz
      · right
        refine ⟨nextColumns q L b, ?_, hright.resolve_left hz⟩
        exact (original_nongrowth_emission_iff q L b
          (nextColumns q L b) ha hg (by omega)).mpr rfl

#print axioms original_nongrowth_nine_run_iff

end Direct196Nongrowth
