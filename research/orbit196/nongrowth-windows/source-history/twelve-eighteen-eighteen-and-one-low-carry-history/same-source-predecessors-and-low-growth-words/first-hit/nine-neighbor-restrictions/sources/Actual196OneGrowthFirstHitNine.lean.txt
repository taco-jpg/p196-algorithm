import P196.Agent104P620Witness.PalindromeBridge

/-!
Whole-word restrictions on the actual incoming growing source in the
one-addition nongrowing first-hit case. All carries are calculated from one
complete symmetric source. No freely selected carry realization, finite
prefix census, or global Fourteen entrance is used.

The final theorem retains the supplied ordinary-orbit segment, its first-hit
condition, both canonical rows, exact width change, and every output column.
It does not exclude the entire one-addition case or resolve decimal196.
-/
namespace Actual196OneGrowthFirstHitNine

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnKernel.PalindromeBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A complete growing output is low at every physical position. -/
def GrowingLow (q : Nat → Nat) (L : Nat) : Prop :=
  carry q L = 1 ∧ ∀ i, i < L + 1 → nextColumns q L i ≤ 9

private theorem adjacent_residues (q : Nat → Nat) (L i : Nat)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 1) (hi0 : 0 < i) (hi : i < L) :
    nextColumns q L i = (q i + carry q i) % 10 +
      (q (i - 1) + carry q (L - i)) % 10 := by
  have hsym := hs (L - i) (by omega)
  rw [show L - 1 - (L - i) = i - 1 by omega] at hsym
  rw [folded_emission_overflow q L i hi hc]
  simp only [extended, show L - i < L by omega, if_pos, output, hsym]

/-- The outer coefficient nine would emit ten, so it cannot occur at the
boundary of a growing source whose entire output is low. -/
theorem growing_low_head (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hlow : GrowingLow q L) : 10 ≤ q 0 := by
  have hback := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hback
  have hb := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hfirst : carry q 1 = q 0 / 10 := by
    change (q 0 + 0) / 10 = q 0 / 10
    rw [Nat.add_zero]
  have hout := next_column_overflow_outer q L ha.1 hlow.1
  have hb0 := hlow.2 0 (by omega)
  rw [hlow.1] at hback
  rw [hfirst] at hout
  omega

/-- An asymmetric nine would force the next coefficient to be the same
asymmetric nine. Iterating inside the existing finite word reaches its
outer boundary; no new source or carry sequence is selected. -/
private theorem asymmetric_nine_impossible (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hlow : GrowingLow q L) (hi : i < L)
    (hqi : q i = 9) (hlo : carry q i = 1)
    (hhi : carry q (L - 1 - i) = 0) : False := by
  have hhead := growing_low_head q L ha hlow
  have hsuffix : ∀ k, i + k < L →
      q (i + k) = 9 ∧ carry q (i + k) = 1 ∧
        carry q (L - 1 - (i + k)) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _hk
      simpa only [Nat.add_zero] using And.intro hqi (And.intro hlo hhi)
    | succ k ih =>
      intro hk
      obtain ⟨hqj,hlj,hhj⟩ := ih (by omega)
      let j := i + k
      change q j = 9 at hqj
      change carry q j = 1 at hlj
      change carry q (L - 1 - j) = 0 at hhj
      have hj : j + 1 < L := by dsimp [j]; omega
      have hnextlow : carry q (j + 1) = 1 := by
        change (q j + carry q j) / 10 = 1
        rw [hqj,hlj]
      have he := adjacent_residues q L (j + 1) ha.2.2.2.1 hlow.1
        (by omega) hj
      rw [Nat.add_sub_cancel, show L - (j + 1) = L - 1 - j by omega,
        hqj,hnextlow,hhj] at he
      have hbound := ha.2.2.1 (j + 1) hj
      have hsmall := hlow.2 (j + 1) (by omega)
      have hqnext : q (j + 1) = 9 := by omega
      have hb := carry_bounded q L ha.2.2.1 (L - 1 - (j + 1)) (by omega)
      have hback := (folded_carry_transition q L (j + 1) hj ha.2.2.2.1).2
      rw [show L - (j + 1) = L - 1 - j by omega,hhj,hqnext] at hback
      have hnextHigh : carry q (L - 1 - (j + 1)) = 0 := by omega
      change q (j + 1) = 9 ∧ carry q (j + 1) = 1 ∧
        carry q (L - 1 - (j + 1)) = 0
      exact ⟨hqnext,hnextlow,hnextHigh⟩
  have hlast := hsuffix (L - 1 - i) (by omega)
  rw [show i + (L - 1 - i) = L - 1 by omega] at hlast
  have hsym := ha.2.2.2.1 0 ha.1
  simp only [Nat.sub_zero] at hsym
  omega

/-- At every nine, the two actual incoming carries agree. Both possible
equal values remain; a nine is not excluded merely because it is present. -/
theorem growing_low_nine_ports (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hlow : GrowingLow q L) (hi : i < L)
    (hq : q i = 9) : carry q i = carry q (L - 1 - i) := by
  have hl := carry_bounded q L ha.2.2.1 i (by omega)
  have hh := carry_bounded q L ha.2.2.1 (L - 1 - i) (by omega)
  by_cases heq : carry q i = carry q (L - 1 - i)
  · exact heq
  · exfalso
    by_cases hz : carry q i = 0
    · have hreverse : carry q (L - 1 - i) = 1 := by omega
      have hsym := ha.2.2.2.1 i hi
      have hindex : L - 1 - (L - 1 - i) = i := by omega
      exact asymmetric_nine_impossible q L (L - 1 - i) ha hlow
        (by omega) (hsym.symm.trans hq) hreverse (by simpa only [hindex] using hz)
    · exact asymmetric_nine_impossible q L i ha hlow hi hq
        (by omega) (by omega)

/-- Every source nine is an interior coefficient. With zero ports it is
isolated between zeros; with one ports both neighbors are at least nine.
All index and port statements refer to the original complete word. -/
theorem growing_low_nine_neighbors (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hlow : GrowingLow q L) (hi : i < L)
    (hq : q i = 9) :
    0 < i ∧ i + 1 < L ∧
    ((carry q i = 0 ∧ carry q (L - 1 - i) = 0 ∧
        q (i - 1) = 0 ∧ q (i + 1) = 0) ∨
     (carry q i = 1 ∧ carry q (L - 1 - i) = 1 ∧
        9 ≤ q (i - 1) ∧ 9 ≤ q (i + 1))) := by
  have hhead := growing_low_head q L ha hlow
  have hi0 : 0 < i := by
    by_cases hz : i = 0
    · subst i
      omega
    · omega
  have hi1 : i + 1 < L := by
    have hsym := ha.2.2.2.1 i hi
    by_cases heq : i + 1 = L
    · rw [show L - 1 - i = 0 by omega] at hsym
      omega
    · omega
  have hports := growing_low_nine_ports q L i ha hlow hi hq
  have hloBound := carry_bounded q L ha.2.2.1 i (by omega)
  have hprevBound := carry_bounded q L ha.2.2.1 (i - 1) (by omega)
  have hnextBound := carry_bounded q L ha.2.2.1 (L - 1 - (i + 1)) (by omega)
  have hprevious := (folded_carry_transition q L (i - 1) (by omega) ha.2.2.2.1).1
  rw [show i - 1 + 1 = i by omega] at hprevious
  have hfollowing := (folded_carry_transition q L (i + 1) hi1 ha.2.2.2.1).2
  rw [show L - (i + 1) = L - 1 - i by omega] at hfollowing
  refine ⟨hi0,hi1,?_⟩
  by_cases hz : carry q i = 0
  · have hzh : carry q (L - 1 - i) = 0 := hports.symm.trans hz
    have hnlo : carry q (i + 1) = 0 := by
      change (q i + carry q i) / 10 = 0
      rw [hq,hz]
    have hback := (folded_carry_transition q L i hi ha.2.2.2.1).2
    rw [hq,hzh] at hback
    have hback0 : carry q (L - i) = 0 := by omega
    have heleft := adjacent_residues q L i ha.2.2.2.1 hlow.1 hi0 hi
    rw [hq,hz,hback0] at heleft
    have heright := adjacent_residues q L (i + 1) ha.2.2.2.1 hlow.1
      (by omega) hi1
    rw [Nat.add_sub_cancel,show L - (i + 1) = L - 1 - i by omega,
      hq,hnlo,hzh] at heright
    have hsmallLeft := hlow.2 i (by omega)
    have hsmallRight := hlow.2 (i + 1) (by omega)
    exact Or.inl ⟨hz,hzh,by omega,by omega⟩
  · have ho : carry q i = 1 := by omega
    have hoh : carry q (L - 1 - i) = 1 := hports.symm.trans ho
    exact Or.inr ⟨ho,hoh,by omega,by omega⟩

/-- A high-nine-low transition cannot occur anywhere in the incoming
source of this case. Reflection supplies the reverse orientation too. -/
theorem growing_low_high_nine_low_impossible (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hlow : GrowingLow q L) (hi : i < L)
    (hq : q i = 9) (hleft : 10 ≤ q (i - 1)) (hright : q (i + 1) ≤ 8) : False := by
  obtain ⟨_hi0,_hi1,hcases⟩ := growing_low_nine_neighbors q L i ha hlow hi hq
  rcases hcases with hzero | hone <;> omega

/-- Exact supplied first-hit segment: growth into the final canonical
source, then a nongrowing first palindrome on the same ordinary orbit. -/
structure FirstHitSegment (t W L : Nat) (g d : Nat → Nat) : Prop where
  positive_time : 1 ≤ t
  incoming : Canonical (orbit 196 (t - 1)) g W
  final_source : Canonical (orbit 196 t) d L
  incoming_growth : carry (columnSum g W) W = 1
  final_nongrowth : carry (columnSum d L) L = 0
  no_earlier_palindrome : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)
  first_palindrome : Palindrome (orbit 196 (t + 1))

/-- The original segment is a field, so its first-hit and canonical
premises are retained beside every new whole-word consequence. -/
structure EntryRestrictions (t W L : Nat) (g d : Nat → Nat) : Prop where
  segment : FirstHitSegment t W L g d
  width : W + 1 = L
  columns : ∀ i, i < L → nextColumns (columnSum g W) W i = columnSum d L i
  low_output : GrowingLow (columnSum g W) W
  source_head : 10 ≤ columnSum g W 0
  nine_ports : ∀ i, i < W → columnSum g W i = 9 →
    carry (columnSum g W) i = carry (columnSum g W) (W - 1 - i)
  nine_neighbors : ∀ i, i < W → columnSum g W i = 9 →
    0 < i ∧ i + 1 < W ∧
    ((carry (columnSum g W) i = 0 ∧ carry (columnSum g W) (W - 1 - i) = 0 ∧
        columnSum g W (i - 1) = 0 ∧ columnSum g W (i + 1) = 0) ∨
     (carry (columnSum g W) i = 1 ∧ carry (columnSum g W) (W - 1 - i) = 1 ∧
        9 ≤ columnSum g W (i - 1) ∧ 9 ≤ columnSum g W (i + 1)))

/-- Apply the restriction to the same two supplied actual canonical rows.
The old global frontier supplies such a segment in its k=1 arm; no new
global frontier or additional occurrence premise is introduced here. -/
theorem first_hit_k1_entry_restrictions (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) : EntryRestrictions t W L g d := by
  have hnext := canonical_next_overflow (orbit 196 (t - 1)) g W
    hseg.incoming hseg.incoming_growth
  change Canonical (orbit 196 (t - 1 + 1))
    (extended (columnSum g W) W) (W + 1) at hnext
  rw [show t - 1 + 1 = t by have := hseg.positive_time; omega] at hnext
  obtain ⟨hwidth,hdigits⟩ := canonical_unique hnext hseg.final_source
  have hcolumns : ∀ i, i < L →
      nextColumns (columnSum g W) W i = columnSum d L i := by
    rw [hwidth] at hdigits
    intro i hi
    simp only [nextColumns,hseg.incoming_growth,Nat.one_ne_zero,if_false]
    rw [hwidth]
    simp only [columnSum,reflected]
    rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]
  have hpal : Palindrome (step (value d L)) := by
    rw [hseg.final_source.2.2.2]
    exact hseg.first_palindrome
  have hsmall := (step_palindrome_iff_no_overflow d L hseg.final_source.1
    hseg.final_source.2.1 hseg.final_source.2.2.1 hseg.final_nongrowth).mp hpal
  have hlow : GrowingLow (columnSum g W) W := by
    refine ⟨hseg.incoming_growth,?_⟩
    intro i hi
    rw [hwidth] at hi
    rw [hcolumns i hi]
    exact hsmall i hi
  have ha := canonical_admissible (orbit 196 (t - 1)) g W hseg.incoming
  exact ⟨hseg,hwidth,hcolumns,hlow,growing_low_head _ _ ha hlow,
    fun i hi hq => growing_low_nine_ports _ _ i ha hlow hi hq,
    fun i hi hq => growing_low_nine_neighbors _ _ i ha hlow hi hq⟩

/-- A genuine first-hit segment with a high-nine-low source transition is
excluded while the original complete canonical witnesses remain fixed. -/
theorem first_hit_k1_high_nine_low_impossible (t W L i : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) (hi : i < W)
    (hq : columnSum g W i = 9) (hleft : 10 ≤ columnSum g W (i - 1))
    (hright : columnSum g W (i + 1) ≤ 8) : False := by
  have hrest := first_hit_k1_entry_restrictions t W L g d hseg
  exact growing_low_high_nine_low_impossible (columnSum g W) W i
    (canonical_admissible _ _ _ hseg.incoming) hrest.low_output hi hq hleft hright

#print axioms growing_low_head
#print axioms growing_low_nine_ports
#print axioms growing_low_nine_neighbors
#print axioms growing_low_high_nine_low_impossible
#print axioms first_hit_k1_entry_restrictions
#print axioms first_hit_k1_high_nine_low_impossible

end Actual196OneGrowthFirstHitNine
