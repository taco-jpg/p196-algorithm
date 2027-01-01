import P196.CapActualFirstHitFirstFamilyZeroSixthLink

/-!
An arbitrary-length interior block constraint on the ORIGINAL growing-low
incoming word. The outgoing carry word is reflected, including the two
accepted source-nine port cases. Subtracting nine times that outgoing carry
gives a symmetric decimal word whose adjacent sums are the exact growing
emissions. Every contiguous block therefore has an explicit mass budget.

The original first-hit segment, original first-family entrance, SAME
zero-sixth record and whole 34-step canonical map are retained. This does
not transfer GrowingLow to an earlier time or exclude a selected branch.
-/
namespace CapActualFirstHitInteriorBlockBudget

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization DecimalMass
open SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine
open Actual196SixThirteenFirstFamilyZeroSixth
open CapActualFirstHitFirstFamilyZeroSixthLink

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The actual outgoing carry selects the zero or nine interpretation of
a source nine. No independent carry word is substituted. -/
def carryReduced (q : Nat → Nat) (i : Nat) : Nat :=
  q i - 9 * carry q (i+1)

private theorem carry_reduced_cell
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q) (hi : i<L) :
    carryReduced q i + 9 * carry q (i+1) = q i ∧
    carryReduced q i ≤ 9 := by
  have hq := ha.2.2.1 i hi
  have hc := carry_bounded q L ha.2.2.1 i (by omega)
  have he : carry q (i+1) = (q i + carry q i) / 10 := rfl
  constructor <;> unfold carryReduced <;> omega

private theorem growing_low_outgoing_reflection
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hlow : GrowingLow q L) (hi : i<L) :
    carry q (i+1) = carry q (L-i) := by
  have ht := folded_carry_transition q L i hi ha.2.2.2.1
  by_cases hnine : q i=9
  · have hp := growing_low_nine_ports q L i ha hlow hi hnine
    rw [ht.1,ht.2,hp]
  · have hq := ha.2.2.1 i hi
    have hl := carry_bounded q L ha.2.2.1 i (by omega)
    have hr := carry_bounded q L ha.2.2.1 (L-1-i) (by omega)
    rw [ht.1,ht.2]
    by_cases hsmall : q i<9 <;> omega

private theorem carry_reduced_symmetric
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hlow : GrowingLow q L) (hi : i<L) :
    carryReduced q i = carryReduced q (L-1-i) := by
  have hs := ha.2.2.2.1 i hi
  have hc := growing_low_outgoing_reflection q L i ha hlow hi
  have hind : L-1-i+1=L-i := by omega
  unfold carryReduced
  rw [← hs,hind,hc]

private theorem growing_low_reduced_emission
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hlow : GrowingLow q L) (hi : i+1<L) :
    nextColumns q L (i+1) =
      carryReduced q i + carryReduced q (i+1) := by
  have hf := column_equation q (i+1)
  have hb := column_equation q (L-1-i)
  have hs := ha.2.2.2.1 i (by omega)
  have hc := growing_low_outgoing_reflection q L i ha hlow (by omega)
  have hn := growing_low_outgoing_reflection q L (i+1) ha hlow hi
  have hind : L-1-i+1=L-i := by omega
  have hnext : L-(i+1)=L-1-i := by omega
  rw [hnext] at hn
  rw [hind,← hs,← hc,← hn] at hb
  have he := folded_emission_overflow q L (i+1) hi hlow.1
  rw [hnext] at he
  have hm : L-1-i<L := by omega
  simp only [extended,hm,if_pos] at he
  change nextColumns q L (i+1) =
    output q (i+1) + output q (L-1-i) at he
  have hri := (carry_reduced_cell q L i ha (by omega)).1
  have hrn := (carry_reduced_cell q L (i+1) ha hi).1
  omega

private theorem block_mass_identity
    (q : Nat → Nat) (L a n : Nat) (ha : Admissible L q)
    (hbound : a+n≤L) :
    wordSum (fun j => q (a+j)) n =
      wordSum (fun j => carryReduced q (a+j)) n +
      9 * wordSum (fun j => carry q (a+j+1)) n := by
  have he : wordSum (fun j => q (a+j)) n =
      wordSum (fun j =>
        carryReduced q (a+j) + 9 * carry q (a+j+1)) n := by
    apply wordSum_congr
    intro j hj
    exact (carry_reduced_cell q L (a+j) ha (by omega)).1.symm
  rw [he,wordSum_add,wordSum_mul]

private theorem adjacent_block_mass
    (r : Nat → Nat) (L a n : Nat)
    (hpairs : ∀ i, i+1<L → r i+r (i+1)≤9)
    (hbound : a+n+1≤L) :
    2 * wordSum (fun j => r (a+j)) (n+1) ≤
      9*n + r a + r (a+n) := by
  revert hbound
  induction n with
  | zero =>
      intro _hbound
      simp only [wordSum,Nat.add_zero,Nat.zero_add,Nat.mul_zero]
      omega
  | succ n ih =>
      intro hbound
      have hprev := ih (by omega)
      have hpair := hpairs (a+n) (by omega)
      have hindex : a+(n+1)=(a+n)+1 := by omega
      have hsum :
          wordSum (fun j => r (a+j)) ((n+1)+1) =
            wordSum (fun j => r (a+j)) (n+1) + r ((a+n)+1) := by
        rw [wordSum,hindex]
      change 2 * wordSum (fun j => r (a+j)) ((n+1)+1) ≤
        9*(n+1) + r a + r (a+(n+1))
      rw [hsum,hindex]
      omega

/-- Every coordinate and every positive-length block of this same word is
covered. The mass identity records the carries explicitly; neither source
nine alternative is discarded. -/
def InteriorBlockBudget (q : Nat → Nat) (L : Nat) : Prop :=
  (∀ i, i<L → carry q (i+1)=carry q (L-i)) ∧
  (∀ i, i<L →
    carryReduced q i≤9 ∧ carryReduced q i=carryReduced q (L-1-i)) ∧
  (∀ i, i+1<L →
    nextColumns q L (i+1)=carryReduced q i+carryReduced q (i+1) ∧
    carryReduced q i+carryReduced q (i+1)≤9) ∧
  (∀ a n, a+n≤L →
    wordSum (fun j => q (a+j)) n =
      wordSum (fun j => carryReduced q (a+j)) n +
      9 * wordSum (fun j => carry q (a+j+1)) n) ∧
  (∀ a n, a+n+1≤L →
    2 * wordSum (fun j => carryReduced q (a+j)) (n+1) ≤
      9*n + carryReduced q a + carryReduced q (a+n)) ∧
  (∀ a n, a+n+1≤L →
    2 * wordSum (fun j => q (a+j)) (n+1) ≤
      18 * wordSum (fun j => carry q (a+j+1)) (n+1) +
      9*n + carryReduced q a + carryReduced q (a+n))

theorem growing_low_interior_block_budget
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hlow : GrowingLow q L) : InteriorBlockBudget q L := by
  have hpairs : ∀ i, i+1<L →
      carryReduced q i+carryReduced q (i+1)≤9 := by
    intro i hi
    have hsum := growing_low_reduced_emission q L i ha hlow hi
    have hsmall := hlow.2 (i+1) (by omega)
    omega
  refine ⟨(fun i hi => growing_low_outgoing_reflection q L i ha hlow hi),
    ?_,?_,(fun a n hb => block_mass_identity q L a n ha hb),?_,?_⟩
  · intro i hi
    exact ⟨(carry_reduced_cell q L i ha hi).2,
      carry_reduced_symmetric q L i ha hlow hi⟩
  · intro i hi
    exact ⟨growing_low_reduced_emission q L i ha hlow hi,hpairs i hi⟩
  · intro a n hbound
    exact adjacent_block_mass (carryReduced q) L a n hpairs hbound
  · intro a n hbound
    have hmass := block_mass_identity q L a (n+1) ha (by omega)
    have hblock := adjacent_block_mass (carryReduced q) L a n hpairs hbound
    omega

private theorem growing_low_congr_upto
    (q r : Nat → Nat) (L : Nat)
    (heq : ∀ i, i<L → q i=r i) (hlow : GrowingLow q L) :
    GrowingLow r L := by
  have hc := carry_congr_upto q r L heq L (Nat.le_refl L)
  have hr : carry r L=1 := hc.symm.trans hlow.1
  refine ⟨hr,?_⟩
  intro i hi
  have hext := extended_congr_upto q r L heq
  have hout : nextColumns q L i=nextColumns r L i := by
    simp only [nextColumns,hlow.1,hr,Nat.one_ne_zero,if_false,
      columnSum,reflected]
    rw [hext i,hext ((L+1)-1-i)]
  rw [← hout]
  exact hlow.2 i hi

/-- The old zero-sixth witness is not replaced. Its exact 34-step symbolic
image is the ORIGINAL incoming word, on every coordinate of its true width. -/
theorem original_zero_sixth_interior_block_budget
    (tau W F t L T : Nat) (g final d : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : ZeroSixthGrowingHistory t L T d)
    (time0 : t+35=tau) :
    ZeroSixthGrowingHistory t L T d ∧
    FirstHitSegment tau W F g final ∧
    Canonical (orbit (value d L) 34) g W ∧
    (iterPairs (columnSum d L) L 34).1=W ∧
    (∀ i, i<W →
      (iterPairs (columnSum d L) L 34).2 i=columnSum g W i) ∧
    InteriorBlockBudget (iterPairs (columnSum d L) L 34).2
      (iterPairs (columnSum d L) L 34).1 := by
  have incoming := segment0.incoming
  have time1 : tau-1=t+34 := by omega
  rw [time1,LychrelCertificates.orbit_add,← old.1.2.2.2] at incoming
  have hd : Canonical (value d L) d L :=
    ⟨old.1.1,old.1.2.1,old.1.2.2.1,rfl⟩
  obtain ⟨e,he,hrep⟩ :=
    iterPairs_representation (value d L) d (columnSum d L) L 34 hd
      (fun _ _ => rfl)
  obtain ⟨hwidth,hdigits⟩ := canonical_unique he incoming
  have hrepW := hrep
  have hdigitsW := hdigits
  rw [hwidth] at hrepW hdigitsW
  have hcolumns : ∀ i, i<W →
      (iterPairs (columnSum d L) L 34).2 i=columnSum g W i := by
    intro i hi
    rw [← hrepW i hi]
    simp only [columnSum,reflected]
    rw [hdigitsW i hi,hdigitsW (W-1-i) (by omega)]
  have hg := canonical_admissible _ _ _ segment0.incoming
  have hlow := (first_hit_k1_entry_restrictions tau W F g final segment0).low_output
  have hcolumns' : ∀ i, i<W →
      columnSum g W i=(iterPairs (columnSum d L) L 34).2 i :=
    fun i hi => (hcolumns i hi).symm
  have hstate := growing_low_interior_block_budget
    (iterPairs (columnSum d L) L 34).2 W
    (admissible_congr W (columnSum g W)
      (iterPairs (columnSum d L) L 34).2 hg hcolumns')
    (growing_low_congr_upto (columnSum g W)
      (iterPairs (columnSum d L) L 34).2 W hcolumns' hlow)
  refine ⟨old,segment0,incoming,hwidth,hcolumns,?_⟩
  rw [hwidth]
  exact hstate

/-- Only the original segment is a premise. All old guarded original
branches remain in the first conjunct, and the new block budget is pulled
back only at the SAME time and canonical zero-sixth witness. -/
theorem first_hit_same_family_interior_block_budget
    (tau W F : Nat) (g final : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final) :
    ∃ p K,
      FirstHitSameFirstFamilyLink tau W F K g final p ∧
      InteriorBlockBudget (columnSum g W) W ∧
      (∀ (t L T : Nat) (d : Nat → Nat),
        ZeroSixthGrowingHistory t L T d → t+35=tau →
        (iterPairs (columnSum d L) L 34).1=W ∧
        (∀ i, i<W →
          (iterPairs (columnSum d L) L 34).2 i=columnSum g W i) ∧
        InteriorBlockBudget (iterPairs (columnSum d L) L 34).2
          (iterPairs (columnSum d L) L 34).1) := by
  obtain ⟨p,K,original⟩ :=
    first_hit_k1_same_first_family_link tau W F g final segment0
  have hlow := (first_hit_k1_entry_restrictions tau W F g final segment0).low_output
  refine ⟨p,K,original,growing_low_interior_block_budget
    (columnSum g W) W (canonical_admissible _ _ _ segment0.incoming) hlow,?_⟩
  intro t L T d old time0
  have h := original_zero_sixth_interior_block_budget
    tau W F t L T g final d segment0 old time0
  exact h.2.2.2

end CapActualFirstHitInteriorBlockBudget

#print axioms CapActualFirstHitInteriorBlockBudget.growing_low_interior_block_budget
#print axioms CapActualFirstHitInteriorBlockBudget.original_zero_sixth_interior_block_budget
#print axioms CapActualFirstHitInteriorBlockBudget.first_hit_same_family_interior_block_budget
