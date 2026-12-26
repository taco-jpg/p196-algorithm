import P196.Actual196SmallPairPredecessors

/-! Four exact actual predecessor choices for the final tag-two return branch.
The reflected carry ports and every canonical column link are retained. -/

namespace Actual196TagTwoLastPairPredecessors

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock Actual196SmallPairPredecessors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def targetHead : Nat → Nat
  | 0 => 11
  | 1 => 5
  | 2 => 2
  | 3 => 1
  | _ => 0

def targetSecond : Nat → Nat
  | 0 => 5
  | 1 => 12
  | 2 => 16
  | 3 => 8
  | _ => 0

def choices : Nat → List Spec
  | 0 => [⟨0,[5,12]⟩]
  | 1 => [⟨0,[2,16]⟩,⟨1,[14,7]⟩,⟨1,[14,16]⟩]
  | 2 => [⟨0,[1,8]⟩]
  | 3 => [⟨1,[10,7]⟩,⟨1,[10,16]⟩]
  | _ => []

private theorem checked_0 :
    ∀ a b : Fin 19, ∀ r s : Fin 2,
      PairFits (targetHead 0) (targetSecond 0) a.val b.val r.val s.val →
      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices 0 := by
  decide +kernel

private theorem checked_1 :
    ∀ a b : Fin 19, ∀ r s : Fin 2,
      PairFits (targetHead 1) (targetSecond 1) a.val b.val r.val s.val →
      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices 1 := by
  decide +kernel

private theorem checked_2 :
    ∀ a b : Fin 19, ∀ r s : Fin 2,
      PairFits (targetHead 2) (targetSecond 2) a.val b.val r.val s.val →
      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices 2 := by
  decide +kernel

private theorem checked_3 :
    ∀ a b : Fin 19, ∀ r s : Fin 2,
      PairFits (targetHead 3) (targetSecond 3) a.val b.val r.val s.val →
      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices 3 := by
  decide +kernel

private theorem checked (n : Nat) (hn : n≤3)
    (a b : Fin 19) (r s : Fin 2)
    (h : PairFits (targetHead n) (targetSecond n) a.val b.val r.val s.val) :
    (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices n := by
  have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact checked_0 a b r s h
  · exact checked_1 a b r s h
  · exact checked_2 a b r s h
  · exact checked_3 a b r s h

private theorem actual_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) :
    DecimalDigits.carry q 1 = q 0 / 10 ∧
      DecimalDigits.carry q 2 = (q 1 + DecimalDigits.carry q 1) / 10 ∧
      DecimalDigits.carry q 3 = (q 2 + DecimalDigits.carry q 2) / 10 ∧
      DecimalDigits.carry q L =
        (q 0 + DecimalDigits.carry q (L - 1)) / 10 ∧
      DecimalDigits.carry q (L - 1) =
        (q 1 + DecimalDigits.carry q (L - 2)) / 10 ∧
      DecimalDigits.carry q (L - 2) =
        (q 2 + DecimalDigits.carry q (L - 3)) / 10 := by
  have hp0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hp2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hp0
  rw [show L - 1 - 1 = L - 2 by omega] at hp1
  rw [show L - 1 - 2 = L - 3 by omega] at hp2
  refine ⟨?_,rfl,rfl,hp0,hp1,hp2⟩
  change (q 0 + 0) / 10 = q 0 / 10
  rw [Nat.add_zero]

private theorem zero_emissions (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 0) :
    nextColumns q L 0 + 10 * DecimalDigits.carry q 1 =
        2 * q 0 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 1 + 10 *
          (DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 1)) =
        2 * q 1 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 2) ∧
      nextColumns q L 2 + 10 *
          (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 2)) =
        2 * q 2 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 3) := by
  have h0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  have h1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have h2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  simp only [Nat.zero_add,Nat.sub_zero,hg,hc0,Nat.add_zero] at h0
  simp only [Nat.reduceAdd,show L - 1 - 1 = L - 2 by omega] at h1
  simp only [Nat.reduceAdd,show L - 1 - 2 = L - 3 by omega] at h2
  exact ⟨h0,h1,h2⟩

theorem source_pair_mem (n L : Nat) (q : Nat → Nat)
    (hn : n≤3) (ha : Admissible L q) (hL : 3≤L)
    (hp : nextColumns q L 0=targetHead n ∧
      nextColumns q L 1=targetSecond n) :
    (⟨DecimalDigits.carry q L,[q 0,q 1]⟩ : Spec) ∈ choices n := by
  obtain ⟨hl1,hl2,_hl3,hr0,hr1,_hr2⟩ := actual_ports q L ha hL
  have ha0 : q 0≤18 := ha.2.2.1 0 (by omega)
  have ha1 : q 1≤18 := ha.2.2.1 1 (by omega)
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hgb := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hf : PairFits (targetHead n) (targetSecond n)
      (q 0) (q 1) (DecimalDigits.carry q (L-1))
      (DecimalDigits.carry q (L-2)) := by
    unfold PairFits
    dsimp only
    rw [← hl1,← hl2,← hr0]
    refine ⟨ha.2.1,hr1,?_⟩
    by_cases hg : DecimalDigits.carry q L=0
    · rw [if_pos hg]
      obtain ⟨he0,he1,_he2⟩ := zero_emissions q L ha hL hg
      rw [hp.1] at he0
      rw [hp.2] at he1
      exact ⟨he0,he1⟩
    · rw [if_neg hg]
      have hg1 : DecimalDigits.carry q L=1 := by omega
      have he0 := next_column_overflow_outer q L ha.1 hg1
      have he1 := next_column_overflow_interior q L 1 (by decide) (by omega)
        ha.2.2.2.1 hg1
      rw [hp.1] at he0
      simp only [Nat.reduceAdd,Nat.reduceSub,
        show L-1+1=L by omega,hg1,hp.2] at he1
      exact ⟨he0,by omega⟩
  have hc := checked n hn ⟨q 0,by omega⟩ ⟨q 1,by omega⟩
    ⟨DecimalDigits.carry q (L-1),by omega⟩
    ⟨DecimalDigits.carry q (L-2),by omega⟩ hf
  simpa only [← hr0] using hc

theorem actual_pair_before (n t L : Nat) (d : Nat → Nat)
    (hn : n≤3) (ht : 100≤t)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : columnSum d L 0=targetHead n ∧
      columnSum d L 1=targetSecond n) :
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧
      28≤K ∧
      (⟨DecimalDigits.carry (columnSum e K) K,
        [columnSum e K 0,columnSum e K 1]⟩ : Spec) ∈ choices n ∧
      K+DecimalDigits.carry (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  have hL := Actual196SmallPairPredecessors.canonical_late_width t L d (by omega) hcan
  have hK := Actual196SmallPairPredecessors.canonical_late_width (t-1) K e (by omega) he
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hW
  change (∀ i, i<L → nextColumns q K i=columnSum d L i) at hcols
  have hnext : nextColumns q K 0=targetHead n ∧
      nextColumns q K 1=targetSecond n := by
    rw [hcols 0 (by omega),hcols 1 (by omega)]
    exact hp
  have hc := source_pair_mem n K q hn ha (by omega) hnext
  have hg := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  have hsum : K+DecimalDigits.carry q K=L := by
    by_cases hz : DecimalDigits.carry q K=0
    · simpa only [nextWidth,hz,if_true,Nat.add_zero] using hW
    · have ho : DecimalDigits.carry q K=1 := by omega
      simpa only [nextWidth,ho,Nat.one_ne_zero,if_false] using hW
  exact ⟨e,K,he,hK,hc,hsum,hcols⟩

#print axioms source_pair_mem
#print axioms actual_pair_before
end Actual196TagTwoLastPairPredecessors
