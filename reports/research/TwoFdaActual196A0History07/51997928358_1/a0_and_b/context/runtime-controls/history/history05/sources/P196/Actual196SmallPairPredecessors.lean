import P196.Actual196AZeroTagTwoFourteenInterface
import P196.Direct196Overflow.ZeroGapASecondActual

/-! Exact two-column ordinary predecessor choices for the smaller tag-two route.
The finite local checks retain both reflected carry ports.
The actual endpoint keeps its canonical predecessor and every column link. -/

namespace Actual196SmallPairPredecessors

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def targetHead : Nat → Nat
  | 0 => 16
  | 1 => 8
  | 2 => 4
  | 3 => 2
  | 4 => 1
  | 5 => 10
  | 6 => 9
  | 7 => 4
  | 8 => 4
  | 9 => 2
  | 10 => 2
  | 11 => 1
  | _ => 0

def targetSecond : Nat → Nat
  | 0 => 10
  | 1 => 5
  | 2 => 2
  | 3 => 1
  | 4 => 0
  | 5 => 9
  | 6 => 9
  | 7 => 9
  | 8 => 14
  | 9 => 4
  | 10 => 7
  | 11 => 2
  | _ => 0

def choices : Nat → List Spec
  | 0 => [⟨0,[8,5]⟩]
  | 1 => [⟨0,[4,2]⟩]
  | 2 => [⟨0,[2,1]⟩]
  | 3 => [⟨0,[1,0]⟩,⟨1,[11,9]⟩]
  | 4 => [⟨1,[10,9]⟩]
  | 5 => [⟨0,[5,4]⟩,⟨1,[9,9]⟩]
  | 6 => [⟨0,[4,9]⟩,⟨0,[4,14]⟩,⟨1,[18,0]⟩,⟨1,[18,9]⟩]
  | 7 => [⟨0,[2,4]⟩,⟨1,[13,5]⟩,⟨1,[13,14]⟩]
  | 8 => [⟨0,[2,7]⟩]
  | 9 => [⟨0,[1,2]⟩,⟨1,[11,2]⟩,⟨1,[11,11]⟩]
  | 10 => [⟨0,[1,3]⟩,⟨1,[11,5]⟩,⟨1,[11,14]⟩]
  | 11 => [⟨1,[10,1]⟩,⟨1,[10,10]⟩]
  | _ => []

def PairFits (A B a b r s : Nat) : Prop :=
  let c := a/10
  let d := (b+c)/10
  let g := (a+r)/10
  0<a ∧ r=(b+s)/10 ∧
    if g=0 then A+10*c=2*a+r ∧ B+10*(d+r)=2*b+c+s
    else A+10*c=a+1 ∧ B+10*(d+1)=a+b+c+r

instance (A B a b r s : Nat) : Decidable (PairFits A B a b r s) := by
  unfold PairFits
  infer_instance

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

private theorem checked_4 :
    ∀ a b : Fin 19, ∀ r s : Fin 2,
      PairFits (targetHead 4) (targetSecond 4) a.val b.val r.val s.val →
      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices 4 := by
  decide +kernel

private theorem checked_5 :
    ∀ a b : Fin 19, ∀ r s : Fin 2,
      PairFits (targetHead 5) (targetSecond 5) a.val b.val r.val s.val →
      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices 5 := by
  decide +kernel

private theorem checked_6 :
    ∀ a b : Fin 19, ∀ r s : Fin 2,
      PairFits (targetHead 6) (targetSecond 6) a.val b.val r.val s.val →
      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices 6 := by
  decide +kernel

private theorem checked_7 :
    ∀ a b : Fin 19, ∀ r s : Fin 2,
      PairFits (targetHead 7) (targetSecond 7) a.val b.val r.val s.val →
      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices 7 := by
  decide +kernel

private theorem checked_8 :
    ∀ a b : Fin 19, ∀ r s : Fin 2,
      PairFits (targetHead 8) (targetSecond 8) a.val b.val r.val s.val →
      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices 8 := by
  decide +kernel

private theorem checked_9 :
    ∀ a b : Fin 19, ∀ r s : Fin 2,
      PairFits (targetHead 9) (targetSecond 9) a.val b.val r.val s.val →
      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices 9 := by
  decide +kernel

private theorem checked_10 :
    ∀ a b : Fin 19, ∀ r s : Fin 2,
      PairFits (targetHead 10) (targetSecond 10) a.val b.val r.val s.val →
      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices 10 := by
  decide +kernel

private theorem checked_11 :
    ∀ a b : Fin 19, ∀ r s : Fin 2,
      PairFits (targetHead 11) (targetSecond 11) a.val b.val r.val s.val →
      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices 11 := by
  decide +kernel

private theorem checked (n : Nat) (hn : n≤11)
    (a b : Fin 19) (r s : Fin 2)
    (h : PairFits (targetHead n) (targetSecond n) a.val b.val r.val s.val) :
    (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices n := by
  have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_0 a b r s h
  · exact checked_1 a b r s h
  · exact checked_2 a b r s h
  · exact checked_3 a b r s h
  · exact checked_4 a b r s h
  · exact checked_5 a b r s h
  · exact checked_6 a b r s h
  · exact checked_7 a b r s h
  · exact checked_8 a b r s h
  · exact checked_9 a b r s h
  · exact checked_10 a b r s h
  · exact checked_11 a b r s h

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


/-- The two columns use one source row and its reflected carry ports. -/
theorem source_pair_mem (n L : Nat) (q : Nat → Nat)
    (hn : n≤11) (ha : Admissible L q) (hL : 3≤L)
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

/-- A numerical width bound for the supplied canonical actual row. -/
theorem canonical_late_width (t L : Nat) (d : Nat → Nat)
    (ht : 99≤t) (hcan : Canonical (orbit 196 t) d L) : 28≤L := by
  obtain ⟨e,W,he,hlo,_hhi⟩ := numeric196_width_bounds t
  have hW := (SevenColumnKernel.PalindromeBridge.canonical_unique hcan he).1
  omega

/-- The complete finite choice is attached to an ordinary actual predecessor.
The predecessor's canonical digits, width, and every column equality remain
available for repeated selection and physical row-chain assembly. -/
theorem actual_pair_before (n t L : Nat) (d : Nat → Nat)
    (hn : n≤11) (ht : 100≤t)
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
  have hL := canonical_late_width t L d (by omega) hcan
  have hK := canonical_late_width (t-1) K e (by omega) he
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
#print axioms canonical_late_width
#print axioms actual_pair_before

end Actual196SmallPairPredecessors
