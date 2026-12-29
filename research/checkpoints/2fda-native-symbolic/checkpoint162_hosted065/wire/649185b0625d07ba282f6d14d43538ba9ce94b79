import P196.Actual196FourteenSourceEighteenRestriction
import P196.Actual196FourteenSourceNineReturnSlice02

/-!
Refine the same actual growing second predecessor in the c=1 Eighteen branch.
The public actual-three-large obstruction is reused from the strictly checked
ReturnSlice02, without claiming execution of the historical SevenHigh module.
Both outer incoming modes and every original carry port remain in the history.
This source is a new candidate until its own strict/replay/imported audit closes.
-/
namespace Actual196FourteenSourceEighteenOneGrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Exact private utility copy from Actual196FourteenSourceEighteenOneNongrowing.lean; source 2d834bf813cbad17f23c2956366af5fed82485e2.
private theorem nongrowing_four_view
    (u v w x : Nat) (s : List Nat) (h : NoOverflow [u,v,w,x] s 0 0) :
    ∃ A B C D p q r z, s = [A,B,C,D] ∧
      A < 19 ∧ B < 19 ∧ C < 19 ∧ D < 19 ∧ p < 2 ∧ q < 2 ∧ r < 2 ∧ z < 2 ∧
      SevenColumn.carry A p = 0 ∧ u = lowDigit A 0 + lowDigit A p ∧
      SevenColumn.carry B q = p ∧
      v = lowDigit B (SevenColumn.carry A 0) + lowDigit B q ∧
      SevenColumn.carry C r = q ∧
      w = lowDigit C (SevenColumn.carry B (SevenColumn.carry A 0)) + lowDigit C r ∧
      SevenColumn.carry D z = r ∧
      x = lowDigit D (SevenColumn.carry C (SevenColumn.carry B (SevenColumn.carry A 0))) +
        lowDigit D z := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  exact ⟨A,B,C,D,p,q,r,z,by rw [hs0,hs1,hs2,hs3],
    hA,hB,hC,hD,hp,hq,hr,hz,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩

-- Exact private utility copy from Actual196FourteenSourceEighteenRestriction.lean; source 52d3a5e6f97e6949db45bbb9921db6dd04dae1ed.
private theorem growing_actual_interior_balance
    (q : Nat → Nat) (K i A B p : Nat)
    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)
    (ho : DecimalDigits.carry q K = 1)
    (hB : 1 ≤ B) (hB8 : B ≤ 8) (hp : p < 2)
    (hprev : q (i-1) = A+9*p)
    (hlow : DecimalDigits.carry q i = p)
    (hupper : DecimalDigits.carry q (K-i+1) = p)
    (hout : nextColumns q K i = A+B) :
    q i = B+9*DecimalDigits.carry q (K-i) ∧
      DecimalDigits.carry q (i+1) = DecimalDigits.carry q (K-i) := by
  have hi0 : i-1+1 = i := by omega
  have hi1 : K-1-(i-1) = K-i := by omega
  have hi2 : K-(i-1) = K-i+1 := by omega
  have hdelay := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [hi0,hi1,hprev] at hdelay
  have hemit := folded_emission_overflow q K i hKi ho
  rw [hout,hlow,hdelay] at hemit
  change A+B = SevenColumn.lowDigit (q i) p +
    SevenColumn.lowDigit (A+9*p) (DecimalDigits.carry q (K-i)) at hemit
  have hprevious := (folded_carry_transition q K (i-1)
    (by omega) ha.2.2.2.1).2
  rw [hi1,hi2,hprev,hupper] at hprevious
  have hy : SevenColumn.carry (A+9*p) (DecimalDigits.carry q (K-i)) = p := by
    exact hprevious.symm
  have hreverse := (folded_carry_transition q K i hKi ha.2.2.2.1).2
  have hr : SevenColumn.carry (q i) (DecimalDigits.carry q (K-1-i)) =
      DecimalDigits.carry q (K-i) := by
    exact hreverse.symm
  have hbound := ha.2.2.1 i hKi
  have hzbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-i) (by omega)
  have hrbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1-i) (by omega)
  obtain ⟨hsource,hnext⟩ := growing_source_balance A B p (q i)
    (DecimalDigits.carry q (K-i)) (DecimalDigits.carry q (K-1-i))
    hB hB8 hp (by omega) (by omega) (by omega) hy hemit hr
  refine ⟨hsource,?_⟩
  change SevenColumn.carry (q i) (DecimalDigits.carry q i) =
    DecimalDigits.carry q (K-i)
  rw [hlow]
  exact hnext

/-- Symmetry rules out every width below seven for this growing source family. -/
theorem fifteen_growing_source_width
    (K a b z : Nat) (q : Nat → Nat) (hK : 4 ≤ K)
    (_ha : a < 2) (_hb : b < 2) (_hz : z < 2) (hq : Admissible K q)
    (hp : wordPrefix q 4 = [15,3+9*a,6+9*b,9*z]) : 7 ≤ K := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 1 = 3+9*a at h1
  change q 2 = 6+9*b at h2
  change q 3 = 9*z at h3
  by_cases hwide : 7 ≤ K
  · exact hwide
  · have hcases : K = 4 ∨ K = 5 ∨ K = 6 := by omega
    rcases hcases with h4 | h5 | h6
    · have hi : K-1-1 = 2 := by omega
      have hs := hq.2.2.2.1 1 (by omega)
      rw [hi,h1,h2] at hs
      omega
    · have hi : K-1-1 = 3 := by omega
      have hs := hq.2.2.2.1 1 (by omega)
      rw [hi,h1,h3] at hs
      omega
    · have hi : K-1-2 = 3 := by omega
      have hs := hq.2.2.2.1 2 (by omega)
      rw [hi,h2,h3] at hs
      omega

/-- Complete local nongrowing cases; the terminal-nine boundary is retained. -/
theorem fifteen_regular_nongrowing_cases
    (a : Nat) (ha : a < 2) (s : List Nat)
    (h : NoOverflow [15,3+9*a,15,9] s 0 0) :
    (a = 0 ∧ (s = [7,11,17,4] ∨ s = [7,11,17,9])) ∨
      (a = 1 ∧ s = [7,16,7,4]) := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 15 (3+9*a) 15 9 s h
  have hfirst : A = 7 ∧ p = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  obtain ⟨rfl,rfl⟩ := hfirst
  have hab : a = 0 ∨ a = 1 := by omega
  rcases hab with rfl | rfl
  · have hsecond : B = 11 ∧ q = 1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
      omega
    obtain ⟨rfl,rfl⟩ := hsecond
    have hthird : C = 17 ∧ r = 0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
    obtain ⟨rfl,rfl⟩ := hthird
    have hlast : D = 4 ∨ D = 9 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    refine Or.inl ⟨rfl,?_⟩
    rcases hlast with rfl | rfl
    · exact Or.inl hs
    · exact Or.inr hs
  · have hsecond : B = 16 ∧ q = 0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
      omega
    obtain ⟨rfl,rfl⟩ := hsecond
    have hthird : C = 7 ∧ r = 0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
    obtain ⟨rfl,rfl⟩ := hthird
    have hlast : D = 4 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    rcases hlast with rfl
    exact Or.inr ⟨rfl,hs⟩

/-- Complete local nongrowing cases with the original terminal bit. -/
theorem fifteen_terminal_nongrowing_cases
    (a b z : Nat) (ha : a < 2) (hb : b < 2) (hz : z < 2) (hzb : z ≤ b)
    (s : List Nat) (h : NoOverflow [15,3+9*a,6+9*b,9*z] s 0 0) :
    (a = 0 ∧ b = 0 ∧ z = 0 ∧ s = [7,11,12,9]) ∨
    (a = 0 ∧ b = 1 ∧ z = 1 ∧ (s = [7,11,17,4] ∨ s = [7,11,17,9])) ∨
    (a = 1 ∧ b = 0 ∧ z = 0 ∧ s = [7,16,2,10]) ∨
    (a = 1 ∧ b = 1 ∧ z = 0 ∧ s = [7,16,7,0]) ∨
    (a = 1 ∧ b = 1 ∧ z = 1 ∧ s = [7,16,7,4]) := by
  obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 15 (3+9*a) (6+9*b) (9*z) s h
  have hfirst : A = 7 ∧ p = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  obtain ⟨rfl,rfl⟩ := hfirst
  have hab : a = 0 ∨ a = 1 := by omega
  have hbb : b = 0 ∨ b = 1 := by omega
  rcases hab with rfl | rfl
  · have hsecond : B = 11 ∧ q = 1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
      omega
    obtain ⟨rfl,rfl⟩ := hsecond
    rcases hbb with rfl | rfl
    · have hz0 : z = 0 := by omega
      rcases hz0 with rfl
      have hthird : C = 12 ∧ r = 1 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
        omega
      obtain ⟨rfl,rfl⟩ := hthird
      have hlast : D = 9 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
        omega
      rcases hlast with rfl
      exact Or.inl ⟨rfl,rfl,rfl,hs⟩
    · have hthird : C = 17 ∧ r = 0 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
        omega
      obtain ⟨rfl,rfl⟩ := hthird
      have hlast : z = 1 ∧ (D = 4 ∨ D = 9) := by
        change (D+n)/10 = 0 at hy3
        change 9*z = (D+1)%10 + (D+n)%10 at hv3
        have hsum : D+n < 10 := by omega
        by_cases hD9 : D = 9
        · have hn0 : n = 0 := by omega
          rw [hD9,hn0] at hv3
          exact ⟨by omega,Or.inr hD9⟩
        · have hD8 : D ≤ 8 := by omega
          rw [Nat.mod_eq_of_lt (by omega : D+1 < 10),Nat.mod_eq_of_lt hsum] at hv3
          have hz1 : z = 1 := by omega
          rw [hz1] at hv3
          exact ⟨hz1,Or.inl (by omega)⟩
      obtain ⟨rfl,hlast⟩ := hlast
      refine Or.inr (Or.inl ⟨rfl,rfl,rfl,?_⟩)
      rcases hlast with rfl | rfl
      · exact Or.inl hs
      · exact Or.inr hs
  · have hsecond : B = 16 ∧ q = 0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
      omega
    obtain ⟨rfl,rfl⟩ := hsecond
    rcases hbb with rfl | rfl
    · have hz0 : z = 0 := by omega
      rcases hz0 with rfl
      have hthird : C = 2 ∧ r = 1 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
        omega
      obtain ⟨rfl,rfl⟩ := hthird
      have hlast : D = 10 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
        omega
      rcases hlast with rfl
      exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,hs⟩))
    · have hthird : C = 7 ∧ r = 0 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
        omega
      obtain ⟨rfl,rfl⟩ := hthird
      have hzb : z = 0 ∨ z = 1 := by omega
      rcases hzb with rfl | rfl
      · have hlast : D = 0 := by
          simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
          omega
        rcases hlast with rfl
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,hs⟩)))
      · have hlast : D = 4 := by
          simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
          omega
        rcases hlast with rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,hs⟩)))

/-- The existing actual-three-large obstruction forces the same earlier row to grow. -/
theorem actual_seven_high_growing_predecessor
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hzero : columnSum d L 0 = 7) (hsecond : columnSum d L 1 = v)
    (hv : v = 11 ∨ v = 16) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 4 ≤ K := by omega
  have h0 : nextColumns q K 0 = 7 := (hcols 0 (by omega)).trans hzero
  have h1 : nextColumns q K 1 = v := (hcols 1 (by omega)).trans hsecond
  have hone : DecimalDigits.carry q K = 1 := by
    by_cases ho : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
      obtain ⟨he0,he1,hp1⟩ := nongrowth_front_equations q K hq (by omega) ho
      have hb0 := DecimalDigits.carry_bounded q K hq.2.2.1 (K-1) (by omega)
      have hb1 := DecimalDigits.carry_bounded q K hq.2.2.1 (K-2) (by omega)
      have hq1 := hq.2.2.1 1 (by omega)
      have hs0 : q 0 = 3 := by omega
      have hs1 : 13 ≤ q 1 := by rcases hv with hv | hv <;> omega
      exact False.elim (actual_three_large_impossible (t-1) K e
        (by omega) (by omega) he hs0 hs1)
    · have hb := DecimalDigits.carry_bounded q K hq.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,hone] using hwidth
  exact ⟨e,K,he,hwidth,hcols,hone,hKL⟩

/-- The boundary value nine is allowed; the sharp local upper bound needed here is fourteen. -/
theorem seven_eleven_growing_third_upper
    (v w : Nat) (s : List Nat) (h : OverflowTail [11,v,w] s 16 1 1) : v ≤ 14 := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,_hs1,hB,hq,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1
  have hpb : p = 0 ∨ p = 1 := by omega
  rcases hpb with rfl | rfl
  · have hA4 : A = 4 := by omega
    simp only [hA4] at hv1
    omega
  · have hA13 : A = 13 := by omega
    simp only [hA13] at hv1
    omega

theorem seven_sixteen_growing_third_lower
    (v w : Nat) (s : List Nat) (h : OverflowTail [16,v,w] s 16 1 1) : 8 ≤ v := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,_hs1,hB,hq,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1
  omega

theorem actual_seven_high_third_bounds
    (t L v w x : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,v,w,x])
    (hv : v = 11 ∨ v = 16) :
    (v = 11 → w ≤ 14) ∧ (v = 16 → 8 ≤ w) := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change columnSum d L 0 = 7 at h0
  change columnSum d L 1 = v at h1
  obtain ⟨e,K,he,hw,hcols,ho,hKL⟩ :=
    actual_seven_high_growing_predecessor t L v d hL hd h0 h1 hv
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨_hhead,htail⟩ := growing_four_frame 7 v w x
    (by decide) (by decide) q K hq (by omega) ho hip
  constructor
  · intro hv11
    rw [hv11] at htail
    exact seven_eleven_growing_third_upper w x _ htail
  · intro hv16
    rw [hv16] at htail
    exact seven_sixteen_growing_third_lower w x _ htail

private theorem actual_fifteen_nongrowing_relation
    (t L v w x : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,v,w,x]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,v,w,x] (wordPrefix (columnSum e K) 4) 0 0 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q K 0 = 15 at he0
  have ho := forward_head_gt_ten_nongrowing q K hq (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  exact ⟨e,K,he,hKL,hw,hcols,ho,nongrowing_prefix q K 4 [15,v,w,x] hq hK ho hip⟩

theorem actual_fifteen_regular_impossible
    (t L a : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (ha : a < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,3+9*a,15,9]) : False := by
  have hq : Admissible L (columnSum d L) := canonical_admissible _ _ _ hd
  have hwide := fifteen_growing_source_width L a 1 1 (columnSum d L) hL ha
    (by decide) (by decide) hq (by simpa using hp)
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_fifteen_nongrowing_relation t L (3+9*a) 15 9 d (by omega) hd hp
  rcases fifteen_regular_nongrowing_cases a ha _ hno with ⟨_ha0,hcases⟩ | ⟨_ha1,hsource⟩
  · rcases hcases with hsource | hsource
    · have hb := (actual_seven_high_third_bounds (t-1) K 11 17 4 e
        (by omega) he hsource (Or.inl rfl)).1 rfl
      omega
    · have hb := (actual_seven_high_third_bounds (t-1) K 11 17 9 e
        (by omega) he hsource (Or.inl rfl)).1 rfl
      omega
  · have hb := (actual_seven_high_third_bounds (t-1) K 16 7 4 e
      (by omega) he hsource (Or.inr rfl)).2 rfl
    omega

/-- The original terminal family collapses without changing its actual witness. -/
theorem actual_fifteen_terminal_zero_bits
    (t L a b z : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (ha : a < 2) (hb : b < 2) (hz : z < 2) (hzb : z ≤ b)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,3+9*a,6+9*b,9*z]) :
    a = 0 ∧ b = 0 ∧ z = 0 := by
  have hq : Admissible L (columnSum d L) := canonical_admissible _ _ _ hd
  have hwide := fifteen_growing_source_width L a b z (columnSum d L) hL ha hb hz hq hp
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_fifteen_nongrowing_relation t L (3+9*a) (6+9*b) (9*z) d (by omega) hd hp
  rcases fifteen_terminal_nongrowing_cases a b z ha hb hz hzb _ hno with h0 | h1 | h2 | h3 | h4
  · exact ⟨h0.1,h0.2.1,h0.2.2.1⟩
  · obtain ⟨_ha,_hb,_hz,hcases⟩ := h1
    rcases hcases with hsource | hsource
    · have hbound := (actual_seven_high_third_bounds (t-1) K 11 17 4 e
        (by omega) he hsource (Or.inl rfl)).1 rfl
      omega
    · have hbound := (actual_seven_high_third_bounds (t-1) K 11 17 9 e
        (by omega) he hsource (Or.inl rfl)).1 rfl
      omega
  · have hbound := (actual_seven_high_third_bounds (t-1) K 16 2 10 e
      (by omega) he h2.2.2.2 (Or.inr rfl)).2 rfl
    omega
  · have hbound := (actual_seven_high_third_bounds (t-1) K 16 7 0 e
      (by omega) he h3.2.2.2 (Or.inr rfl)).2 rfl
    omega
  · have hbound := (actual_seven_high_third_bounds (t-1) K 16 7 4 e
      (by omega) he h4.2.2.2 (Or.inr rfl)).2 rfl
    omega

def SevenElevenTwelveGrowingPorts (q : Nat → Nat) (K a b z n : Nat) : Prop :=
  a < 2 ∧ b < 2 ∧ z < 2 ∧ n < 2 ∧
    DecimalDigits.carry q K = 1 ∧
    DecimalDigits.carry q 1 = 1 ∧ DecimalDigits.carry q 2 = a ∧
    DecimalDigits.carry q 3 = b ∧ DecimalDigits.carry q 4 = z ∧
    DecimalDigits.carry q (K-1) = a ∧
    DecimalDigits.carry q (K-2) = b ∧
    DecimalDigits.carry q (K-3) = z ∧
    DecimalDigits.carry q (K-4) = n ∧
    wordPrefix q 4 = [16,4+9*a,8+9*b,1+9*z]

/-- Every displayed coefficient is tied to its actual forward and reverse port. -/
theorem seven_eleven_twelve_growing_ports
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [7,11,12,9]) :
    ∃ a b z n, SevenElevenTwelveGrowingPorts q K a b z n := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 7 11 12 9
    (by decide) (by decide) q K hq hK ho hp
  change q 0 = 16 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let z := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hab : a < 2 := by
    have h := DecimalDigits.carry_bounded q K hq.2.2.1 (K-1) (by omega)
    change DecimalDigits.carry q (K-1) < 2
    omega
  have hbb : b < 2 := by
    have h := DecimalDigits.carry_bounded q K hq.2.2.1 (K-2) (by omega)
    change DecimalDigits.carry q (K-2) < 2
    omega
  have hzb : z < 2 := by
    have h := DecimalDigits.carry_bounded q K hq.2.2.1 (K-3) (by omega)
    change DecimalDigits.carry q (K-3) < 2
    omega
  have hnb : n < 2 := by
    have h := DecimalDigits.carry_bounded q K hq.2.2.1 (K-4) (by omega)
    change DecimalDigits.carry q (K-4) < 2
    omega
  have he1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have he2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  have he3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  change nextColumns q K 1 = 11 at he1
  change nextColumns q K 2 = 12 at he2
  change nextColumns q K 3 = 9 at he3
  have hi1 : K-1+1 = K := by omega
  have hi2 : K-2+1 = K-1 := by omega
  have hi3 : K-3+1 = K-2 := by omega
  have hu1 : DecimalDigits.carry q (K-1+1) = 1 := by rw [hi1]; exact ho
  have hu2 : DecimalDigits.carry q (K-2+1) = a := by rw [hi2]
  have hu3 : DecimalDigits.carry q (K-3+1) = b := by rw [hi3]
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 7 4 1 hq
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hu1 he1
  change q 1 = 4+9*a at h1
  change DecimalDigits.carry q 2 = a at hc2
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 4 8 a hq
    (by decide) (by omega) ho (by decide) (by decide) hab h1 hc2 hu2 he2
  change q 2 = 8+9*b at h2
  change DecimalDigits.carry q 3 = b at hc3
  obtain ⟨h3,hc4⟩ := growing_actual_interior_balance q K 3 8 1 b hq
    (by decide) (by omega) ho (by decide) (by decide) hbb h2 hc3 hu3 he3
  change q 3 = 1+9*z at h3
  change DecimalDigits.carry q 4 = z at hc4
  have hsource : wordPrefix q 4 = [16,4+9*a,8+9*b,1+9*z] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact ⟨a,b,z,n,hab,hbb,hzb,hnb,ho,hc1,hc2,hc3,hc4,rfl,rfl,rfl,rfl,hsource⟩

def FifteenThreeSixZeroAncestry (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [15,3,6,0] ∧ 7 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,3,6,0] (wordPrefix (columnSum e K) 4) 0 0 ∧
      wordPrefix (columnSum e K) 4 = [7,11,12,9] ∧
      ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧ H+1 = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        ∃ a b z n, SevenElevenTwelveGrowingPorts (columnSum f H) H a b z n

/-- The two earlier rows are the genuine canonical predecessors, not new inverse witnesses. -/
theorem actual_fifteen_three_six_zero_ancestry
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,3,6,0]) :
    FifteenThreeSixZeroAncestry t L d := by
  have hq : Admissible L (columnSum d L) := canonical_admissible _ _ _ hd
  have hwide := fifteen_growing_source_width L 0 0 0 (columnSum d L) hL
    (by decide) (by decide) (by decide) hq (by simpa using hp)
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_fifteen_nongrowing_relation t L 3 6 0 d (by omega) hd hp
  have hcases := fifteen_terminal_nongrowing_cases 0 0 0
    (by decide) (by decide) (by decide) (by decide) (wordPrefix (columnSum e K) 4)
    (by simpa using hno)
  have hsource : wordPrefix (columnSum e K) 4 = [7,11,12,9] := by
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · exact h0.2.2.2
    · omega
    · omega
    · omega
    · omega
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  change columnSum e K 0 = 7 at he0
  change columnSum e K 1 = 11 at he1
  obtain ⟨f,H,hf,hw2,hcols2,ho2,hHK⟩ :=
    actual_seven_high_growing_predecessor (t-1) K 11 e (by omega) he he0 he1 (Or.inl rfl)
  let q := columnSum f H
  have hq2 : Admissible H q := canonical_admissible _ _ _ hf
  have hip := (image_four q H K e (by omega) hcols2).trans hsource
  obtain ⟨a,b,z,n,hports⟩ := seven_eleven_twelve_growing_ports q H hq2 (by omega) ho2 hip
  exact ⟨hp,hwide,e,K,he,hKL,hw,hcols,ho,hno,hsource,f,H,hf,hHK,hw2,hcols2,a,b,z,n,hports⟩

def SixNineNineGrowingRefinedHistory
    (t L r c : Nat) (d : Nat → Nat) : Prop :=
  SixNineNineGrowingCases (columnSum d L) L r c ∧ r = 1 ∧ c = 1 ∧
    ∃ n, SixNineNineGrowingPorts (columnSum d L) L 0 0 0 n 0 ∧
      FifteenThreeSixZeroAncestry t L d

/-- The old cases and the exact old terminal port remain attached to the same row. -/
theorem actual_six_nine_nine_growing_refined_history
    (t L r c : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : SixNineNineGrowingCases (columnSum d L) L r c) :
    SixNineNineGrowingRefinedHistory t L r c d := by
  have hkeep := history
  obtain ⟨hc,a,b,z,n,u,hports,hcases⟩ := history
  have ha := hports.1
  have hb := hports.2.1
  have hz := hports.2.2.1
  rcases hcases with hregular | hterminal
  · obtain ⟨_hr,_hb,_hz,_hn,_hu,hsource⟩ := hregular
    exact False.elim (actual_fifteen_regular_impossible t L a d hL ha hd hsource)
  · obtain ⟨hr,huz,hzb,_hzn,hsource⟩ := hterminal
    obtain ⟨ha0,hb0,hz0⟩ := actual_fifteen_terminal_zero_bits t L a b z d
      hL ha hb hz hzb hd hsource
    have hu0 : u = 0 := by omega
    have hports0 : SixNineNineGrowingPorts (columnSum d L) L 0 0 0 n 0 := by
      simpa only [ha0,hb0,hz0,hu0] using hports
    have hsource0 : wordPrefix (columnSum d L) 4 = [15,3,6,0] := by
      simpa only [ha0,hb0,hz0,Nat.mul_zero,Nat.add_zero] using hsource
    exact ⟨hkeep,hr,hc,n,hports0,actual_fifteen_three_six_zero_ancestry t L d hL hd hsource0⟩

def TwelveEighteenGrowingRefinedAncestry
    (t L r c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r c ∧
    ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      ((H = K ∧ SixNineNineNongrowingPorts (columnSum f H) H (1+r+4*c) 0 ∧
        ThreeFourNineGrowingHistory ((t-1)-1) H r c f) ∨
       (H+1 = K ∧ SixNineNineGrowingRefinedHistory ((t-1)-1) H r c f))

/-- The nongrowing arm is retained verbatim; only the growing arm is refined. -/
theorem actual_twelve_eighteen_growing_refined_ancestry
    (t L r c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r+9*c]) :
    TwelveEighteenGrowingRefinedAncestry t L r c d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,hmodes⟩ :=
    actual_twelve_eighteen_ancestry_history t L r c d hL hr hc hd hp
  refine ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,?_⟩
  rcases hmodes with hng | hg
  · exact Or.inl hng
  · exact Or.inr ⟨hg.1,actual_six_nine_nine_growing_refined_history
      ((t-1)-1) H r c f (by omega) hf hg.2⟩

theorem twelve_eighteen_growing_refinement_preserves_ancestry
    (t L r c : Nat) (d : Nat → Nat)
    (history : TwelveEighteenGrowingRefinedAncestry t L r c d) :
    TwelveEighteenAncestryHistory t L r c d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,hmodes⟩ := history
  refine ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,?_⟩
  rcases hmodes with hng | hg
  · exact Or.inl hng
  · exact Or.inr ⟨hg.1,hg.2.1⟩

#print axioms fifteen_growing_source_width
#print axioms fifteen_regular_nongrowing_cases
#print axioms fifteen_terminal_nongrowing_cases
#print axioms actual_seven_high_growing_predecessor
#print axioms seven_eleven_growing_third_upper
#print axioms seven_sixteen_growing_third_lower
#print axioms actual_seven_high_third_bounds
#print axioms actual_fifteen_regular_impossible
#print axioms actual_fifteen_terminal_zero_bits
#print axioms seven_eleven_twelve_growing_ports
#print axioms actual_fifteen_three_six_zero_ancestry
#print axioms actual_six_nine_nine_growing_refined_history
#print axioms actual_twelve_eighteen_growing_refined_ancestry
#print axioms twelve_eighteen_growing_refinement_preserves_ancestry

end Actual196FourteenSourceEighteenOneGrowing
