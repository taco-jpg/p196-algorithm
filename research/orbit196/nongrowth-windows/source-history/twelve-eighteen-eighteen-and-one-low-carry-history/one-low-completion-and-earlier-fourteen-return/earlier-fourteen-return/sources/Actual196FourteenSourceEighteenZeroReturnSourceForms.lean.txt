import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
Bounded native preparation of the unchanged actual width-minus-two Return.
All declarations are exact original925ea source slices except recorded scalar proof refinements.
Original private utilities have visibility-only changes for cross-file reuse.
All original public statements and SAME actual witnesses are retained.
Native official replay and endpoint audit remain separate.
-/
namespace Actual196FourteenSourceEighteenZeroReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceEighteenZeroRestriction
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem mode_twelve_four
    (v w x : Nat) (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (_hK : 4 ≤ K) (hp : wordPrefix (nextColumns q K) 4 = [12,v,w,x]) :
    DecimalDigits.carry q K = 0 := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 12 at hhead
  exact forward_head_gt_ten_nongrowing q K ha (by omega)

theorem mode_small_zero_four
    (v w x : Nat) (hv : v = 3 ∨ v = 6)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 4 ≤ K) (hp : wordPrefix (nextColumns q K) 4 = [v,0,w,x]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change nextColumns q K 0 = v at h0
  change nextColumns q K 1 = 0 at h1
  have hp2 : wordPrefix (nextColumns q K) 2 = [v,0] := by rw [prefix_two,h0,h1]
  have hdead : ∀ s, OverflowTail [0] s (v+9) 1 1 → False := by
    intro s h
    obtain ⟨A,z,_tail,_hs,_hA,hz,_hy,heq,_rest⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at heq
    rcases hv with h3 | h6 <;> omega
  exact short_forward_nongrowing v [0] (by rcases hv with h3 | h6 <;> omega)
    (by rcases hv with h3 | h6 <;> omega) hdead q K ha
    (by change 2 ≤ K; omega) hp2

theorem twelve_one_seventeen_source
    (r z : Nat) (hr : r < 2) (hz : z < 2) (s : List Nat)
    (h : NoOverflow [12,1,17,2+r+9*z] s 0 0) :
    s = [6,0,18,10+(1+r+9*z)/2] := by
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,hD,hp,hq,hj,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 12 1 17 (2+r+9*z) s h
  obtain ⟨heqA,hportA,_hlowA⟩ := nongrowing_inverse_unique 12 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA6 : A = 6 := by simpa using heqA
  have hp0 : p = 0 := by simpa using hportA
  rcases hA6 with rfl
  rcases hp0 with rfl
  change 1 = lowDigit B 0 + lowDigit B q at hv1
  obtain ⟨heqB,hportB,_hlowB⟩ := nongrowing_inverse_unique 1 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have hB0 : B = 0 := by simpa using heqB
  have hq1 : q = 1 := by simpa using hportB
  rcases hB0 with rfl
  rcases hq1 with rfl
  change 17 = lowDigit C 0 + lowDigit C j at hv2
  obtain ⟨heqC,hportC,_hlowC⟩ := nongrowing_inverse_unique 17 C 0 1 j
    (by decide) (by decide) (by decide) hC (by decide) hj hy2 hv2
  have hC18 : C = 18 := by simpa using heqC
  have hj1 : j = 1 := by simpa using hportC
  rcases hC18 with rfl
  rcases hj1 with rfl
  change 2+r+9*z = lowDigit D 1 + lowDigit D n at hv3
  have hne : 2+r+9*z ≠ 9 := by
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl <;> omega
  obtain ⟨heqD,_hportD,_hlowD⟩ := nongrowing_inverse_unique (2+r+9*z) D 1 1 n
    (by omega) (by omega) hne hD (by decide) hn hy3 hv3
  have hDformula : D = 10+(1+r+9*z)/2 := by omega
  simpa only [hDformula] using hs

theorem six_zero_eighteen_source
    (r z : Nat) (hr : r < 2) (hz : z < 2) (s : List Nat)
    (h : NoOverflow [6,0,18,10+(1+r+9*z)/2] s 0 0) :
    s = [3,0,9,5+2*z] := by
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,hD,hp,hq,hj,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 6 0 18 (10+(1+r+9*z)/2) s h
  obtain ⟨heqA,hportA,_hlowA⟩ := nongrowing_inverse_unique 6 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA3 : A = 3 := by simpa using heqA
  have hp0 : p = 0 := by simpa using hportA
  rcases hA3 with rfl
  rcases hp0 with rfl
  change 0 = lowDigit B 0 + lowDigit B q at hv1
  have hBports : B = 0 ∧ q = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨hB0,hq0⟩ := hBports
  rcases hB0 with rfl
  rcases hq0 with rfl
  change 18 = lowDigit C 0 + lowDigit C j at hv2
  have hCports : C = 9 ∧ j = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  obtain ⟨hC9,hj0⟩ := hCports
  rcases hC9 with rfl
  rcases hj0 with rfl
  change 10+(1+r+9*z)/2 = lowDigit D 0 + lowDigit D n at hv3
  obtain ⟨heqD,_hportD,_hlowD⟩ := nongrowing_inverse_unique (10+(1+r+9*z)/2) D 0 0 n
    (by omega) (by omega) (by omega) hD (by decide) hn hy3 hv3
  have hDformula : D = 5+2*z := by
    have hr01 : r = 0 ∨ r = 1 := by omega
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hr01 with rfl | rfl <;> rcases hz01 with rfl | rfl
    all_goals simpa using heqD
  simpa only [hDformula] using hs

theorem ten_eighteen_family_source
    (z u v : Nat) (hz : z < 2) (hu : u < 2) (hv : v < 2) (huv : u ≤ v) (s : List Nat)
    (h : NoOverflow [10,18,9*u,2+z+9*v] s 0 0) :
    s = [5,9,4*u,10*u+(2+z+9*v)/2] := by
  have _huv_preserved := huv
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,hD,hp,hq,hj,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 10 18 (9*u) (2+z+9*v) s h
  obtain ⟨heqA,hportA,_hlowA⟩ := nongrowing_inverse_unique 10 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA5 : A = 5 := by simpa using heqA
  have hp0 : p = 0 := by simpa using hportA
  rcases hA5 with rfl
  rcases hp0 with rfl
  change 18 = lowDigit B 0 + lowDigit B q at hv1
  have hBports : B = 9 ∧ q = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨hB9,hq0⟩ := hBports
  rcases hB9 with rfl
  rcases hq0 with rfl
  change 9*u = lowDigit C 0 + lowDigit C j at hv2
  have hCports : C = 4*u ∧ j = u := by
    have hCj : C+j < 10 := by
      simp only [SevenColumn.carry] at hy2
      omega
    have hClt : C < 10 := by omega
    simp only [SevenColumn.lowDigit, Nat.add_zero,
      Nat.mod_eq_of_lt hClt, Nat.mod_eq_of_lt hCj] at hv2
    omega
  obtain ⟨hCeq,hjeq⟩ := hCports
  rw [hCeq] at hv3
  rw [hjeq] at hy3
  have hCcarry : SevenColumn.carry (4*u) 0 = 0 := by
    simp only [SevenColumn.carry]
    omega
  change 2+z+9*v = lowDigit D (SevenColumn.carry (4*u) 0) + lowDigit D n at hv3
  rw [hCcarry] at hv3
  have hne : 2+z+9*v ≠ 9 := by
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with rfl | rfl <;> omega
  obtain ⟨heqD,_hportD,_hlowD⟩ := nongrowing_inverse_unique (2+z+9*v) D 0 u n
    (by omega) (by omega) hne hD (by decide) hn hy3 hv3
  have hDformula : D = 10*u+(2+z+9*v)/2 := by simpa using heqD
  simpa only [hCeq,hDformula] using hs

theorem three_zero_nine_source
    (z : Nat) (hz : z < 2) (s : List Nat)
    (h : NoOverflow [3,0,9,5+2*z] s 0 0) :
    ∃ b, (b = 4 ∨ b = 9) ∧ s = [1,10,b,2+z] := by
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,hD,hp,hq,hj,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 3 0 9 (5+2*z) s h
  obtain ⟨heqA,hportA,_hlowA⟩ := nongrowing_inverse_unique 3 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA1 : A = 1 := by simpa using heqA
  have hp1 : p = 1 := by simpa using hportA
  rcases hA1 with rfl
  rcases hp1 with rfl
  change 0 = lowDigit B 0 + lowDigit B q at hv1
  have hBports : B = 10 ∧ q = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨hB10,hq0⟩ := hBports
  rcases hB10 with rfl
  rcases hq0 with rfl
  change 9 = lowDigit C 1 + lowDigit C j at hv2
  have hCports : (C = 4 ∨ C = 9) ∧ j = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  obtain ⟨hCcases,hj0⟩ := hCports
  rcases hj0 with rfl
  have hDformula : D = 2+z := by
    rcases hCcases with hC4 | hC9
    · rw [hC4] at hv3
      change 5+2*z = lowDigit D 0 + lowDigit D n at hv3
      obtain ⟨heqD,_hportD,_hlowD⟩ := nongrowing_inverse_unique (5+2*z) D 0 0 n
        (by omega) (by omega) (by omega) hD (by decide) hn hy3 hv3
      omega
    · rw [hC9] at hv3
      change 5+2*z = lowDigit D 1 + lowDigit D n at hv3
      obtain ⟨heqD,_hportD,_hlowD⟩ := nongrowing_inverse_unique (5+2*z) D 1 0 n
        (by omega) (by omega) (by omega) hD (by decide) hn hy3 hv3
      omega
  exact ⟨C,hCcases,by simpa only [hDformula] using hs⟩

theorem one_ten_nine_growing_source
    (z : Nat) (hz : z < 2) (s : List Nat)
    (h : OverflowTail [10,9,2+z] s 10 1 1) :
    ∃ u v, u < 2 ∧ v < 2 ∧ u ≤ v ∧ s = [18,9*u,2+z+9*v] := by
  obtain ⟨A,B,C,p,q,j,n,hs,hA,hB,hC,hp,hq,hj,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3⟩ :=
    overflow_three_view 10 9 (2+z) 10 s h
  have hAports : A = 18 ∧ p = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1
    omega
  obtain ⟨hA18,hp1⟩ := hAports
  rcases hA18 with rfl
  rcases hp1 with rfl
  change 9 = lowDigit B 1 + lowDigit 18 q at hv1
  have hBports : (B = 0 ∧ q = 0) ∨ (B = 9 ∧ q = 1 ∧ j = 1) := by
    have hq01 : q = 0 ∨ q = 1 := by omega
    rcases hq01 with rfl | rfl
    · change 9 = lowDigit B 1 + 8 at hv1
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv1
      omega
    · change 9 = lowDigit B 1 + 9 at hv1
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv1
      omega
  rcases hBports with ⟨hB0,hq0⟩ | ⟨hB9,hq1,hj1⟩
  · rcases hB0 with rfl
    rcases hq0 with rfl
    change 2+z = lowDigit C 0 + lowDigit 0 j at hv2
    have hCeq : C = 2+z+9*j := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv2
      omega
    exact ⟨0,j,by decide,hj,by omega,by simpa only [hCeq,Nat.mul_zero] using hs⟩
  · rcases hB9 with rfl
    rcases hq1 with rfl
    rcases hj1 with rfl
    change 2+z = lowDigit C 1 + 0 at hv2
    have hCeq : C = 11+z := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv2
      omega
    exact ⟨1,1,by decide,by decide,by decide,
      by simpa [hCeq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs⟩

theorem five_nine_family_nongrowing_cases
    (z u v : Nat) (hz : z < 2) (hu : u < 2) (hv : v < 2) (huv : u ≤ v)
    (s : List Nat) (h : NoOverflow [5,9,4*u,10*u+(2+z+9*v)/2] s 0 0) :
    s = [2,9,10+2*u,2*v+5*u] ∨
      (u = 0 ∧ ∃ D, s = [2,14,9,D]) ∨
      (u = 1 ∧ v = 1 ∧ s = [2,14,11,17]) := by
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,hD,hp,hq,hj,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 5 9 (4*u) (10*u+(2+z+9*v)/2) s h
  obtain ⟨heqA,hportA,_hlowA⟩ := nongrowing_inverse_unique 5 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA2 : A = 2 := by simpa using heqA
  have hp1 : p = 1 := by simpa using hportA
  rcases hA2 with rfl
  rcases hp1 with rfl
  change 9 = lowDigit B 0 + lowDigit B q at hv1
  have hBports : (B = 9 ∨ B = 14) ∧ q = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨hBcases,hq1⟩ := hBports
  rcases hq1 with rfl
  rcases hBcases with hB9 | hB14
  · rcases hB9 with rfl
    change 4*u = lowDigit C 0 + lowDigit C j at hv2
    have hCports : C = 10+2*u ∧ j = 0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
    obtain ⟨hCeq,hj0⟩ := hCports
    rcases hj0 with rfl
    rw [hCeq] at hv3
    have hCcarry : SevenColumn.carry (10+2*u) 0 = 1 := by
      simp only [SevenColumn.carry]
      omega
    change 10*u+(2+z+9*v)/2 =
      lowDigit D (SevenColumn.carry (10+2*u) 0) + lowDigit D n at hv3
    rw [hCcarry] at hv3
    have hne : 10*u+(2+z+9*v)/2 ≠ 9 := by
      have hu01 : u = 0 ∨ u = 1 := by omega
      rcases hu01 with rfl | rfl <;> omega
    obtain ⟨heqD,_hportD,_hlowD⟩ :=
      nongrowing_inverse_unique (10*u+(2+z+9*v)/2) D 1 0 n
        (by omega) (by omega) hne hD (by decide) hn hy3 hv3
    have hDformula : D = 2*v+5*u := by
      have hz01 : z = 0 ∨ z = 1 := by omega
      have hu01 : u = 0 ∨ u = 1 := by omega
      have hv01 : v = 0 ∨ v = 1 := by omega
      rcases hu01 with rfl | rfl
      · rcases hz01 with rfl | rfl <;> rcases hv01 with rfl | rfl
        all_goals simpa using heqD
      · have hvone : v = 1 := by omega
        rcases hvone with rfl
        rcases hz01 with rfl | rfl
        all_goals simpa using heqD
    exact Or.inl (by simpa only [hCeq,hDformula] using hs)
  · rcases hB14 with rfl
    change 4*u = lowDigit C 1 + lowDigit C j at hv2
    have hCports : C = 9+2*u ∧ j = 1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
    obtain ⟨hCeq,hj1⟩ := hCports
    rcases hj1 with rfl
    by_cases hu0 : u = 0
    · have hC9 : C = 9 := by omega
      exact Or.inr (Or.inl ⟨hu0,D,by simpa only [hC9] using hs⟩)
    · have hu1 : u = 1 := by omega
      have hv1 : v = 1 := by omega
      have hC11 : C = 11 := by omega
      rw [hC11] at hv3
      change 10*u+(2+z+9*v)/2 = lowDigit D 1 + lowDigit D n at hv3
      obtain ⟨heqD,_hportD,_hlowD⟩ :=
        nongrowing_inverse_unique (10*u+(2+z+9*v)/2) D 1 1 n
          (by omega) (by omega) (by omega) hD (by decide) hn hy3 hv3
      have hD17 : D = 17 := by omega
      exact Or.inr (Or.inr ⟨hu1,hv1,by simpa only [hC11,hD17] using hs⟩)

end Actual196FourteenSourceEighteenZeroReturn
