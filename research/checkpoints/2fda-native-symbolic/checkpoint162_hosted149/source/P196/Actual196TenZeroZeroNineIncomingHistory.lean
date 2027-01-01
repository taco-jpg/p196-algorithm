import Lean
import P196.CapActualFifteenEightFourteenAncestorModes

/-! Actual [5,0,0] is impossible. The same actual predecessor of
[10,0,0,9,D], D=4 or 14, must grow and forces D=14.
The complete map, width, mode, strict age and terminal relation are retained. -/
namespace Actual196TenZeroZeroNineIncomingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open CapActualSixFourteenThirteenFifthIncomingModes
open CapActualThreeSevenSixNineSeventeenObstruction
open CapActualFifteenEightFourteenAncestorModes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_five_zero_zero_impossible
    (s : List Nat) (h : OverflowTail [0,0] s 14 1 1) : False := by
  obtain ⟨A,z,_s1,_hs0,_hA,hz,_hy0,he0,_tail0⟩ := overflow_uncons h
  have hfourteen : SevenColumn.lowDigit 14 z=4+z := by
    unfold SevenColumn.lowDigit
    omega
  rw [hfourteen] at he0
  omega

private theorem nongrowing_five_zero_zero_impossible
    (s : List Nat) (h : NoOverflow [5,0,0] s 0 0) : False := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=2 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 5 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,_s2,_hs1,_hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (capFifteenAncestor% zero_output_cell)
    B 0 1 b (by decide) hb hy1 he1
  have hb0 : b=0 := h1.2.1
  rw [h1.2.2,hb0] at tail1
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
  have h2 := (capFifteenAncestor% zero_output_cell)
    C 1 0 c (by decide) hc hy2 he2
  omega

theorem actual_five_zero_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,0,0]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hng := short_forward_nongrowing 5 [0,0]
    (by decide) (by decide) growing_five_zero_zero_impossible
    q K ha (by change 3≤K; omega) hip
  have hno := nongrowing_prefix q K 3 [5,0,0] ha (by omega) hng hip
  exact nongrowing_five_zero_zero_impossible _ hno

private theorem nongrowing_ten_zero_zero_source
    (s : List Nat) (h : NoOverflow [10,0,0] s 0 0) :
    s=[5,0,0] := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=5 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 10 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,_s2,hs1,_hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (capFifteenAncestor% zero_output_cell)
    B 0 0 b (by decide) hb hy1 he1
  have hB0 : B=0 := by omega
  have hb0 : b=0 := h1.2.1
  rw [h1.2.2,hb0] at tail1
  obtain ⟨C,c,s3,hs2,_hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (capFifteenAncestor% zero_output_cell)
    C 0 0 c (by decide) hc hy2 he2
  have hC0 : C=0 := by omega
  have hs3 : s3=[] := by cases tail2 <;> rfl
  rw [hs0,hs1,hs2,hs3,h0.1,hB0,hC0]

private theorem growing_ten_zero_zero_nine_source
    (D : Nat) (s : List Nat) (hD : D=4 ∨ D=14)
    (h : OverflowTail [0,0,9,D] s 9 0 1) :
    D=14 ∧ ∃ E, (E=4 ∨ E=14) ∧ s=[10,9,9,E] := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  have ha1 : a=1 := by
    unfold SevenColumn.carry at hy0
    omega
  obtain ⟨B,b,_s2,hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hAres : A%10=0 := by
    have hout := he0
    simp only [ha1,SevenColumn.lowDigit] at hout
    omega
  have hAcases : A=0 ∨ A=10 := by omega
  have hA10 : A=10 := by
    rcases hAcases with hA0 | hA10
    · have hy := hy1
      simp only [hA0,ha1,SevenColumn.carry] at hy
      omega
    · exact hA10
  have hB9 : B=9 ∧ b=0 := by
    have hout := he1
    simp only [hA10,SevenColumn.carry,SevenColumn.lowDigit] at hout
    omega
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hc0 : c=0 := by
    have hy := hy2
    simp only [hB9.1,hB9.2,SevenColumn.carry] at hy
    omega
  have hC9 : C=9 := by
    have hout := he2
    simp only [hA10,hB9.1,hc0,SevenColumn.carry,SevenColumn.lowDigit] at hout
    omega
  obtain ⟨E,e,s4,hs3,hE,he,hy3,he3,tail3⟩ := overflow_uncons tail2
  have he0 : e=0 := by
    have hy := hy3
    simp only [hC9,hc0,SevenColumn.carry] at hy
    omega
  have hout : D=SevenColumn.lowDigit E 1+9 := by
    have ho := he3
    simp only [hA10,hB9.1,hC9,he0,SevenColumn.carry,SevenColumn.lowDigit] at ho
    exact ho
  have hD14 : D=14 := by omega
  have hEcases : E=4 ∨ E=14 := by
    unfold SevenColumn.lowDigit at hout
    omega
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨hD14,E,hEcases,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hA10,hB9.1,hC9]

structure TenZeroZeroNineActualHistory
    (t L D : Nat) (d : Nat → Nat) : Prop where
  actual : Canonical (orbit 196 t) d L
  width : 5≤L
  last_cases : D=4 ∨ D=14
  word_prefix : wordPrefix (columnSum d L) 5=[10,0,0,9,D]
  positive_time : 0<t
  width_six : 6≤L
  last_fourteen : D=14
  earlier : ∃ e K E, Canonical (orbit 196 (t-1)) e K ∧
    t-1<t ∧ 5≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    (E=4 ∨ E=14) ∧ wordPrefix (columnSum e K) 5=[9,10,9,9,E] ∧
    OverflowTail [0,0,9,D] (segment (columnSum e K) 1 4) 9 0 1

theorem actual_ten_zero_zero_nine_history
    (t L D : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hD : D=4 ∨ D=14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[10,0,0,9,D]) :
    TenZeroZeroNineActualHistory t L D d := by
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv4 : v 4=D := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL6 : 6≤L := by
    by_cases hwide : 6≤L
    · exact hwide
    · have hindex : L-1-0=4 := by omega
      have href := hv.2.2.2.1 0 (by omega)
      rw [hindex] at href
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((capSixFourteenAccepted% image_five) q K L d hL hcols).trans hp
  have ho : DecimalDigits.carry q K=1 := by
    have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    by_cases hz : DecimalDigits.carry q K=0
    · have hp3 : wordPrefix (nextColumns q K) 3=[10,0,0] :=
        congrArg (fun xs : List Nat => xs.take 3) hip
      have hno := nongrowing_prefix q K 3 [10,0,0] ha (by omega) hz hp3
      have hsource := nongrowing_ten_zero_zero_source _ hno
      exact False.elim
        (actual_five_zero_zero_impossible (t-1) K e (by omega) he hsource)
    · omega
  have hKL : K+1=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_neg (by omega)] at hw
    exact hw
  have hheadOut : nextColumns q K 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0=1+SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0<19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  have hhead : q 0=9 := by
    unfold SevenColumn.lowDigit at hout
    omega
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hindex : K-1+1=K := by omega
  rw [Nat.sub_self,hindex,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4)
    (segment q 1 4) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hip
  change segment (nextColumns q K) 1 4=[0,0,9,D] at hrest
  have hlow : SevenColumn.carry 9 0=0 := by decide +kernel
  rw [hrest,hhead,hlow] at htail
  obtain ⟨hD14,E,hE,hs⟩ := growing_ten_zero_zero_nine_source D _ hD htail
  have hsource : wordPrefix q 5=[9,10,9,9,E] := by
    change q 0 :: segment q 1 4=[9,10,9,9,E]
    rw [hhead,hs]
  refine
    { actual := hd
      width := hL
      last_cases := hD
      word_prefix := hp
      positive_time := ht
      width_six := hL6
      last_fourteen := hD14
      earlier := ?_ }
  exact ⟨e,K,E,he,by omega,by omega,hKL,hw,hcols,ho,hE,hsource,htail⟩

end Actual196TenZeroZeroNineIncomingHistory

#print axioms Actual196TenZeroZeroNineIncomingHistory.actual_five_zero_zero_impossible
#print axioms Actual196TenZeroZeroNineIncomingHistory.actual_ten_zero_zero_nine_history
