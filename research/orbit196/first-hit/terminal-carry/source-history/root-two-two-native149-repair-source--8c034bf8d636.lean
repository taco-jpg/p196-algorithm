import Lean
import P196.CapActualFifteenEightFourteenAncestorModes

/-!
Continue the actual [2,2,1,0,10] ancestor left by the three-flat c=0 history.
The same canonical predecessor, complete map, width, mode and strict age are
retained. Both surviving immediate modes remain explicit; this is not an
exclusion of the ancestor or a resolution of the original conjecture.
-/
namespace Actual196TwoTwoOneZeroTenIncomingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open CapActualSixFourteenThirteenFifthIncomingModes
open CapActualThreeSevenSixNineSeventeenObstruction
open CapActualFifteenEightFourteenAncestorModes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_two_two_one_zero_ten_source
    (s : List Nat) (h : NoOverflow [2,2,1,0,10] s 0 0) :
    s=[1,1,0,10,4] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 2 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 2 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=0 ∧ z2=1 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 1 C 0 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,_s4,hs3,_hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hzero := (capFifteenAncestor% zero_output_cell)
    D 0 1 z3 (by decide) hz3 hy3 he3
  have hD10 : D=10 := by omega
  have hz30 : z3=0 := by omega
  have hDcarry : SevenColumn.carry D 0=1 := hzero.2.2
  rw [hDcarry,hz30] at tail3
  obtain ⟨E,z4,s5,hs4,hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : E=4 ∧ z4=1 ∧ SevenColumn.carry E 1=0 := by
    simpa using nongrowing_inverse_unique 10 E 1 0 z4
      (by decide) (by decide) (by decide) hE (by decide) hz4 hy4 he4
  have hs5 : s5=[] := by cases tail4 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,hD10,h4.1]

private theorem growing_one_one_zero_ten_four_source
    (s : List Nat) (h : OverflowTail [1,0,10,4] s 10 1 1) :
    ∃ D, (D=4 ∨ D=14) ∧ s=[0,0,9,D] := by
  obtain ⟨A,a,_s1,hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hten : SevenColumn.lowDigit 10 a=a := by
    unfold SevenColumn.lowDigit
    omega
  have hres : 1=SevenColumn.lowDigit A 1+a := by omega
  obtain ⟨hAshape,hAlower⟩ :=
    (capFifteenAncestor% zero_residue_source) A a b hA ha hb hy1 hres
  rw [hAlower] at tail1
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,d,s4,hs3,hD,hd,hy3,he3,tail3⟩ := overflow_uncons tail2
  have ha0 : a=0 := by
    by_cases hz : a=0
    · exact hz
    · have ha1 : a=1 := by omega
      have hb1 : b=1 := by
        have hy := hy1
        simp only [hAshape,ha1,SevenColumn.carry] at hy
        omega
      have hB9 : B=9 := by
        have hout := he1
        simp only [hAlower,hAshape,ha1,hb1,SevenColumn.lowDigit,SevenColumn.carry,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add] at hout
        omega
      have hc1 : c=1 := by
        have hy := hy2
        simp only [hB9,hb1,SevenColumn.carry] at hy
        omega
      have hout := he2
      simp only [hB9,ha1,hc1,SevenColumn.lowDigit,SevenColumn.carry] at hout
      omega
  have hB0 : B=0 ∧ b=0 := by
    have hout := he1
    have hy := hy2
    simp only [hAlower,hAshape,ha0,SevenColumn.lowDigit,SevenColumn.carry,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add] at hout
    unfold SevenColumn.carry at hy
    omega
  have hC9 : C=9 ∧ c=1 := by
    have hout := he2
    simp only [hB0.1,ha0,SevenColumn.lowDigit,SevenColumn.carry] at hout
    omega
  have hd1 : d=1 := by
    have hy := hy3
    simp only [hC9.1,hC9.2,SevenColumn.carry] at hy
    omega
  have hDcases : D=4 ∨ D=14 := by
    have hout := he3
    simp only [hB0.1,ha0,hC9.1,hd1,SevenColumn.lowDigit,SevenColumn.carry] at hout
    omega
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,hDcases,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hAshape,ha0,hB0.1,hC9.1]

private theorem growing_two_two_one_zero_ten_source
    (s : List Nat) (h : OverflowTail [2,1,0,10] s 11 1 1) :
    ∃ a D, a<2 ∧ (D=0 ∨ D=10) ∧ s=[9*a,10,9,D] := by
  obtain ⟨A,a,_s1,hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have heleven : SevenColumn.lowDigit 11 a=1+a := by
    unfold SevenColumn.lowDigit
    omega
  have hres : 1=SevenColumn.lowDigit A 1+a := by omega
  obtain ⟨hAshape,hAlower⟩ :=
    (capFifteenAncestor% zero_residue_source) A a b hA ha hb hy1 hres
  rw [hAlower] at tail1
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := overflow_uncons tail2
  have hshape : B=10 ∧ b=1 ∧ C=9 ∧ c=0 := by
    have hacases : a=0 ∨ a=1 := by omega
    rcases hacases with ha0 | ha1
    · have hout1 := he1
      have hout2 := he2
      have hreverse := hy2
      simp only [hAlower,hAshape,ha0,SevenColumn.lowDigit,SevenColumn.carry,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
        at hout1 hout2 hreverse
      omega
    · have hout1 := he1
      have hout2 := he2
      have hreverse1 := hy1
      have hreverse2 := hy2
      simp only [hAlower,hAshape,ha1,SevenColumn.lowDigit,SevenColumn.carry,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
        at hout1 hout2 hreverse1 hreverse2
      omega
  have hn0 : n=0 := by
    have hy := hy3
    simp only [hshape.2.2.1,hshape.2.2.2,SevenColumn.carry] at hy
    omega
  have hBlower : SevenColumn.carry B a=1 := by
    simp only [hshape.1,SevenColumn.carry]
    omega
  have hDcases : D=0 ∨ D=10 := by
    have hout := he3
    simp only [hBlower,hshape.2.2.1,hn0,SevenColumn.lowDigit,SevenColumn.carry]
      at hout
    omega
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨a,D,ha,hDcases,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hAshape,hshape.1,hshape.2.2.1]

def OneOneZeroTenFourHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 5≤L ∧
  wordPrefix (columnSum d L) 5=[1,1,0,10,4] ∧ 0<t ∧
  ∃ e K D, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    (D=4 ∨ D=14) ∧ wordPrefix (columnSum e K) 5=[10,0,0,9,D] ∧
    OverflowTail [1,0,10,4] (segment (columnSum e K) 1 4) 10 1 1

theorem actual_one_one_zero_ten_four_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,1,0,10,4]) :
    OneOneZeroTenFourHistory t L d := by
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv4 : v 4=4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL6 : 6≤L := by
    by_cases hwide : 6≤L
    · exact hwide
    · have hL5 : L=5 := by omega
      have href := hv.2.2.2.1 0 (by omega)
      rw [hL5] at href
      change v 0=v 4 at href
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
    · have hno := nongrowing_prefix q K 5 [1,1,0,10,4] ha (by omega) hz hip
      obtain ⟨A,z,_s1,hs0,hA,hz0,hy0,he0,_tail0⟩ := nongrowing_uncons hno
      have h0 : A=0 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
        simpa using nongrowing_inverse_unique 1 A 0 0 z
          (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
      have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hs0
      have hpositive := ha.2.1
      omega
    · omega
  have hKL : K+1=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_neg (by omega)] at hw
    exact hw
  obtain ⟨hhead,htail⟩ := (capSixFourteenAccepted% growing_five_frame)
    1 1 0 10 4 (by decide) (by decide) q K ha (by omega) ho hip
  obtain ⟨D,hD,hs⟩ := growing_one_one_zero_ten_four_source _ htail
  have hsource : wordPrefix q 5=[10,0,0,9,D] := by
    change q 0 :: segment q 1 4=[10,0,0,9,D]
    rw [hhead,hs]
  exact ⟨hd,hL,hp,ht,e,K,D,he,by omega,hKL,hw,hcols,ho,hD,hsource,htail⟩

def TwoTwoOneZeroTenHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 5≤L ∧
  wordPrefix (columnSum d L) 5=[2,2,1,0,10] ∧ 0<t ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 5=[1,1,0,10,4] ∧
      OneOneZeroTenFourHistory (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      ∃ a D, a<2 ∧ (D=0 ∨ D=10) ∧
        wordPrefix (columnSum e K) 5=[11,9*a,10,9,D] ∧
        OverflowTail [2,1,0,10] (segment (columnSum e K) 1 4) 11 1 1))

theorem actual_two_two_one_zero_ten_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[2,2,1,0,10]) :
    TwoTwoOneZeroTenHistory t L d := by
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv4 : v 4=10 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL6 : 6≤L := by
    by_cases hwide : 6≤L
    · exact hwide
    · have hL5 : L=5 := by omega
      have href := hv.2.2.2.1 0 (by omega)
      rw [hL5] at href
      change v 0=v 4 at href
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
  refine ⟨hd,hL,hp,ht,e,K,he,by omega,hw,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hno := nongrowing_prefix q K 5 [2,2,1,0,10] ha (by omega) ho hip
    have hsource := nongrowing_two_two_one_zero_ten_source _ hno
    have hnext : OneOneZeroTenFourHistory (t-1) K e :=
      actual_one_one_zero_ten_four_history (t-1) K e (by omega) he hsource
    exact Or.inl ⟨ho,hKL,hsource,hnext⟩
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_neg ho] at hw
      exact hw
    obtain ⟨hhead,htail⟩ := (capSixFourteenAccepted% growing_five_frame)
      2 2 1 0 10 (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨a,D,ha2,hD,hs⟩ := growing_two_two_one_zero_ten_source _ htail
    have hsource : wordPrefix q 5=[11,9*a,10,9,D] := by
      change q 0 :: segment q 1 4=[11,9*a,10,9,D]
      rw [hhead,hs]
    exact Or.inr ⟨ho1,hKL,a,D,ha2,hD,hsource,htail⟩

end Actual196TwoTwoOneZeroTenIncomingHistory

#print axioms Actual196TwoTwoOneZeroTenIncomingHistory.actual_one_one_zero_ten_four_history
#print axioms Actual196TwoTwoOneZeroTenIncomingHistory.actual_two_two_one_zero_ten_history
