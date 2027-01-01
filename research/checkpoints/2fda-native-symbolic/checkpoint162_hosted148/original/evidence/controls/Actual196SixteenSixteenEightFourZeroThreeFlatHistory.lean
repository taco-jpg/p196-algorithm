import Lean
import P196.CapActualFifteenEightFourteenAncestorModes

/-!
The c=0 remaining actual ancestor has three consecutive genuine nongrowing
predecessors. Existing inverse, zero-cell and growing-balance APIs are reused.
All canonical rows, widths, complete maps and strict ages are retained.
This does not exclude the final actual [2,2,1,0,10] ancestor.
-/
namespace Actual196SixteenSixteenEightFourZeroThreeFlatHistory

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

private theorem growing_eight_eight_four_two_zero_false
    (s : List Nat) (h : OverflowTail [8,4,2,0] s 17 1 1) : False := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hseventeen : SevenColumn.lowDigit 17 a=7+a := by
    unfold SevenColumn.lowDigit
    omega
  have hres : 1=SevenColumn.lowDigit A 1+a := by omega
  obtain ⟨hAshape,hAlower⟩ :=
    (capFifteenAncestor% zero_residue_source) A a b hA ha hb hy1 hres
  rw [hAlower] at tail1
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have heB : 0+4=SevenColumn.lowDigit B a+
      SevenColumn.lowDigit (0+9*a) b := by
    have he := he1
    rw [hAlower,hAshape] at he
    simpa only [Nat.zero_add] using he
  have hyB : SevenColumn.carry (0+9*a) b=a := by
    simpa only [hAshape,Nat.zero_add] using hy1
  obtain ⟨hBshape,hBlower⟩ := growing_source_balance 0 4 a B b c
    (by decide) (by decide) ha hB hb hc hyB heB hy2
  have heC : 2=SevenColumn.lowDigit C b+
      SevenColumn.lowDigit (4+9*b) c := by
    have he := he2
    rw [hBlower,hBshape] at he
    exact he
  have hyC : SevenColumn.carry (4+9*b) c=b := by
    simpa only [hBshape] using hy2
  have hbound := growing_output_bounds 4 b 2 C c hb hc hyC heC
  omega

private theorem growing_four_four_two_one_zero_false
    (s : List Nat) (h : OverflowTail [4,2,1,0] s 13 1 1) : False := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hthirteen : SevenColumn.lowDigit 13 a=3+a := by
    unfold SevenColumn.lowDigit
    omega
  have hres : 1=SevenColumn.lowDigit A 1+a := by omega
  obtain ⟨hAshape,hAlower⟩ :=
    (capFifteenAncestor% zero_residue_source) A a b hA ha hb hy1 hres
  rw [hAlower] at tail1
  obtain ⟨C,c,_s3,_hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have heB : 0+2=SevenColumn.lowDigit B a+
      SevenColumn.lowDigit (0+9*a) b := by
    have he := he1
    rw [hAlower,hAshape] at he
    simpa only [Nat.zero_add] using he
  have hyB : SevenColumn.carry (0+9*a) b=a := by
    simpa only [hAshape,Nat.zero_add] using hy1
  obtain ⟨hBshape,hBlower⟩ := growing_source_balance 0 2 a B b c
    (by decide) (by decide) ha hB hb hc hyB heB hy2
  rw [hBlower] at tail2
  obtain ⟨D,d,_s4,_hs3,_hD,hd,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have heC : 1=SevenColumn.lowDigit C b+
      SevenColumn.lowDigit (2+9*b) c := by
    have he := he2
    rw [hBlower,hBshape] at he
    exact he
  have hb1 : b=1 := by
    have hcases : b=0 ∨ b=1 := by omega
    rcases hcases with hzero | hone
    · have he := heC
      simp only [hzero,SevenColumn.lowDigit] at he
      omega
    · exact hone
  have hc0 : c=0 := by
    have he := heC
    simp only [hb1,SevenColumn.lowDigit] at he
    omega
  have hC9 : C=9 := by
    have he := heC
    simp only [hb1,hc0,SevenColumn.lowDigit] at he
    omega
  have hd0 : d=0 := by
    have hy := hy3
    simp only [hC9,hc0,SevenColumn.carry] at hy
    omega
  have hezero : 0=SevenColumn.lowDigit D 1+9 := by
    simpa only [hC9,hb1,hd0,SevenColumn.carry,SevenColumn.lowDigit,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using he3
  omega

private theorem nongrowing_four_four_two_one_zero_source
    (s : List Nat) (h : NoOverflow [4,4,2,1,0] s 0 0) :
    s=[2,2,1,0,10] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=2 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 4 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=2 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 4 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=1 ∧ z2=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 2 C 0 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,_s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=0 ∧ z3=1 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 1 D 0 0 z3
      (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,z4,s5,hs4,_hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hzero := (capFifteenAncestor% zero_output_cell)
    E 0 1 z4 (by decide) hz4 hy4 he4
  have hEvalue : E=10 := by omega
  have hs5 : s5=[] := by cases tail4 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1,hEvalue]

private theorem nongrowing_eight_eight_four_two_zero_source
    (s : List Nat) (h : NoOverflow [8,8,4,2,0] s 0 0) :
    s=[4,4,2,1,0] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=4 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 8 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=4 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 8 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=2 ∧ z2=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 4 C 0 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,_s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=1 ∧ z3=0 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 2 D 0 0 z3
      (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,z4,s5,hs4,_hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hzero := (capFifteenAncestor% zero_output_cell)
    E 0 0 z4 (by decide) hz4 hy4 he4
  have hEvalue : E=0 := by omega
  have hs5 : s5=[] := by cases tail4 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1,hEvalue]

private theorem nongrowing_sixteen_sixteen_eight_four_zero_source
    (s : List Nat) (h : NoOverflow [16,16,8,4,0] s 0 0) :
    s=[8,8,4,2,0] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=8 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 16 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=8 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 16 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=4 ∧ z2=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 8 C 0 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,_s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=2 ∧ z3=0 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 4 D 0 0 z3
      (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,z4,s5,hs4,_hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hzero := (capFifteenAncestor% zero_output_cell)
    E 0 0 z4 (by decide) hz4 hy4 he4
  have hEvalue : E=0 := by omega
  have hs5 : s5=[] := by cases tail4 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1,hEvalue]

def FourFourTwoOneZeroHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 5≤L ∧
  wordPrefix (columnSum d L) 5=[4,4,2,1,0] ∧ 0<t ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 5=[2,2,1,0,10]

theorem actual_four_four_two_one_zero_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,4,2,1,0]) :
    FourFourTwoOneZeroHistory t L d := by
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv4 : v 4=0 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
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
  have ho : DecimalDigits.carry q K=0 := by
    by_cases hz : DecimalDigits.carry q K=0
    · exact hz
    · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have ho1 : DecimalDigits.carry q K=1 := by omega
      obtain ⟨_h0,htail⟩ := (capSixFourteenAccepted% growing_five_frame)
        4 4 2 1 0 (by decide) (by decide) q K ha (by omega) ho1 hip
      exact False.elim (growing_four_four_two_one_zero_false _ htail)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos ho] at hw
    exact hw
  have hno := nongrowing_prefix q K 5 [4,4,2,1,0] ha (by omega) ho hip
  have hsource := nongrowing_four_four_two_one_zero_source _ hno
  exact ⟨hd,hL,hp,ht,e,K,he,by omega,hKL,hw,hcols,ho,hsource⟩

def EightEightFourTwoZeroHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 5≤L ∧
  wordPrefix (columnSum d L) 5=[8,8,4,2,0] ∧ 0<t ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 5=[4,4,2,1,0] ∧
    FourFourTwoOneZeroHistory (t-1) K e

theorem actual_eight_eight_four_two_zero_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[8,8,4,2,0]) :
    EightEightFourTwoZeroHistory t L d := by
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=8 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv4 : v 4=0 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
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
  have ho : DecimalDigits.carry q K=0 := by
    by_cases hz : DecimalDigits.carry q K=0
    · exact hz
    · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have ho1 : DecimalDigits.carry q K=1 := by omega
      obtain ⟨_h0,htail⟩ := (capSixFourteenAccepted% growing_five_frame)
        8 8 4 2 0 (by decide) (by decide) q K ha (by omega) ho1 hip
      exact False.elim (growing_eight_eight_four_two_zero_false _ htail)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos ho] at hw
    exact hw
  have hno := nongrowing_prefix q K 5 [8,8,4,2,0] ha (by omega) ho hip
  have hsource := nongrowing_eight_eight_four_two_zero_source _ hno
  have hnext : FourFourTwoOneZeroHistory (t-1) K e :=
    actual_four_four_two_one_zero_history (t-1) K e (by omega) he hsource
  exact ⟨hd,hL,hp,ht,e,K,he,by omega,hKL,hw,hcols,ho,hsource,hnext⟩

def SixteenSixteenEightFourZeroHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 5≤L ∧
  wordPrefix (columnSum d L) 5=[16,16,8,4,0] ∧ 0<t ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 5=[8,8,4,2,0] ∧
    EightEightFourTwoZeroHistory (t-1) K e

theorem actual_sixteen_sixteen_eight_four_zero_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[16,16,8,4,0]) :
    SixteenSixteenEightFourZeroHistory t L d := by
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
  have hhead : nextColumns q K 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have ho : DecimalDigits.carry q K=0 :=
    forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos ho] at hw
    exact hw
  have hno := nongrowing_prefix q K 5 [16,16,8,4,0] ha (by omega) ho hip
  have hsource := nongrowing_sixteen_sixteen_eight_four_zero_source _ hno
  have hnext : EightEightFourTwoZeroHistory (t-1) K e :=
    actual_eight_eight_four_two_zero_history (t-1) K e (by omega) he hsource
  exact ⟨hd,hL,hp,ht,e,K,he,by omega,hKL,hw,hcols,ho,hsource,hnext⟩

end Actual196SixteenSixteenEightFourZeroThreeFlatHistory

#print axioms Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_four_four_two_one_zero_history
#print axioms Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_eight_eight_four_two_zero_history
#print axioms Actual196SixteenSixteenEightFourZeroThreeFlatHistory.actual_sixteen_sixteen_eight_four_zero_history
