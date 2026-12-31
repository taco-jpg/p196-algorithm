import Lean
import P196.CapActualSixteenFifteenThirteenAncestorModes

/-!
Two further SAME actual predecessors of the fourth-column eighteen branch.
The terminal reverse witness and both source-nine alternatives are retained
until the exact fourth emission resolves them. Later incoming modes remain open.
Initial growing carry extraction follows the prior mode module and receives
zero additional mathematical credit.
-/
namespace CapActualFourThreeEighteenEightAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
  (nongrowing_inverse_unique)
open CapActualSixteenFifteenThirteenAncestorModes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "capThirteenMode%" n:ident : term => do
  let name := Lean.mkPrivateNameCore
    `P196.CapActualSixteenFifteenThirteenAncestorModes
    (`CapActualSixteenFifteenThirteenAncestorModes ++ n.getId)
  pure (Lean.mkIdent name)

private theorem four_three_eighteen_eight_growing_source
    (s : List Nat) (h : OverflowTail [3,18,8] s 13 1 1) :
    s=[9,8,0] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,_hy1,he1,tail1⟩ := overflow_uncons h
  obtain ⟨ha19,hz10⟩ := (capThirteenMode% growing_equal_second) 3 a1 z1 (Or.inl rfl) ha1 hz1 he1
  have hl1 : SevenColumn.carry a1 1=1 := by
    simpa only [ha19] using (show SevenColumn.carry 9 1=1 from by decide +kernel)
  rw [hl1,ha19,hz10] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hz20 : z2=0 := by
    simp only [SevenColumn.carry] at hy2
    omega
  rw [hz20] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,he3,tail3⟩ := overflow_uncons tail2
  have ha28 : a2=8 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,hz20,Nat.add_zero] at hy3 he2
    omega
  have hl2 : SevenColumn.carry a2 1=0 := by
    simpa only [ha28] using (show SevenColumn.carry 8 1=0 from by decide +kernel)
  rw [hl2,ha28] at he3
  cases tail3 with
  | nil terminal =>
    obtain ⟨z4,hz4,hy4⟩ := terminal
    have ha30 : a3=0 := by
      have h83 : 8+z3<10 := by omega
      have h8 : SevenColumn.lowDigit 8 z3=8+z3 := Nat.mod_eq_of_lt h83
      rw [h8] at he3
      have hz30 : z3=0 := by omega
      have hsum : a3+z4<10 := by
        change (a3+z4)/10=z3 at hy4
        rw [hz30] at hy4
        omega
      have ha310 : a3<10 := by omega
      have hlow : SevenColumn.lowDigit a3 0=a3 := by
        simpa only [SevenColumn.lowDigit,Nat.add_zero] using Nat.mod_eq_of_lt ha310
      rw [hlow] at he3
      omega
    rw [hs1,hs2,hs3,ha19,ha28,ha30]

private theorem thirteen_nine_eight_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [13,9,8,0] s 0 0) :
    s=[6,14,13,9] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hf0,hp0,hl0⟩ :=
    nongrowing_inverse_unique 13 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha06 : a0=6 := by simpa using hf0
  have hz01 : z0=1 := by simpa using hp0
  rw [hl0,hz01] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  by_cases ha19 : a1=9
  · have hz11 : z1=1 := by
      simp only [ha19,SevenColumn.carry] at hy1
      omega
    have hl1 : SevenColumn.carry a1 0=0 := by
      simpa only [ha19] using
        (show SevenColumn.carry 9 0=0 from by decide +kernel)
    rw [hl1,hz11] at tail1
    obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨_hf2,hp2,hl2⟩ :=
      nongrowing_inverse_unique 8 a2 0 1 z2
        (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
    have hz20 : z2=0 := by simpa using hp2
    rw [hl2,hz20] at tail2
    obtain ⟨a3,z3,_s4,_hs3,_ha3,hz3,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3
    omega
  · have hsum : 10≤a1+z1 := by
      simp only [SevenColumn.carry] at hy1
      omega
    have ha110 : 10≤a1 := by omega
    have ha114 : a1=14 := by
      simp only [SevenColumn.lowDigit,Nat.add_zero] at he1
      omega
    have hz11 : z1=1 := by
      simp only [ha114,SevenColumn.lowDigit,Nat.add_zero] at he1
      omega
    have hl1 : SevenColumn.carry a1 0=1 := by
      simpa only [ha114] using
        (show SevenColumn.carry 14 0=1 from by decide +kernel)
    rw [hl1,hz11] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨hf2,hp2,hl2⟩ :=
      nongrowing_inverse_unique 8 a2 1 1 z2
        (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
    have ha213 : a2=13 := by simpa using hf2
    have hz21 : z2=1 := by simpa using hp2
    rw [hl2,hz21] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have ha39 : a3=9 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3
      omega
    cases tail3
    rw [hs0,hs1,hs2,hs3,ha06,ha114,ha213,ha39]

theorem actual_four_three_eighteen_eight_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,3,18,8]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[13,9,8,0] ∧
      OverflowTail [3,18,8] (segment (columnSum e K) 1 3) 13 1 1 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hwidth
  have hmax : L≤K+1 := by
    rw [←hwidth]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip : wordPrefix (nextColumns q K) 4=[4,3,18,8] :=
    (image_four q K L d (by omega) hcols).trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · exact False.elim ((capThirteenMode% four_three_eighteen_nongrowing_false)
      8 _ (nongrowing_prefix q K 4 [4,3,18,8] ha hK hzero hip))
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_neg hzero] at hwidth
      exact hwidth
    obtain ⟨hhead,htail⟩ :=
      growing_four_frame 4 3 18 8 (by decide) (by decide) q K ha hK ho hip
    have hsegment := four_three_eighteen_eight_growing_source _ htail
    have hprefix : wordPrefix q 4=[13,9,8,0] := by
      change q 0::segment q 1 3=[13,9,8,0]
      rw [hhead,hsegment]
    have hK5 : 5≤K := by
      by_cases hw : 5≤K
      · exact hw
      · have hK4 : K=4 := by omega
        have hs := ha.2.2.2.1 0 (by omega)
        have hq3 := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
        change q 3=0 at hq3
        have heq : q 0=q 3 := by
          simpa only [hK4,Nat.sub_zero,Nat.reduceSub] using hs
        omega
    exact ⟨e,K,he,hK5,hKL,hwidth,hcols,ho,hprefix,htail⟩

theorem actual_thirteen_nine_eight_zero_nongrowing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[13,9,8,0]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 4=[6,14,13,9] ∧
      NoOverflow [13,9,8,0] (wordPrefix (columnSum e K) 4) 0 0 := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[13,9,8,0] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have hhead := congrArg (fun xs : List Nat => xs.getD 0 0) hip
    change nextColumns q K 0=13 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 13 9 8 0 d hL hd hp hmode
  have hsource := thirteen_nine_eight_zero_nongrowing_source _ hno
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hsource,hno⟩

theorem actual_four_three_eighteen_eight_same_two_predecessors
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,3,18,8]) :
    ∃ e K f H,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[13,9,8,0] ∧
      OverflowTail [3,18,8] (segment (columnSum e K) 1 3) 13 1 1 ∧
      Canonical (orbit 196 ((t-1)-1)) f H ∧ H=K ∧
      nextWidth (columnSum f H) H=K ∧
      (∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H=0 ∧
      wordPrefix (columnSum f H) 4=[6,14,13,9] ∧
      NoOverflow [13,9,8,0] (wordPrefix (columnSum f H) 4) 0 0 := by
  obtain ⟨e,K,he,hK,hKL,hwE,hcolsE,hoE,hpE,htail⟩ :=
    actual_four_three_eighteen_eight_growing_predecessor t L d hL hd hp
  obtain ⟨f,H,hf,hHK,hwF,hcolsF,hoF,hpF,hno⟩ :=
    actual_thirteen_nine_eight_zero_nongrowing_predecessor (t-1) K e hK he hpE
  exact ⟨e,K,f,H,he,hK,hKL,hwE,hcolsE,hoE,hpE,htail,
    hf,hHK,hwF,hcolsF,hoF,hpF,hno⟩

end CapActualFourThreeEighteenEightAncestry

#print axioms CapActualFourThreeEighteenEightAncestry.actual_four_three_eighteen_eight_growing_predecessor
#print axioms CapActualFourThreeEighteenEightAncestry.actual_thirteen_nine_eight_zero_nongrowing_predecessor
#print axioms CapActualFourThreeEighteenEightAncestry.actual_four_three_eighteen_eight_same_two_predecessors
