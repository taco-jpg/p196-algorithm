import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness

/-!
Same-ancestor mode correlation for the selected sixteen-fifteen-thirteen row.
Existing uncons, inverse-uniqueness and actual predecessor interfaces are reused.
No inverse computation, trajectory, or later-ancestor exclusion is asserted.
The two values of the fourth-column bit remain as distinct actual histories.
-/
namespace CapActualSixteenFifteenThirteenAncestorModes

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
  (nongrowing_inverse_unique)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem four_three_eighteen_nongrowing_false
    (u : Nat) (s : List Nat)
    (h : NoOverflow [4,3,18,u] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_hf0,hp0,hl0⟩ :=
    nongrowing_inverse_unique 4 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have hz00 : z0=0 := by simpa using hp0
  rw [hl0,hz00] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_hf1,hp1,hl1⟩ :=
    nongrowing_inverse_unique 3 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have hz11 : z1=1 := by simpa using hp1
  rw [hl1,hz11] at tail1
  obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 he2
  omega

private theorem growing_equal_second
    (A a z : Nat) (hA : A=3 ∨ A=7) (ha : a<19) (hz : z<2)
    (he : A=SevenColumn.lowDigit a 1+SevenColumn.lowDigit (A+10) z) :
    a=9 ∧ z=0 := by
  rcases hA with rfl | rfl <;>
    simp only [SevenColumn.lowDigit] at he <;>
    constructor <;> omega

private theorem four_three_eighteen_growing_lower
    (u : Nat) (s : List Nat)
    (h : OverflowTail [3,18,u] s 13 1 1) : 8≤u := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,_hy1,he1,tail1⟩ := overflow_uncons h
  obtain ⟨ha19,hz10⟩ := growing_equal_second 3 a1 z1 (Or.inl rfl) ha1 hz1 he1
  have hl1 : SevenColumn.carry a1 1=1 := by
    simpa only [ha19] using (show SevenColumn.carry 9 1=1 from by decide +kernel)
  rw [hl1,ha19,hz10] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hz20 : z2=0 := by
    simp only [SevenColumn.carry] at hy2
    omega
  rw [hz20] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have ha28 : a2=8 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,hz20,Nat.add_zero] at hy3 he2
    omega
  have hl2 : SevenColumn.carry a2 1=0 := by
    simpa only [ha28] using (show SevenColumn.carry 8 1=0 from by decide +kernel)
  rw [hl2,ha28] at he3
  simp only [SevenColumn.lowDigit,Nat.add_zero] at he3
  omega

private theorem eight_seven_sixteen_growing_upper
    (u : Nat) (s : List Nat)
    (h : OverflowTail [7,16,u] s 17 1 1) :
    ∃ a z, a<19 ∧ z<2 ∧ s=[9,6,a] ∧ u≤16 ∧
      (u=13 → a=7+9*z) := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,_hy1,he1,tail1⟩ := overflow_uncons h
  obtain ⟨ha19,hz10⟩ := growing_equal_second 7 a1 z1 (Or.inr rfl) ha1 hz1 he1
  have hl1 : SevenColumn.carry a1 1=1 := by
    simpa only [ha19] using (show SevenColumn.carry 9 1=1 from by decide +kernel)
  rw [hl1,ha19,hz10] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hz20 : z2=0 := by
    simp only [SevenColumn.carry] at hy2
    omega
  rw [hz20] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,he3,tail3⟩ := overflow_uncons tail2
  have ha26 : a2=6 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,hz20,Nat.add_zero] at hy3 he2
    omega
  have hl2 : SevenColumn.carry a2 1=0 := by
    simpa only [ha26] using (show SevenColumn.carry 6 1=0 from by decide +kernel)
  have hu : u≤16 := by
    rw [hl2,ha26] at he3
    simp only [SevenColumn.lowDigit,Nat.add_zero] at he3
    omega
  cases tail3 with
  | nil hterminal =>
    obtain ⟨z4,hz4,hy4⟩ := hterminal
    have hselected : u=13 → a3=7+9*z3 := by
      intro hu13
      rw [hl2,ha26] at he3
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 he3
      omega
    refine ⟨a3,z3,ha3,hz3,?_,hu,hselected⟩
    rw [hs1,hs2,hs3,ha19,ha26]

private theorem eight_seven_sixteen_nongrowing_source
    (w : Nat) (hw : w<2) (s : List Nat)
    (h : NoOverflow [8,7,16,13+5*w] s 0 0) :
    s=[4,3,18,6+2*w] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hf0,hp0,hl0⟩ :=
    nongrowing_inverse_unique 8 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have h0 : a0=4 := by simpa using hf0
  have hz00 : z0=0 := by simpa using hp0
  rw [hl0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hf1,hp1,hl1⟩ :=
    nongrowing_inverse_unique 7 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have h1 : a1=3 := by simpa using hf1
  have hz11 : z1=1 := by simpa using hp1
  rw [hl1,hz11] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hf2,hp2,hl2⟩ :=
    nongrowing_inverse_unique 16 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have h2 : a2=18 := by simpa using hf2
  have hz20 : z2=0 := by simpa using hp2
  rw [hl2,hz20] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3=6+2*w := by
    have hw01 : w=0 ∨ w=1 := by omega
    rcases hw01 with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,
        Nat.mul_zero,Nat.mul_one,Nat.reduceAdd] at hy3 he3 ⊢ <;> omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

private theorem sixteen_fifteen_thirteen_nongrowing_source
    (w : Nat) (hw : w<2) (s : List Nat)
    (h : NoOverflow [16,15,13,8+9*w] s 0 0) :
    s=[8,7,16,13+5*w] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hf0,hp0,hl0⟩ :=
    nongrowing_inverse_unique 16 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have h0 : a0=8 := by simpa using hf0
  have hz00 : z0=0 := by simpa using hp0
  rw [hl0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hf1,hp1,hl1⟩ :=
    nongrowing_inverse_unique 15 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have h1 : a1=7 := by simpa using hf1
  have hz11 : z1=1 := by simpa using hp1
  rw [hl1,hz11] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hf2,hp2,hl2⟩ :=
    nongrowing_inverse_unique 13 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have h2 : a2=16 := by simpa using hf2
  have hz21 : z2=1 := by simpa using hp2
  rw [hl2,hz21] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hf3,_hp3,_hl3⟩ :=
    nongrowing_inverse_unique (8+9*w) a3 1 1 z3
      (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 he3
  have h3 : a3=13+5*w := by
    have hw01 : w=0 ∨ w=1 := by omega
    rcases hw01 with rfl | rfl <;> simpa using hf3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual_four_three_eighteen_fourth_lower
    (t L u : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,3,18,u]) : 8≤u := by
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
  have hip : wordPrefix (nextColumns q K) 4=[4,3,18,u] :=
    (image_four q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · exact False.elim (four_three_eighteen_nongrowing_false u _
      (nongrowing_prefix q K 4 [4,3,18,u] ha hK ho hip))
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    exact four_three_eighteen_growing_lower u _
      (growing_four_frame 4 3 18 u (by decide) (by decide) q K ha hK ho1 hip).2

theorem actual_eight_seven_sixteen_correlated_predecessor
    (t L w : Nat) (d : Nat → Nat) (hL : 5≤L) (hw : w<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[8,7,16,13+5*w]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      ((w=0 ∧ K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
        ∃ p, p<2 ∧ wordPrefix (columnSum e K) 4=[17,9,6,7+9*p] ∧
          OverflowTail [7,16,13] (segment (columnSum e K) 1 3) 17 1 1) ∨
       (w=1 ∧ K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
        wordPrefix (columnSum e K) 4=[4,3,18,8] ∧
        NoOverflow [8,7,16,18] (wordPrefix (columnSum e K) 4) 0 0)) := by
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
  have hip : wordPrefix (nextColumns q K) 4=[8,7,16,13+5*w] :=
    (image_four q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos ho] at hwidth
      exact hwidth
    have hno := nongrowing_prefix q K 4 [8,7,16,13+5*w] ha hK ho hip
    have hs := eight_seven_sixteen_nongrowing_source w hw _ hno
    have hlow := actual_four_three_eighteen_fourth_lower (t-1) K (6+2*w) e
      (by omega) he hs
    have hw1 : w=1 := by omega
    have hs' : wordPrefix q 4=[4,3,18,8] := by
      simpa only [hw1,Nat.reduceMul,Nat.reduceAdd] using hs
    have hno' : NoOverflow [8,7,16,18] (wordPrefix q 4) 0 0 := by
      simpa only [hw1,Nat.reduceMul,Nat.reduceAdd] using hno
    have hwidth' : nextWidth q K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L
      rw [if_pos ho]
      exact hKL
    exact ⟨e,K,he,hwidth',hcols,Or.inr ⟨hw1,hKL,ho,hs',hno'⟩⟩
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_neg ho] at hwidth
      exact hwidth
    obtain ⟨hzero,htail⟩ := growing_four_frame 8 7 16 (13+5*w)
      (by decide) (by decide) q K ha hK ho1 hip
    obtain ⟨a,p,_ha19,hp2,hs,hupper,hselected⟩ :=
      eight_seven_sixteen_growing_upper (13+5*w) _ htail
    have hw0 : w=0 := by omega
    have hap : a=7+9*p := hselected (by omega)
    have hpq : wordPrefix q 4=[17,9,6,7+9*p] := by
      change q 0::segment q 1 3=[17,9,6,7+9*p]
      rw [hzero,hs,hap]
    have htail' : OverflowTail [7,16,13] (segment q 1 3) 17 1 1 := by
      simpa only [hw0,Nat.mul_zero,Nat.add_zero] using htail
    have hwidth' : nextWidth q K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L
      rw [if_neg ho]
      exact hKL
    exact ⟨e,K,he,hwidth',hcols,Or.inl ⟨hw0,hKL,ho1,p,hp2,hpq,htail'⟩⟩

theorem actual_sixteen_fifteen_thirteen_same_two_modes
    (t L w : Nat) (d : Nat → Nat) (hL : 5≤L) (hw : w<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[16,15,13,8+9*w]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 4=[8,7,16,13+5*w] ∧
      NoOverflow [16,15,13,8+9*w] (wordPrefix (columnSum e K) 4) 0 0 ∧
      ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧
        nextWidth (columnSum f H) H=K ∧
        (∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i) ∧
        ((w=0 ∧ H+1=K ∧ DecimalDigits.carry (columnSum f H) H=1 ∧
          ∃ p, p<2 ∧ wordPrefix (columnSum f H) 4=[17,9,6,7+9*p] ∧
            OverflowTail [7,16,13] (segment (columnSum f H) 1 3) 17 1 1) ∨
         (w=1 ∧ H=K ∧ DecimalDigits.carry (columnSum f H) H=0 ∧
          wordPrefix (columnSum f H) 4=[4,3,18,8] ∧
          NoOverflow [8,7,16,18] (wordPrefix (columnSum f H) 4) 0 0)) := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[16,15,13,8+9*w] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hip
    change nextColumns q K 0=16 at h0
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 16 15 13 (8+9*w) d hL hd hp hmode
  have hs := sixteen_fifteen_thirteen_nongrowing_source w hw _ hno
  obtain ⟨f,H,hf,hwF,hcolsF,hmodes⟩ :=
    actual_eight_seven_sixteen_correlated_predecessor (t-1) K w e
      (by omega) hw he hs
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hs,hno,f,H,hf,hwF,hcolsF,hmodes⟩

end CapActualSixteenFifteenThirteenAncestorModes

#print axioms CapActualSixteenFifteenThirteenAncestorModes.actual_four_three_eighteen_fourth_lower
#print axioms CapActualSixteenFifteenThirteenAncestorModes.actual_eight_seven_sixteen_correlated_predecessor
#print axioms CapActualSixteenFifteenThirteenAncestorModes.actual_sixteen_fifteen_thirteen_same_two_modes
