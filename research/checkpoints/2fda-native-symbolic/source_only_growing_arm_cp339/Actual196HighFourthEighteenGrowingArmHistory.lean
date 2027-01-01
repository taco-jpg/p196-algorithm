import P196.Actual196FourteenSourceEighteenZeroReturn

/-!
Source-only continuation of CP339's unresolved [14,13,9,1+4*b] arm.
No native invocation or acceptance is claimed. The actual canonical orbit,
widths, complete column maps, and carry modes are preserved.
-/
namespace Actual196HighFourthEighteenGrowingArmHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem one_sixteen_dead
    (U V : Nat) (s : List Nat) (h : OverflowTail [16,U,V] s 10 1 1) : False := by
  obtain ⟨A,z,_tail,_hs,_hA,hz,_hy,heq,_rest⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at heq
  omega

private theorem actual_one_sixteen_dead
    (t L U V : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,16,U,V]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0=1 at hhead
  obtain ⟨e,K,he,hw,hm,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change DecimalDigits.carry q K=1 at ho
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  have hip := (image_four q K L d (by omega) hm).trans hp
  have hz := short_forward_nongrowing 1 [16,U,V] (by decide) (by decide)
    (one_sixteen_dead U V) q K ha (by change 4≤K; omega) hip
  omega

private theorem three_thirteen_dead
    (U V : Nat) (s : List Nat) (h : OverflowTail [13,U,V] s 12 1 1) : False := by
  obtain ⟨A,z,_tail,_hs,_hA,hz,_hy,heq,_rest⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at heq
  omega

private theorem actual_three_thirteen_dead
    (t L U V : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,13,U,V]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hm,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 3 13 U V d hL hd hp
      (fun q K ha hK hip =>
        short_forward_nongrowing 3 [13,U,V] (by decide) (by decide)
          (three_thirteen_dead U V) q K ha (by change 4≤K; exact hK) hip)
  subst K
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=1 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=16 ∧ z=1 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 13 B 0 1 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  obtain ⟨C,_c,s3,hs2,_hC,_hc,_hy2,_he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨D,_w,s4,hs3,_hD,_hw,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hnil : s4=[] := by cases tail3; rfl
  have hep : wordPrefix (columnSum e L) 4=[1,16,C,D] := by
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1]
  exact actual_one_sixteen_dead (t-1) L C D e hL he hep

private theorem mode_fourteen
    (U V W : Nat) (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (_hK : 4≤K) (hp : wordPrefix (nextColumns q K) 4=[14,U,V,W]) :
    DecimalDigits.carry q K=0 := by
  by_cases ho : DecimalDigits.carry q K=0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    change nextColumns q K 0=14 at h0
    have hemit := folded_emission_overflow q K 0 ha.1 hg
    have hout : nextColumns q K 0=1+SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,hg,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    simp only [SevenColumn.lowDigit] at hout
    omega

private theorem nongrowing_fourteen_thirteen_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [14,13,9,1+4*b] s 0 0) :
    s=[7,6,9,10+2*b] ∨ s=[7,6,14,10+2*b] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=7 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 14 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=6 ∧ z=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 13 B 0 0 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : (C=9 ∧ c=1 ∧ SevenColumn.carry C 0=0) ∨
      (C=14 ∧ c=1 ∧ SevenColumn.carry C 0=1) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rcases h2 with h9 | h14
  · rw [h9.2.2,h9.2.1] at tail2
    obtain ⟨D,w,s4,hs3,hD,hw,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 := nongrowing_inverse_unique (1+4*b) D 0 1 w
      (by omega) (by omega) (by omega) hD (by decide) hw hy3 he3
    have hDval : D=10+2*b := by omega
    have hnil : s4=[] := by cases tail3; rfl
    left
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h9.1,hDval]
  · rw [h14.2.2,h14.2.1] at tail2
    obtain ⟨D,w,s4,hs3,hD,hw,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 := nongrowing_inverse_unique (1+4*b) D 1 1 w
      (by omega) (by omega) (by omega) hD (by decide) hw hy3 he3
    have hDval : D=10+2*b := by omega
    have hnil : s4=[] := by cases tail3; rfl
    right
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h14.1,hDval]

private theorem actual_seven_six_growing
    (t L U V : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,6,U,V]) :
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      columnSum e K 0=16 ∧
      OverflowTail [6,U,V] (segment (columnSum e K) 1 3) 16 1 1 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hm⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 5≤K := by omega
  have hip := (image_four q K L d (by omega) hm).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hno := nongrowing_prefix q K 4 [7,6,U,V] ha (by omega) ho hip
    obtain ⟨A,a,s1,hs0,hA,ha0,hy0,he0,tail0⟩ := nongrowing_uncons hno
    have h0 : A=3 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 7 A 0 0 a
        (by decide) (by decide) (by decide) hA (by decide) ha0 hy0 he0
    rw [h0.2.2,h0.2.1] at tail0
    obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have h1 : B=13 ∧ z=0 ∧ SevenColumn.carry B 0=1 := by
      simpa using nongrowing_inverse_unique 6 B 0 1 z
        (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
    obtain ⟨C,_c,s3,hs2,_hC,_hc,_hy2,_he2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨D,_w,s4,hs3,_hD,_hw,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
    have hnil : s4=[] := by cases tail3; rfl
    have hep : wordPrefix q 4=[3,13,C,D] := by
      rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1]
    exact False.elim (actual_three_thirteen_dead (t-1) K C D e hK he hep)
  · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,hg] using hw
    obtain ⟨hzero,htail⟩ := growing_four_frame 7 6 U V (by decide) (by decide)
      q K ha (by omega) hg hip
    change q 0=16 at hzero
    change OverflowTail [6,U,V] (segment q 1 3) 16 1 1 at htail
    exact ⟨e,K,he,hK,hKL,hw,hm,hg,hzero,htail⟩

private theorem growing_seven_six_nine_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : OverflowTail [6,9,10+2*b] s 16 1 1) :
    s=[9,9,2*b] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  have h0 : A=9 ∧ a=0 ∧ SevenColumn.carry A 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [h0.2.2,h0.2.1,h0.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h1 : B=9 ∧ z=0 ∧ SevenColumn.carry B 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [h1.2.2,h1.2.1,h1.1] at tail1
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r,hr,hy3⟩ := tail2.outer_carry
  have h2 : C=2*b := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 hy3
    omega
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,h0.1,h1.1,h2]

private theorem growing_seven_six_fourteen_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : OverflowTail [6,14,10+2*b] s 16 1 1) :
    s=[9,4,6+2*b] ∨ s=[9,4,15+2*b] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  have h0 : A=9 ∧ a=0 ∧ SevenColumn.carry A 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [h0.2.2,h0.2.1,h0.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 : B=4 ∧ z=0 ∧ SevenColumn.carry B 1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 hy2 ⊢
    omega
  obtain ⟨r,hr,hy3⟩ := tail2.outer_carry
  have h2 : C=6+2*b ∨ C=15+2*b := by
    rw [h1.2.2,h1.1] at he2
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he2 hy3
    omega
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,h0.1,h1.1]
  rcases h2 with h2 | h2
  · exact Or.inl (by rw [h2])
  · exact Or.inr (by rw [h2])

/-- The growing branch of the preceding 5,9,3 family has an actual
nongrowing/growing two-step history, with all original maps retained. -/
theorem actual_fourteen_thirteen_nine_bit_history
    (t L b : Nat) (d : Nat → Nat) (hL0 : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[14,13,9,1+4*b]) :
    ∃ (e f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum f K) K j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f K) K=1 ∧
      ((wordPrefix (columnSum e L) 4=[7,6,9,10+2*b] ∧
        wordPrefix (columnSum f K) 4=[16,9,9,2*b]) ∨
       (wordPrefix (columnSum e L) 4=[7,6,14,10+2*b] ∧
        (wordPrefix (columnSum f K) 4=[16,9,4,6+2*b] ∨
         wordPrefix (columnSum f K) 4=[16,9,4,15+2*b]))) := by
  have hL : 6≤L := by
    by_contra hn
    have ha := canonical_admissible _ _ _ hd
    have hi : L-1-1=3 := by omega
    have hs := ha.2.2.2.1 1 (by omega)
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
    change columnSum d L 1=13 at h1
    change columnSum d L 3=1+4*b at h3
    rw [hi,h1,h3] at hs
    omega
  obtain ⟨e,J,he,hJL,hw,hm,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 14 13 9 (1+4*b) d (by omega) hd hp
      (mode_fourteen 13 9 (1+4*b))
  subst J
  rcases nongrowing_fourteen_thirteen_source b hb _ hno with he9 | he14
  · obtain ⟨f,K,hf,hK,hKL,hfw,hfm,hfo,hzero,htail⟩ :=
      actual_seven_six_growing (t-1) L 9 (10+2*b) e hL he he9
    have hs := growing_seven_six_nine_source b hb _ htail
    have hfp : wordPrefix (columnSum f K) 4=[16,9,9,2*b] := by
      have hh := congrArg (fun xs : List Nat => 16::xs) hs
      change [16,columnSum f K 1,columnSum f K 2,columnSum f K 3]=[16,9,9,2*b] at hh
      rw [prefix_four,hzero]
      exact hh
    exact ⟨e,f,K,he,hf,hK,hKL,hw,hm,ho,hfw,hfm,hfo,Or.inl ⟨he9,hfp⟩⟩
  · obtain ⟨f,K,hf,hK,hKL,hfw,hfm,hfo,hzero,htail⟩ :=
      actual_seven_six_growing (t-1) L 14 (10+2*b) e hL he he14
    have hs := growing_seven_six_fourteen_source b hb _ htail
    have hfp : wordPrefix (columnSum f K) 4=[16,9,4,6+2*b] ∨
        wordPrefix (columnSum f K) 4=[16,9,4,15+2*b] := by
      rcases hs with hlow | hhigh
      · left
        have hh := congrArg (fun xs : List Nat => 16::xs) hlow
        change [16,columnSum f K 1,columnSum f K 2,columnSum f K 3]=[16,9,4,6+2*b] at hh
        rw [prefix_four,hzero]
        exact hh
      · right
        have hh := congrArg (fun xs : List Nat => 16::xs) hhigh
        change [16,columnSum f K 1,columnSum f K 2,columnSum f K 3]=[16,9,4,15+2*b] at hh
        rw [prefix_four,hzero]
        exact hh
    exact ⟨e,f,K,he,hf,hK,hKL,hw,hm,ho,hfw,hfm,hfo,Or.inr ⟨he14,hfp⟩⟩

end Actual196HighFourthEighteenGrowingArmHistory
