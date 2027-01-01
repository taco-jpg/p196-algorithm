import P196.Actual196TwelveTwelveUpperFifthThirdOneAncestry

namespace Actual196FourteenThirteenNineGrowingEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196ThreeLargeSecondObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem fourteen_thirteen_nine_nongrowing_source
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
  rcases (upperThirdPrior% nongrowing_nine_zero_one) C c hC hc hy2 he2
    with hC9 | hC14
  · rw [hC9.2.2,hC9.2.1] at tail2
    obtain ⟨D,w,s4,hs3,hD,hw,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 := nongrowing_inverse_unique (1+4*b) D 0 1 w
      (by omega) (by omega) (by omega) hD (by decide) hw hy3 he3
    have hDval : D=10+2*b := by omega
    have hnil : s4=[] := by cases tail3; rfl
    left
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,hC9.1,hDval]
  · rw [hC14.2.2,hC14.2.1] at tail2
    obtain ⟨D,w,s4,hs3,hD,hw,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 := nongrowing_inverse_unique (1+4*b) D 1 1 w
      (by omega) (by omega) (by omega) hD (by decide) hw hy3 he3
    have hDval : D=10+2*b := by omega
    have hnil : s4=[] := by cases tail3; rfl
    right
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,hC14.1,hDval]

private theorem seven_six_nongrowing_prefix
    (C D : Nat) (s : List Nat) (h : NoOverflow [7,6,C,D] s 0 0) :
    s.take 2=[3,13] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=3 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 7 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,_s2,hs1,hB,hz,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  have h1 : B=13 ∧ z=0 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 6 B 0 1 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  rw [hs0,hs1,h0.1,h1.1]
  rfl

private theorem actual_seven_six_growing_predecessor
    (t L C D : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,6,C,D]) :
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e K) K=1 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hmap).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [7,6,C,D] ha hK ho hip
    have htwo := seven_six_nongrowing_prefix C D _ hno
    rw [prefix_four] at htwo
    change [q 0,q 1]=[3,13] at htwo
    have hbad : wordPrefix q 2=[3,13] := by
      simpa only [prefix_two] using htwo
    exact False.elim (actual_three_large_second_impossible
      (t-1) K 13 e (by omega) (by decide) he hbad)
  · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,hg] using hw
    exact ⟨e,K,he,hKL,hw,hmap,hg⟩

private theorem six_after_sixteen_forces_nine
    (A a z : Nat) (hA : A<19) (ha : a<2) (_hz : z<2)
    (he : 6=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 16 a)
    (hy : SevenColumn.carry A z=a) :
    A=9 ∧ a=0 ∧ z=0 := by
  have ha01 : a=0 ∨ a=1 := by omega
  rcases ha01 with rfl | rfl
  · have he' : 6=(A+1)%10+6 := by
      simpa only [SevenColumn.lowDigit] using he
    have hA9 : A=9 := by omega
    have hz0 : z=0 := by
      rw [hA9] at hy
      simp only [SevenColumn.carry] at hy
      omega
    exact ⟨hA9,rfl,hz0⟩
  · have he' : 6=(A+1)%10+7 := by
      simpa only [SevenColumn.lowDigit] using he
    omega

private theorem growing_seven_six_nine_source
    (b : Nat) (_hb : b<2) (s : List Nat)
    (h : OverflowTail [6,9,10+2*b] s 16 1 1) :
    s=[9,9,2*b] ∧
      ∃ n, n<2 ∧ SevenColumn.carry (2*b) n=0 := by
  obtain ⟨A,a,s1,hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨hA9,_ha0,hz0⟩ :=
    six_after_sixteen_forces_nine A a z hA ha hz he0 hy1
  have heB : 9=SevenColumn.lowDigit B 1+9 := by
    simpa only [hA9,hz0,SevenColumn.carry,SevenColumn.lowDigit] using he1
  have hB9 : B=9 := by
    simp only [SevenColumn.lowDigit] at heB
    omega
  obtain ⟨C,c,s3,hs2,_hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hc0 : c=0 := by
    rw [hB9,hz0] at hy2
    simp only [SevenColumn.carry] at hy2
    omega
  obtain ⟨n,hn,hy3⟩ := tail2.outer_carry
  have hnil : s3=[] := by cases tail2; rfl
  have heC : 10+2*b=SevenColumn.lowDigit C 1+9 := by
    simpa only [hA9,hB9,hc0,SevenColumn.carry,SevenColumn.lowDigit] using he2
  have hCn : C+n<10 := by
    rw [hc0] at hy3
    simp only [SevenColumn.carry] at hy3
    omega
  have hClt : C+1<10 := by
    by_cases hC9 : C=9
    · rw [hC9] at heC
      simp only [SevenColumn.lowDigit] at heC
      omega
    · omega
  have hlow : SevenColumn.lowDigit C 1=C+1 := Nat.mod_eq_of_lt hClt
  rw [hlow] at heC
  have hCval : C=2*b := by omega
  refine ⟨?_,n,hn,?_⟩
  · rw [hs0,hs1,hs2,hnil,hA9,hB9,hCval]
  · simpa only [hCval,hc0] using hy3

private theorem growing_seven_six_fourteen_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : OverflowTail [6,14,10+2*b] s 16 1 1) :
    ∃ c n, c<2 ∧ n<2 ∧ s=[9,4,6+2*b+9*c] ∧
      SevenColumn.carry (6+2*b+9*c) n=c := by
  obtain ⟨A,a,s1,hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨hA9,_ha0,hz0⟩ :=
    six_after_sixteen_forces_nine A a z hA ha hz he0 hy1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have heB : 14=SevenColumn.lowDigit B 1+9 := by
    simpa only [hA9,hz0,SevenColumn.carry,SevenColumn.lowDigit] using he1
  have hBsmall : B+c<10 := by
    rw [hz0] at hy2
    simp only [SevenColumn.carry] at hy2
    omega
  have hB4 : B=4 := by
    simp only [SevenColumn.lowDigit] at heB
    omega
  obtain ⟨n,hn,hy3⟩ := tail2.outer_carry
  have hnil : s3=[] := by cases tail2; rfl
  have heC0 : 10+2*b=SevenColumn.lowDigit C 0+SevenColumn.lowDigit 4 c := by
    simpa only [hA9,hB4,SevenColumn.carry] using he2
  have hsmall : 4+c<10 := by omega
  have hlow : SevenColumn.lowDigit 4 c=4+c := Nat.mod_eq_of_lt hsmall
  have heC : 10+2*b=SevenColumn.lowDigit C 0+(4+c) := by
    simpa only [hlow] using heC0
  have hCval : C=6+2*b+9*c := by
    have hc01 : c=0 ∨ c=1 := by omega
    rcases hc01 with hc0 | hc1
    · have hsmall : C<10 := by
        rw [hc0] at hy3
        simp only [SevenColumn.carry] at hy3
        omega
      have hlow : SevenColumn.lowDigit C 0=C := by
        simpa only [SevenColumn.lowDigit,Nat.add_zero] using Nat.mod_eq_of_lt hsmall
      rw [hlow,hc0] at heC
      omega
    · have hlarge : 10≤C := by
        by_cases hsmall : C<10
        · have hlow : SevenColumn.lowDigit C 0=C := by
            simpa only [SevenColumn.lowDigit,Nat.add_zero] using Nat.mod_eq_of_lt hsmall
          rw [hlow,hc1] at heC
          rw [hc1] at hy3
          simp only [SevenColumn.carry] at hy3
          omega
        · omega
      have hmod : C%10=C-10 := by omega
      have he' : 10+2*b=(C-10)+(4+c) := by
        simpa only [SevenColumn.lowDigit,Nat.add_zero,hmod] using heC
      omega
  refine ⟨c,n,hc,hn,?_,?_⟩
  · rw [hs0,hs1,hs2,hnil,hA9,hB4,hCval]
  · simpa only [hCval] using hy3

private theorem unequal_fourth_width_seven
    (q : Nat → Nat) (K A B C D : Nat)
    (ha : Admissible K q) (hK : 4≤K)
    (hp : wordPrefix q 4=[A,B,C,D])
    (hAD : A≠D) (hBD : B≠D) (hCD : C≠D) : 7≤K := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0=A at h0
  change q 1=B at h1
  change q 2=C at h2
  change q 3=D at h3
  by_cases hwide : 7≤K
  · exact hwide
  · exfalso
    have hcases : K=4 ∨ K=5 ∨ K=6 := by omega
    rcases hcases with hfour | hfive | hsix
    · have hsym := ha.2.2.2.1 0 (by omega)
      have he : q 0=q 3 := by simpa only [hfour] using hsym
      exact hAD (h0.symm.trans (he.trans h3))
    · have hsym := ha.2.2.2.1 1 (by omega)
      have he : q 1=q 3 := by simpa only [hfive] using hsym
      exact hBD (h1.symm.trans (he.trans h3))
    · have hsym := ha.2.2.2.1 2 (by omega)
      have he : q 2=q 3 := by simpa only [hsix] using hsym
      exact hCD (h2.symm.trans (he.trans h3))

def FourteenThirteenNineGrowingEarlierHistory
    (t L b : Nat) (d : Nat → Nat) : Prop :=
  2≤t ∧ 8≤L ∧ ∃ (e f : Nat → Nat) (K M C : Nat),
    Canonical (orbit 196 (t-1)) e K ∧
    Canonical (orbit 196 ((t-1)-1)) f M ∧
    K=L ∧ M+1=K ∧ 7≤M ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    nextWidth (columnSum f M) M=K ∧
    (∀ j, j<K → nextColumns (columnSum f M) M j=columnSum e K j) ∧
    DecimalDigits.carry (columnSum f M) M=1 ∧
    wordPrefix (columnSum e K) 4=[7,6,C,10+2*b] ∧
    NoOverflow [14,13,9,1+4*b] (wordPrefix (columnSum e K) 4) 0 0 ∧
    OverflowTail [6,C,10+2*b] (segment (columnSum f M) 1 3) 16 1 1 ∧
    ((C=9 ∧ wordPrefix (columnSum f M) 4=[16,9,9,2*b] ∧
        ∃ n, n<2 ∧ SevenColumn.carry (2*b) n=0) ∨
     (C=14 ∧ ∃ c n, c<2 ∧ n<2 ∧
        wordPrefix (columnSum f M) 4=[16,9,4,6+2*b+9*c] ∧
        SevenColumn.carry (6+2*b+9*c) n=c))

theorem actual_fourteen_thirteen_nine_growing_earlier
    (t L b : Nat) (d : Nat → Nat) (hL : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[14,13,9,1+4*b]) :
    FourteenThirteenNineGrowingEarlierHistory t L b d := by
  obtain ⟨e,K,he,hKL,hwe,hme,hne,hno⟩ :=
    actual_nongrowing_four_relation t L 14 13 9 (1+4*b) d hL hd hp
      (by
        intro q W ha _hW hip
        have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
        change nextColumns q W 0=14 at hhead
        exact forward_head_gt_ten_nongrowing q W ha (by omega))
  obtain ⟨C,hC,hpe⟩ :
      ∃ C, (C=9 ∨ C=14) ∧
        wordPrefix (columnSum e K) 4=[7,6,C,10+2*b] := by
    rcases fourteen_thirteen_nine_nongrowing_source b hb _ hno with h9 | h14
    · exact ⟨9,Or.inl rfl,h9⟩
    · exact ⟨14,Or.inr rfl,h14⟩
  obtain ⟨f,M,hf,hMK,hwf,hmf,hgf⟩ :=
    actual_seven_six_growing_predecessor
      (t-1) K C (10+2*b) e (by omega) he hpe
  let q := columnSum f M
  have ha : Admissible M q := canonical_admissible _ _ _ hf
  have hM4 : 4≤M := by omega
  have hip := (image_four q M K e (by omega) hmf).trans hpe
  obtain ⟨hq0,htail⟩ :=
    growing_four_frame 7 6 C (10+2*b) (by decide) (by decide)
      q M ha hM4 hgf hip
  change q 0=16 at hq0
  change OverflowTail [6,C,10+2*b] (segment q 1 3) 16 1 1 at htail
  have hcases :
      (C=9 ∧ wordPrefix q 4=[16,9,9,2*b] ∧
        ∃ n, n<2 ∧ SevenColumn.carry (2*b) n=0) ∨
      (C=14 ∧ ∃ c n, c<2 ∧ n<2 ∧
        wordPrefix q 4=[16,9,4,6+2*b+9*c] ∧
        SevenColumn.carry (6+2*b+9*c) n=c) := by
    rcases hC with hC9 | hC14
    · have ht9 := htail
      rw [hC9] at ht9
      obtain ⟨hseg,n,hn,hend⟩ := growing_seven_six_nine_source b hb _ ht9
      have hpq : wordPrefix q 4=[16,9,9,2*b] := by
        have hs := congrArg (fun xs : List Nat => 16::xs) hseg
        change [16,q 1,q 2,q 3]=[16,9,9,2*b] at hs
        rw [prefix_four,hq0]
        exact hs
      exact Or.inl ⟨hC9,hpq,n,hn,hend⟩
    · have ht14 := htail
      rw [hC14] at ht14
      obtain ⟨c,n,hc,hn,hseg,hend⟩ := growing_seven_six_fourteen_source b hb _ ht14
      have hpq : wordPrefix q 4=[16,9,4,6+2*b+9*c] := by
        have hs := congrArg (fun xs : List Nat => 16::xs) hseg
        change [16,q 1,q 2,q 3]=[16,9,4,6+2*b+9*c] at hs
        rw [prefix_four,hq0]
        exact hs
      exact Or.inr ⟨hC14,c,n,hc,hn,hpq,hend⟩
  have hM7 : 7≤M := by
    rcases hcases with ⟨_hC9,hpq,_hend⟩ | ⟨_hC14,c,_n,hc,_hn,hpq,_hend⟩
    · exact unequal_fourth_width_seven q M 16 9 9 (2*b)
        ha hM4 hpq (by omega) (by omega) (by omega)
    · exact unequal_fourth_width_seven q M 16 9 4 (6+2*b+9*c)
        ha hM4 hpq (by omega) (by omega) (by omega)
  have htime := actual_width_four_positive (t-1) K e (by omega) he
  refine ⟨by omega,by omega,e,f,K,M,C,he,hf,hKL,hMK,hM7,
    hwe,hme,hne,hwf,hmf,hgf,hpe,hno,htail,hcases⟩

end Actual196FourteenThirteenNineGrowingEarlier

#print axioms Actual196FourteenThirteenNineGrowingEarlier.actual_fourteen_thirteen_nine_growing_earlier
