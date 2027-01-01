import P196.Actual196HighFourthEighteenGenuineEightAncestors

namespace Actual196HighFourthEighteenGenuineZeroThirdBit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196HighFourthEighteenGenuineEightAncestors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_one_four_large_false
    (V X : Nat) (hV : 14≤V) (s : List Nat)
    (h : OverflowTail [4,V,X] s 10 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,_hB,hb,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 1 3 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1
  rw [h0.1] at hy1 he1
  have hbound := growing_output_bounds 3 a V B b ha hb hy1 he1
  omega

private theorem actual_one_four_large_impossible
    (t L V X : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : 14≤V)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,4,V,X]) : False := by
  exact (nineTwelveReturn% actual_one_four_dead)
    4 V X (growing_one_four_large_false V X hV) t L d hL hd hp

private theorem growing_two_nine_eleven_upper_false
    (U : Nat) (hU : 15≤U) (s : List Nat)
    (h : OverflowTail [9,11,U] s 11 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 2 7 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1 tail1
  rw [h0.1] at hy1 he1
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 7 4 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [h1.2] at he2
  rw [h1.1] at hy2 he2
  have hbound := growing_output_bounds 4 b U C c hb hc hy2 he2
  omega

theorem actual_two_nine_eleven_upper_fourth_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L) (hU : 15≤U)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,9,11,U]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 9 11 U d hL hd hp
      (fun q K ha hK hip =>
        short_forward_nongrowing 2 [9,11,U] (by decide) (by decide)
          (growing_two_nine_eleven_upper_false U hU)
          q K ha (by change 4≤K; exact hK) hip)
  subst K
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=1 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 2 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=4 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=15 ∧ c=1 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 11 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  obtain ⟨D,z,s4,hs3,_hD,_hz,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hnil : s4=[] := by cases tail3; rfl
  have hep : wordPrefix (columnSum e L) 4=[1,4,15,D] := by
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1]
  exact actual_one_four_large_impossible (t-1) L 15 D e hL (by decide) he hep

private theorem nongrowing_five_nine_three_bit_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [5,9,3,11+4*b] s 0 0) :
    s=[2,9,11,15+2*b] ∨ s=[2,14,11,5+2*b] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=2 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 5 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  rcases (upperThirdPrior% nongrowing_nine_zero_one) B z hB hz hy1 he1
    with hB9 | hB14
  · rw [hB9.2.2,hB9.2.1] at tail1
    obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=11 ∧ c=1 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 3 C 0 1 c
        (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,w,s4,hs3,hD,hw,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 := nongrowing_inverse_unique (11+4*b) D 1 1 w
      (by omega) (by omega) (by omega) hD (by decide) hw hy3 he3
    have hDval : D=15+2*b := by omega
    have hnil : s4=[] := by cases tail3; rfl
    left
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,hB9.1,h2.1,hDval]
  · rw [hB14.2.2,hB14.2.1] at tail1
    obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=11 ∧ c=0 ∧ SevenColumn.carry C 1=1 := by
      simpa using nongrowing_inverse_unique 3 C 1 1 c
        (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,w,s4,hs3,hD,hw,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 := nongrowing_inverse_unique (11+4*b) D 1 0 w
      (by omega) (by omega) (by omega) hD (by decide) hw hy3 he3
    have hDval : D=5+2*b := by omega
    have hnil : s4=[] := by cases tail3; rfl
    right
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,hB14.1,h2.1,hDval]

private theorem growing_five_nine_three_bit_source
    (b : Nat) (_hb : b<2) (s : List Nat)
    (h : OverflowTail [9,3,11+4*b] s 14 1 1) :
    s=[13,9,1+4*b] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 5 4 1 A a z
    (by decide) (by decide) (by decide) hA ha hz hy0 he0 hy1
  rw [h0.2] at he1 tail1
  rw [h0.1] at hy1 he1
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hports : a=1 ∧ z=0 ∧ B=9 ∧ w=0 ∧ SevenColumn.carry B a=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 hy2 ⊢
    omega
  rw [hports.2.2.2.2] at he2 tail2
  simp only [hports.2.2.1,hports.2.2.2.1] at he2 tail2
  obtain ⟨r,hr,hy3⟩ := tail2.outer_carry
  have hCval : C=1+4*b := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he2 hy3
    omega
  have hA13 : A=13 := by omega
  have hnil : s3=[] := by cases tail2; rfl
  simp only [hs0,hs1,hs2,hnil,hA13,hports.2.2.1,hCval]

theorem actual_five_nine_three_bit_predecessor
    (t L b : Nat) (d : Nat → Nat) (hL : 6≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,9,3,11+4*b]) :
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
      ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
          wordPrefix (columnSum e K) 4=[2,14,11,5+2*b]) ∨
       (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
          wordPrefix (columnSum e K) 4=[14,13,9,1+4*b])) := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 5≤K := by omega
  have hip := (image_four q K L d (by omega) hmap).trans hp
  refine ⟨e,K,he,hK,hw,hmap,?_⟩
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [5,9,3,11+4*b] ha (by omega) ho hip
    rcases nongrowing_five_nine_three_bit_source b hb _ hno with hbad | hgood
    · exact False.elim (actual_two_nine_eleven_upper_fourth_impossible
        (t-1) K (15+2*b) e hK (by omega) he hbad)
    · exact Or.inl ⟨ho,hKL,hgood⟩
  · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,hg] using hw
    obtain ⟨hzero,htail⟩ :=
      growing_four_frame 5 9 3 (11+4*b) (by decide) (by decide)
        q K ha (by omega) hg hip
    change q 0=14 at hzero
    change OverflowTail [9,3,11+4*b] (segment q 1 3) 14 1 1 at htail
    have hseg := growing_five_nine_three_bit_source b hb _ htail
    have hpq : wordPrefix q 4=[14,13,9,1+4*b] := by
      have hs := congrArg (fun xs : List Nat => 14::xs) hseg
      change [14,q 1,q 2,q 3]=[14,13,9,1+4*b] at hs
      rw [prefix_four,hzero]
      exact hs
    exact Or.inr ⟨hg,hKL,hpq⟩

theorem actual_fourteen_eighteen_genuine_zero_third_bit_predecessor
    (t L p r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[14,18,0,18,4+9*p,8+9*r]) :
    8≤t ∧ ∃ (e f q : Nat → Nat) (K v : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f L ∧
      Canonical (orbit 196 (((t-1)-1)-1)) q K ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum f L) L j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f L) L=0 ∧
      K+1=L ∧ nextWidth (columnSum q K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum q K) K j=columnSum f L j) ∧
      DecimalDigits.carry (columnSum q K) K=1 ∧
      wordPrefix (columnSum e L) 6=[7,9,0,9,2+4*p,4+10*p+4*r] ∧
      wordPrefix (columnSum f L) 6=[3,9,10,4,1+2*p,2+5*p+2*r] ∧
      6≤K ∧ v<2 ∧ wordPrefix (columnSum q K) 6=
        [12,6,13,9,10+2*p,1+3*p+2*r+9*v] ∧
      ∃ (w x y : Nat → Nat) (F n : Nat),
        Canonical (orbit 196 ((((t-1)-1)-1)-1)) w K ∧
        Canonical (orbit 196 (((((t-1)-1)-1)-1)-1)) x K ∧
        Canonical (orbit 196 ((((((t-1)-1)-1)-1)-1)-1)) y K ∧
        nextWidth (columnSum w K) K=K ∧
        (∀ j, j<K → nextColumns (columnSum w K) K j=columnSum q K j) ∧
        DecimalDigits.carry (columnSum w K) K=0 ∧
        nextWidth (columnSum x K) K=K ∧
        (∀ j, j<K → nextColumns (columnSum x K) K j=columnSum w K j) ∧
        DecimalDigits.carry (columnSum x K) K=0 ∧
        nextWidth (columnSum y K) K=K ∧
        (∀ j, j<K → nextColumns (columnSum y K) K j=columnSum x K j) ∧
        DecimalDigits.carry (columnSum y K) K=0 ∧
        F≤7 ∧ n<2 ∧ 2*F+n=3*p+2*r+9*v ∧
        wordPrefix (columnSum w K) 6=[6,3,6,9,15+p,F] ∧
        wordPrefix (columnSum x K) 6=[3,1,13,9,7,10*p+F/2] ∧
        wordPrefix (columnSum y K) 6=[1,10,16,9,3,5*p+v] ∧
        ∃ (u z : Nat → Nat) (J a b c : Nat),
          Canonical (orbit 196 (((((((t-1)-1)-1)-1)-1)-1)-1)) u J ∧
          Canonical (orbit 196 ((((((((t-1)-1)-1)-1)-1)-1)-1)-1)) z J ∧
          J+1=K ∧ 6≤J ∧
          nextWidth (columnSum u J) J=K ∧
          (∀ j, j<K → nextColumns (columnSum u J) J j=columnSum y K j) ∧
          DecimalDigits.carry (columnSum u J) J=1 ∧
          nextWidth (columnSum z J) J=J ∧
          (∀ j, j<J → nextColumns (columnSum z J) J j=columnSum u J j) ∧
          DecimalDigits.carry (columnSum z J) J=0 ∧
          a<2 ∧ b<2 ∧ c<2 ∧
          wordPrefix (columnSum u J) 5=[10,18,7+9*a,2+9*b,1+9*c] ∧
          wordPrefix (columnSum z J) 4=[5,9,3+5*a,1+10*(1-a)+4*b] ∧
          (a=0 → ∃ (o : Nat → Nat) (O : Nat),
            Canonical (orbit 196 (((((((((t-1)-1)-1)-1)-1)-1)-1)-1)-1)) o O ∧ 5≤O ∧
            nextWidth (columnSum o O) O=J ∧
            (∀ j, j<J → nextColumns (columnSum o O) O j=columnSum z J j) ∧
            ((DecimalDigits.carry (columnSum o O) O=0 ∧ O=J ∧
                wordPrefix (columnSum o O) 4=[2,14,11,5+2*b]) ∨
             (DecimalDigits.carry (columnSum o O) O=1 ∧ O+1=J ∧
                wordPrefix (columnSum o O) 4=[14,13,9,1+4*b]))) := by
  obtain ⟨ht,e,f,q,K,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
      hep,hfp,hK6,hv,hqp,w,x,y,F,n,hw,hx,hy,hww,hmw,hnw,hwx,hmx,hnx,hwy,hmy,hny,
      hF,hn,hpar,hwp,hxp,hyp,u,z,J,a,b,c,hu,hz,hJK,hJ6,hwu,hmu,hgu,hwz,hmz,hnz,
      ha,hb,hc,hup,hzp⟩ :=
    actual_fourteen_eighteen_genuine_eight_predecessors t L p r d hL hpbit hrbit hd hp
  refine ⟨ht,e,f,q,K,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
      hep,hfp,hK6,hv,hqp,w,x,y,F,n,hw,hx,hy,hww,hmw,hnw,hwx,hmx,hnx,hwy,hmy,hny,
      hF,hn,hpar,hwp,hxp,hyp,u,z,J,a,b,c,hu,hz,hJK,hJ6,hwu,hmu,hgu,hwz,hmz,hnz,
      ha,hb,hc,hup,hzp,?_⟩
  intro ha0
  have hzero : wordPrefix (columnSum z J) 4=[5,9,3,11+4*b] := by
    simpa only [ha0,Nat.mul_zero,Nat.add_zero,Nat.sub_zero,Nat.mul_one,Nat.reduceAdd]
      using hzp
  exact actual_five_nine_three_bit_predecessor
    ((((((((t-1)-1)-1)-1)-1)-1)-1)-1) J b z hJ6 hb hz hzero

end Actual196HighFourthEighteenGenuineZeroThirdBit

#print axioms Actual196HighFourthEighteenGenuineZeroThirdBit.actual_two_nine_eleven_upper_fourth_impossible
#print axioms Actual196HighFourthEighteenGenuineZeroThirdBit.actual_five_nine_three_bit_predecessor
#print axioms Actual196HighFourthEighteenGenuineZeroThirdBit.actual_fourteen_eighteen_genuine_zero_third_bit_predecessor
