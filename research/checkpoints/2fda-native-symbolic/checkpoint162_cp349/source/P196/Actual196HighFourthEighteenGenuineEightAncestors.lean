import P196.Actual196HighFourthEighteenGenuineSixAncestors
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyHighFirstRestriction
import P196.Actual196FiveFamilyFinalFBalances

namespace Actual196HighFourthEighteenGenuineEightAncestors

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196HighFourthEighteenGenuineSixAncestors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_one_ten_sixteen_nine_three_source
    (s : List Nat) (h : OverflowTail [10,16,9,3] s 10 1 1) :
    ∃ a b c, a<2 ∧ b<2 ∧ c<2 ∧
      s=[18,7+9*a,2+9*b,1+9*c] := by
  obtain ⟨A,z,s1,hs0,hA,hz,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,a,s2,hs1,hB,ha,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hlowA : SevenColumn.lowDigit A 1<10 :=
    Nat.mod_lt (A+1) (by decide)
  have hten : SevenColumn.lowDigit 10 z=z := by
    have hbit : z=0 ∨ z=1 := by omega
    rcases hbit with hzero|hone
    · rw [hzero]
      decide
    · rw [hone]
      decide
  have hz1 : z=1 := by
    rw [hten] at he0
    omega
  have hAv : SevenColumn.lowDigit A 1=9 := by
    rw [hten] at he0
    omega
  have hAr : SevenColumn.carry A a=1 := hy1.trans hz1
  obtain ⟨hA18,hlow⟩ :=
    (nineTwelveReturn% low_one_nine_reverse_one) A a hA ha hAr hAv
  rw [hlow] at he1 tail1
  rw [hz1,hA18] at hy1
  rw [hA18] at he1
  obtain ⟨C,b,s3,hs2,hC,hb,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 9 7 1 B a b
    (by decide) (by decide) (by decide) hB ha hb hy1 he1 hy2
  rw [h1.2] at he2 tail2
  rw [h1.1] at hy2 he2
  obtain ⟨D,c,s4,hs3,hD,hc,hy3,he3,tail3⟩ := overflow_uncons tail2
  have h2 := growing_source_balance 7 2 a C b c
    (by decide) (by decide) ha hC hb hc hy2 he2 hy3
  rw [h2.2] at he3 tail3
  rw [h2.1] at hy3 he3
  obtain ⟨r,hr,hy4⟩ := tail3.outer_carry
  have h3 := growing_source_balance 2 1 b D c r
    (by decide) (by decide) hb hD hc hr hy3 he3 hy4
  have hs4 : s4=[] := by cases tail3; rfl
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  simp only [hs0,hs1,hs2,hs3,hs4,hA18,h1.1,h2.1,h3.1]

private theorem nongrowing_ten_eighteen_two_bits_source
    (a b : Nat) (ha : a<2) (hb : b<2)
    (s : List Nat)
    (h : NoOverflow [10,18,7+9*a,2+9*b] s 0 0) :
    s=[5,9,3+5*a,1+10*(1-a)+4*b] := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 := nongrowing_inverse_unique 10 A 0 0 z
    (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  have hz0 : z=0 := by simpa using h0.2.1
  have hA5 : A=5 := by simpa using h0.1
  rw [h0.2.2,hz0] at tail0
  obtain ⟨B,u,s2,hs1,hB,hu,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hB9 : B=9 ∧ u=0 ∧ SevenColumn.carry B 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hB9.2.2,hB9.2.1] at tail1
  obtain ⟨C,v,s3,hs2,hC,hv,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := nongrowing_inverse_unique (7+9*a) C 0 0 v
    (by omega) (by omega) (by omega) hC (by decide) hv hy2 he2
  have hCval : C=3+5*a := by omega
  have hvval : v=1-a := by omega
  rw [h2.2.2,hvval] at tail2
  obtain ⟨D,w,s4,hs3,hD,hw,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 := nongrowing_inverse_unique (2+9*b) D 0 (1-a) w
    (by omega) (by omega) (by omega) hD (by decide) hw hy3 he3
  have hDval : D=1+10*(1-a)+4*b := by omega
  have hs4 : s4=[] := by cases tail3; rfl
  simp only [hs0,hs1,hs2,hs3,hs4,hA5,hB9.1,hCval,hDval]

theorem actual_one_ten_sixteen_nine_three_two_predecessors
    (t L S : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,10,16,9,3,S]) :
    2≤t ∧ ∃ (e f : Nat → Nat) (K a b c : Nat),
      Canonical (orbit 196 (t-1)) e K ∧
      Canonical (orbit 196 ((t-1)-1)) f K ∧
      K+1=L ∧ 6≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      nextWidth (columnSum f K) K=K ∧
      (∀ j, j<K → nextColumns (columnSum f K) K j=columnSum e K j) ∧
      DecimalDigits.carry (columnSum f K) K=0 ∧
      a<2 ∧ b<2 ∧ c<2 ∧
      wordPrefix (columnSum e K) 5=[10,18,7+9*a,2+9*b,1+9*c] ∧
      wordPrefix (columnSum f K) 4=[5,9,3+5*a,1+10*(1-a)+4*b] := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.headD 0) hp
  obtain ⟨e,K,he,hwe,hme,hge⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  have hKL : K+1=L := by simpa [nextWidth,hge] using hwe
  have hK : 5≤K := by omega
  have hep5 := congrArg (List.take 5) hp
  change wordPrefix (columnSum d L) 5=[1,10,16,9,3] at hep5
  have hip := (Actual196FiveFamilyFinalF.image_five
    (columnSum e K) K L d (by omega) hme).trans hep5
  have hae := canonical_admissible _ _ _ he
  obtain ⟨hzero,htail⟩ :=
    Actual196FiveFamilyFinalF.growing_five_frame
      1 10 16 9 3 (columnSum e K) K hae hK hge hip
  change columnSum e K 0=10 at hzero
  change OverflowTail [10,16,9,3] (segment (columnSum e K) 1 4) 10 1 1 at htail
  obtain ⟨a,b,c,ha,hb,hc,hseg⟩ := growing_one_ten_sixteen_nine_three_source _ htail
  have hep := Actual196FiveFamilyFinalF.prefix_five_of_tail
    (columnSum e K) 10 18 (7+9*a) (2+9*b) (1+9*c) hzero hseg
  have hK6 : 6≤K := by
    by_cases hK5 : K=5
    · have hs := hae.2.2.2.1 1 (by omega)
      have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hep
      have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hep
      change columnSum e K 1=18 at h1
      change columnSum e K 3=2+9*b at h3
      have hsym : columnSum e K 1=columnSum e K 3 := by
        simpa only [hK5] using hs
      omega
    · omega
  have he4 := Actual196FiveFamilyFinalF.first_four_of_five
    (columnSum e K) 10 18 (7+9*a) (2+9*b) (1+9*c) hep
  obtain ⟨f,J,hf,hJK,hwf,hmf,hnf,hno⟩ :=
    actual_nongrowing_four_relation (t-1) K 10 18 (7+9*a) (2+9*b)
      e (by omega) he he4
      (Actual196TwoFourteenOuterOneZero.five_family_ten_large_second_nongrowing
        18 (7+9*a) (2+9*b) (by decide))
  subst J
  have hfp := nongrowing_ten_eighteen_two_bits_source a b ha hb _ hno
  have ht1 := actual_width_four_positive (t-1) K e (by omega) he
  exact ⟨by omega,e,f,K,a,b,c,he,hf,hKL,hK6,hwe,hme,hge,hwf,hmf,hnf,
    ha,hb,hc,hep,hfp⟩

theorem actual_fourteen_eighteen_genuine_eight_predecessors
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
          wordPrefix (columnSum z J) 4=[5,9,3+5*a,1+10*(1-a)+4*b] := by
  obtain ⟨ht,e,f,q,K,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
      hep,hfp,hK6,hv,hqp,w,x,y,F,n,hw,hx,hy,hww,hmw,hnw,hwx,hmx,hnx,hwy,hmy,hny,
      hF,hn,hpar,hwp,hxp,hyp⟩ :=
    actual_fourteen_eighteen_genuine_six_predecessors
      t L p r d hL hpbit hrbit hd hp
  obtain ⟨htu,u,z,J,a,b,c,hu,hz,hJK,hJ6,hwu,hmu,hgu,hwz,hmz,hnz,
      ha,hb,hc,hup,hzp⟩ :=
    actual_one_ten_sixteen_nine_three_two_predecessors
      ((((((t-1)-1)-1)-1)-1)-1) K (5*p+v) y hK6 hy hyp
  exact ⟨by omega,e,f,q,K,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
    hep,hfp,hK6,hv,hqp,w,x,y,F,n,hw,hx,hy,hww,hmw,hnw,hwx,hmx,hnx,hwy,hmy,hny,
    hF,hn,hpar,hwp,hxp,hyp,u,z,J,a,b,c,hu,hz,hJK,hJ6,hwu,hmu,hgu,hwz,hmz,hnz,
    ha,hb,hc,hup,hzp⟩

end Actual196HighFourthEighteenGenuineEightAncestors

#print axioms Actual196HighFourthEighteenGenuineEightAncestors.actual_one_ten_sixteen_nine_three_two_predecessors
#print axioms Actual196HighFourthEighteenGenuineEightAncestors.actual_fourteen_eighteen_genuine_eight_predecessors
