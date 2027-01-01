import P196.Actual196HighFourthEighteenGenuineZeroThirdBit

namespace Actual196HighFourthEighteenGenuineConstantArm

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196HighFourthEighteenGenuineZeroThirdBit

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_one_six_eighteen_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [6,18,U] s 10 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,_hB,hb,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 1 5 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1
  rw [h0.1] at hy1 he1
  have hbound := growing_output_bounds 5 a 18 B b ha hb hy1 he1
  omega

private theorem actual_one_six_eighteen_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,6,18,U]) : False := by
  exact (nineTwelveReturn% actual_one_four_dead)
    6 18 U (growing_one_six_eighteen_false U) t L d hL hd hp

private theorem growing_two_large_second_false
    (B C D : Nat) (hB : 12≤B) (s : List Nat)
    (h : OverflowTail [B,C,D] s 11 1 1) : False := by
  obtain ⟨A,a,_s1,_hs0,_hA,ha,_hy0,he0,_tail0⟩ := overflow_uncons h
  have hlow : SevenColumn.lowDigit A 1<10 :=
    Nat.mod_lt (A+1) (by decide)
  have hprev : SevenColumn.lowDigit 11 a=1+a := by
    have hbit : a=0 ∨ a=1 := by omega
    rcases hbit with hzero|hone
    · rw [hzero]
      decide
    · rw [hone]
      decide
  rw [hprev] at he0
  omega

private theorem actual_two_thirteen_sixteen_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,13,16,U]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 13 16 U d hL hd hp
      (fun q K ha hK hip =>
        short_forward_nongrowing 2 [13,16,U] (by decide) (by decide)
          (growing_two_large_second_false 13 16 U (by decide))
          q K ha (by change 4≤K; exact hK) hip)
  subst K
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=1 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 2 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=6 ∧ b=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 13 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=18 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 16 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  obtain ⟨D,z,s4,hs3,_hD,_hz,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hnil : s4=[] := by cases tail3; rfl
  have hep : wordPrefix (columnSum e L) 4=[1,6,18,D] := by
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1]
  exact actual_one_six_eighteen_impossible (t-1) L D e hL he hep

private theorem growing_five_seven_fourteen_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [7,14,U] s 14 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,_hB,hb,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 5 2 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1
  rw [h0.1] at hy1 he1
  have hbound := growing_output_bounds 2 a 14 B b ha hb hy1 he1
  omega

theorem actual_five_seven_fourteen_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,7,14,U]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 5 7 14 U d hL hd hp
      (fun q K ha hK hip =>
        short_forward_nongrowing 5 [7,14,U] (by decide) (by decide)
          (growing_five_seven_fourteen_false U)
          q K ha (by change 4≤K; exact hK) hip)
  subst K
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=2 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 5 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=13 ∧ b=1 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 7 B 0 1 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=16 ∧ c=1 ∧ SevenColumn.carry C 1=1 := by
    simpa using nongrowing_inverse_unique 14 C 1 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  obtain ⟨D,z,s4,hs3,_hD,_hz,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hnil : s4=[] := by cases tail3; rfl
  have hep : wordPrefix (columnSum e L) 4=[2,13,16,D] := by
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1]
  exact actual_two_thirteen_sixteen_impossible (t-1) L D e hL he hep

private theorem nongrowing_ten_fifteen_nine_bit_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [10,15,9,2+b] s 0 0) :
    s=[5,7,9,11] ∨ s=[5,7,14,10+b] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=5 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 10 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=7 ∧ z=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 15 B 0 0 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  rcases (upperThirdPrior% nongrowing_nine_zero_one) C c hC hc hy2 he2
    with hC9 | hC14
  · rw [hC9.2.2,hC9.2.1] at tail2
    obtain ⟨D,w,s4,hs3,hD,hw,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 := nongrowing_inverse_unique (2+b) D 0 1 w
      (by omega) (by omega) (by omega) hD (by decide) hw hy3 he3
    have hDval : D=11 := by omega
    have hnil : s4=[] := by cases tail3; rfl
    left
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,hC9.1,hDval]
  · rw [hC14.2.2,hC14.2.1] at tail2
    obtain ⟨D,w,s4,hs3,hD,hw,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 := nongrowing_inverse_unique (2+b) D 1 1 w
      (by omega) (by omega) (by omega) hD (by decide) hw hy3 he3
    have hDval : D=10+b := by omega
    have hnil : s4=[] := by cases tail3; rfl
    right
    rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,hC14.1,hDval]

private theorem actual_ten_fifteen_nine_bit_constant_predecessor
    (t L b : Nat) (d : Nat → Nat) (hL : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,15,9,2+b]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      wordPrefix (columnSum e L) 4=[5,7,9,11] := by
  obtain ⟨e,K,he,hKL,hw,hmap,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 10 15 9 (2+b) d hL hd hp
      (Actual196TwoFourteenOuterOneZero.five_family_ten_large_second_nongrowing
        15 9 (2+b) (by decide))
  subst K
  rcases nongrowing_ten_fifteen_nine_bit_source b hb _ hno with hgood|hbad
  · exact ⟨e,he,hw,hmap,ho,hgood⟩
  · exact False.elim
      (actual_five_seven_fourteen_impossible (t-1) L (10+b) e hL he hbad)

private theorem nongrowing_two_fourteen_eleven_bit_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [2,14,11,5+2*b] s 0 0) :
    s=[1,7,5,12+b] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 2 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=7 ∧ z=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 14 B 0 0 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=5 ∧ c=1 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 11 C 0 0 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,w,s4,hs3,hD,hw,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 := nongrowing_inverse_unique (5+2*b) D 0 1 w
    (by omega) (by omega) (by omega) hD (by decide) hw hy3 he3
  have hDval : D=12+b := by omega
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,hDval]

private theorem growing_one_seven_five_bit_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : OverflowTail [7,5,12+b] s 10 1 1) :
    s=[15,9,2+b] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 1 6 1 A a z
    (by decide) (by decide) (by decide) hA ha hz hy0 he0 hy1
  rw [h0.2] at he1 tail1
  rw [h0.1] at hy1 he1
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hports : a=1 ∧ z=0 ∧ B=9 ∧ w=0 ∧ SevenColumn.carry B a=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 hy2 ⊢
    omega
  rw [hports.2.2.2.2,hports.2.2.1,hports.2.2.2.1] at he2 tail2
  obtain ⟨r,hr,hy3⟩ := tail2.outer_carry
  have hCval : C=2+b := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he2 hy3
    omega
  have hA15 : A=15 := by omega
  have hnil : s3=[] := by cases tail2; rfl
  simp only [hs0,hs1,hs2,hnil,hA15,hports.2.2.1,hCval]

theorem actual_two_fourteen_eleven_bit_three_predecessors
    (t L b : Nat) (d : Nat → Nat) (hL : 6≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,14,11,5+2*b]) :
    3≤t ∧ ∃ (e f q : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f K ∧
      Canonical (orbit 196 (((t-1)-1)-1)) q K ∧
      K+1=L ∧ 5≤K ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum f K) K j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f K) K=1 ∧
      nextWidth (columnSum q K) K=K ∧
      (∀ j, j<K → nextColumns (columnSum q K) K j=columnSum f K j) ∧
      DecimalDigits.carry (columnSum q K) K=0 ∧
      wordPrefix (columnSum e L) 4=[1,7,5,12+b] ∧
      wordPrefix (columnSum f K) 4=[10,15,9,2+b] ∧
      wordPrefix (columnSum q K) 4=[5,7,9,11] := by
  obtain ⟨e,J,he,hJL,hwe,hme,hne,hno⟩ :=
    actual_nongrowing_four_relation t L 2 14 11 (5+2*b) d (by omega) hd hp
      (fun q K ha hK hip =>
        short_forward_nongrowing 2 [14,11,5+2*b] (by decide) (by decide)
          (growing_two_large_second_false 14 11 (5+2*b) (by decide))
          q K ha (by change 4≤K; exact hK) hip)
  subst J
  have hep := nongrowing_two_fourteen_eleven_bit_source b hb _ hno
  have ht1 := actual_width_four_positive (t-1) L e (by omega) he
  have hhead : columnSum e L 0=1 :=
    congrArg (fun xs : List Nat => xs.headD 0) hep
  obtain ⟨f,K,hf,hwf,hmf,hgf⟩ :=
    actual_head_one_growing_predecessor (t-1) L e ht1 (by omega) he hhead
  have hKL : K+1=L := by simpa [nextWidth,hgf] using hwf
  have hK : 5≤K := by omega
  have haf := canonical_admissible _ _ _ hf
  have hip := (image_four (columnSum f K) K L e (by omega) hmf).trans hep
  obtain ⟨hzero,htail⟩ :=
    growing_four_frame 1 7 5 (12+b) (by decide) (by decide)
      (columnSum f K) K haf (by omega) hgf hip
  change columnSum f K 0=10 at hzero
  change OverflowTail [7,5,12+b] (segment (columnSum f K) 1 3) 10 1 1 at htail
  have hseg := growing_one_seven_five_bit_source b hb _ htail
  have hfp : wordPrefix (columnSum f K) 4=[10,15,9,2+b] := by
    have hs := congrArg (fun xs : List Nat => 10::xs) hseg
    change [10,columnSum f K 1,columnSum f K 2,columnSum f K 3]=[10,15,9,2+b] at hs
    rw [prefix_four,hzero]
    exact hs
  obtain ⟨q,hq,hwq,hmq,hnq,hqp⟩ :=
    actual_ten_fifteen_nine_bit_constant_predecessor ((t-1)-1) K b f hK hb hf hfp
  have ht2 := actual_width_four_positive ((t-1)-1) K f (by omega) hf
  refine ⟨by omega,e,f,q,K,he,hf,hq,hKL,hK,hwe,hme,hne,hwf,hmf,hgf,
    hwq,hmq,hnq,hep,hfp,hqp⟩

theorem actual_five_nine_three_bit_predecessor_with_constant_arm
    (t L b : Nat) (d : Nat → Nat) (hL : 6≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,9,3,11+4*b]) :
    ∃ (o : Nat → Nat) (O : Nat),
      Canonical (orbit 196 (t-1)) o O ∧ 5≤O ∧
      nextWidth (columnSum o O) O=L ∧
      (∀ j, j<L → nextColumns (columnSum o O) O j=columnSum d L j) ∧
      ((DecimalDigits.carry (columnSum o O) O=0 ∧ O=L ∧
          wordPrefix (columnSum o O) 4=[2,14,11,5+2*b]) ∨
       (DecimalDigits.carry (columnSum o O) O=1 ∧ O+1=L ∧
          wordPrefix (columnSum o O) 4=[14,13,9,1+4*b])) ∧
      (DecimalDigits.carry (columnSum o O) O=0 →
        3≤t-1 ∧ ∃ (e f q : Nat → Nat) (K : Nat),
          Canonical (orbit 196 ((t-1)-1)) e O ∧
          Canonical (orbit 196 (((t-1)-1)-1)) f K ∧
          Canonical (orbit 196 ((((t-1)-1)-1)-1)) q K ∧
          K+1=O ∧ 5≤K ∧
          nextWidth (columnSum e O) O=O ∧
          (∀ j, j<O → nextColumns (columnSum e O) O j=columnSum o O j) ∧
          DecimalDigits.carry (columnSum e O) O=0 ∧
          nextWidth (columnSum f K) K=O ∧
          (∀ j, j<O → nextColumns (columnSum f K) K j=columnSum e O j) ∧
          DecimalDigits.carry (columnSum f K) K=1 ∧
          nextWidth (columnSum q K) K=K ∧
          (∀ j, j<K → nextColumns (columnSum q K) K j=columnSum f K j) ∧
          DecimalDigits.carry (columnSum q K) K=0 ∧
          wordPrefix (columnSum e O) 4=[1,7,5,12+b] ∧
          wordPrefix (columnSum f K) 4=[10,15,9,2+b] ∧
          wordPrefix (columnSum q K) 4=[5,7,9,11]) := by
  obtain ⟨o,O,ho,hO,hwo,hmo,hmodes⟩ :=
    actual_five_nine_three_bit_predecessor t L b d hL hb hd hp
  refine ⟨o,O,ho,hO,hwo,hmo,hmodes,?_⟩
  intro hng
  rcases hmodes with hflat|hgrow
  · exact actual_two_fourteen_eleven_bit_three_predecessors
      (t-1) O b o (by omega) hb ho hflat.2.2
  · omega

end Actual196HighFourthEighteenGenuineConstantArm

#print axioms Actual196HighFourthEighteenGenuineConstantArm.actual_five_seven_fourteen_impossible
#print axioms Actual196HighFourthEighteenGenuineConstantArm.actual_two_fourteen_eleven_bit_three_predecessors
#print axioms Actual196HighFourthEighteenGenuineConstantArm.actual_five_nine_three_bit_predecessor_with_constant_arm
