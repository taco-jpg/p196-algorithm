import Lean
import P196.Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
import P196.Actual196OneEightFourteenFourteenFifthBound

/-!
Retain the complete selected actual ancestry and transport its sixth-column
constraint through the SAME five maps. The accepted inverse and growing
balance APIs retain the source-nine alternatives. Existing prefix transports
and earlier records receive no new arithmetic credit.
-/
namespace Actual196HighFourthUpperFifthTailRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
open Actual196OneEightFourteenFourteenFifthBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_drop_four
    (A B C D a b c d : Nat) (p s : List Nat)
    (h : NoOverflow (A::B::C::D::p) (a::b::c::d::s) 0 0) :
    ∃ z, z<2 ∧
      D=SevenColumn.lowDigit d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)))+
        SevenColumn.lowDigit d z ∧
      NoOverflow p s
        (SevenColumn.carry d
          (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)))) z := by
  obtain ⟨a0,z0,s1,hs0,_ha0,_hz0,_hy0,_he0,tail0⟩ := nongrowing_uncons h
  have hh0 := List.cons.inj hs0
  rw [←hh0.1,←hh0.2] at tail0
  obtain ⟨a1,z1,s2,hs1,_ha1,_hz1,_hy1,_he1,tail1⟩ := nongrowing_uncons tail0
  have hh1 := List.cons.inj hs1
  rw [←hh1.1,←hh1.2] at tail1
  obtain ⟨a2,z2,s3,hs2,_ha2,_hz2,_hy2,_he2,tail2⟩ := nongrowing_uncons tail1
  have hh2 := List.cons.inj hs2
  rw [←hh2.1,←hh2.2] at tail2
  obtain ⟨a3,z3,s4,hs3,_ha3,hz3,_hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hh3 := List.cons.inj hs3
  rw [←hh3.1] at he3 tail3
  rw [←hh3.2] at tail3
  exact ⟨z3,hz3,he3,tail3⟩

private theorem nongrowing_two_cells
    (A B a b x y : Nat)
    (h : NoOverflow [A,B] [a,b] x y) :
    ∃ z n, a<19 ∧ b<19 ∧ z<2 ∧ n<2 ∧
      SevenColumn.carry a z=y ∧
      A=SevenColumn.lowDigit a x+SevenColumn.lowDigit a z ∧
      SevenColumn.carry b n=z ∧
      B=SevenColumn.lowDigit b (SevenColumn.carry a x)+SevenColumn.lowDigit b n := by
  obtain ⟨a0,z,s1,hs0,ha0,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hh0 := List.cons.inj hs0
  rw [←hh0.1] at ha0 hy0 he0 tail0
  rw [←hh0.2] at tail0
  obtain ⟨a1,n,_s2,hs1,ha1,hn,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  have hh1 := List.cons.inj hs1
  rw [←hh1.1] at ha1 hy1 he1
  exact ⟨z,n,ha0,ha1,hz,hn,hy0,he0,hy1,he1⟩

private theorem nongrowing_large_reverse_one_balance
    (V A x z : Nat) (hV : 11≤V) (hA : A<19) (hx : x<2) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : V=SevenColumn.lowDigit A x+SevenColumn.lowDigit A z) :
    SevenColumn.carry A x=1 ∧ V+20=2*A+x+z := by
  have hupper := (kOneReturnAccepted% small_carry_upper_one) A x hA hx
  have hbalx := (kOneReturnAccepted% low_carry_sum) A x
  have hbalz := (kOneReturnAccepted% low_carry_sum) A z
  rw [hy] at hbalz
  have hcases : SevenColumn.carry A x=0 ∨ SevenColumn.carry A x=1 := by omega
  rcases hcases with hzero | hone
  · have hquot : (A+x)/10=0 := hzero
    have hsmall : A+x≤9 := by omega
    rw [hzero] at hbalx
    omega
  · rw [hone] at hbalx
    exact ⟨hone,by omega⟩

private theorem nongrowing_three_maps_fifth
    (H A B C D E F : Nat) (hH : 13≤H)
    (h0 : NoOverflow [16,12,0,7,9,H] [8,6,0,3,A,B] 0 0)
    (h1 : NoOverflow [8,6,0,3,A,B] [4,3,0,1,C,D] 0 0)
    (h2 : NoOverflow [4,3,0,1,C,D] [2,1,10,0,E,F] 0 0) :
    E=7 ∨ E=8 := by
  obtain ⟨z0,hz0,he0,tail0⟩ :=
    nongrowing_drop_four 16 12 0 7 8 6 0 3 [9,H] [A,B] h0
  change 7=3+SevenColumn.lowDigit 3 z0 at he0
  have hlow0 : SevenColumn.lowDigit 3 z0=3+z0 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hlow0] at he0
  have hz01 : z0=1 := by omega
  change NoOverflow [9,H] [A,B] 0 z0 at tail0
  rw [hz01] at tail0
  obtain ⟨a,n,hA,hB,ha,hn,hyA,heA,hyB,heB⟩ :=
    nongrowing_two_cells 9 H A B 0 1 tail0
  have hAcases := (upperThirdPrior% nongrowing_nine_zero_one) A a hA ha hyA heA
  obtain ⟨z1,hz1,he1,tail1⟩ :=
    nongrowing_drop_four 8 6 0 3 4 3 0 1 [A,B] [C,D] h1
  change 3=1+SevenColumn.lowDigit 1 z1 at he1
  have hlow1 : SevenColumn.lowDigit 1 z1=1+z1 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hlow1] at he1
  have hz11 : z1=1 := by omega
  change NoOverflow [A,B] [C,D] 0 z1 at tail1
  rw [hz11] at tail1
  obtain ⟨c,m,hC,hD,hc,hm,hyC,heC,hyD,heD⟩ :=
    nongrowing_two_cells A B C D 0 1 tail1
  obtain ⟨z2,hz2,he2,tail2⟩ :=
    nongrowing_drop_four 4 3 0 1 2 1 10 0 [C,D] [E,F] h2
  change 1=1+SevenColumn.lowDigit 0 z2 at he2
  have hlow2 : SevenColumn.lowDigit 0 z2=z2 := by
    simpa only [SevenColumn.lowDigit, Nat.zero_add] using
      (Nat.mod_eq_of_lt (by omega : z2<10))
  rw [hlow2] at he2
  have hz20 : z2=0 := by omega
  change NoOverflow [C,D] [E,F] 0 z2 at tail2
  rw [hz20] at tail2
  obtain ⟨e,k,hE,hF,he,hk,hyE,heE,hyF,heF⟩ :=
    nongrowing_two_cells C D E F 0 0 tail2
  have hDsmall : C=9 → False := by
    intro hC9
    have hEs := (kOneReturnPrior% nongrowing_nine_zero_zero_source)
      E e he hyE (by simpa only [hC9] using heE)
    rw [hEs.2.1] at hyF
    rw [hEs.2.2] at heF
    have hA9 : A=9 := by
      rcases hAcases with ⟨hA9,_ha1,_hAlow⟩ | ⟨hA14,_ha1,_hAlow⟩
      · exact hA9
      · rw [hA14,hC9] at heC
        have hcCases : c=0 ∨ c=1 := by omega
        rcases hcCases with rfl | rfl
        · change 14=18 at heC
          omega
        · change 14=9 at heC
          omega
    have hCs := (upperThirdPrior% nongrowing_nine_zero_one)
      C c hC hc hyC (by simpa only [hA9] using heC)
    have hc1 : c=1 := by
      rcases hCs with ⟨_hC9,hc1,_hClow⟩ | ⟨hC14,_hc1,_hClow⟩
      · exact hc1
      · omega
    rw [hc1] at hyD
    have hB16 : 16≤B := by
      rcases hAcases with ⟨_hA9,ha1,hAlow⟩ | ⟨_hA14,ha1,hAlow⟩
      · rw [ha1] at hyB
        rw [hAlow] at heB
        have hbal := nongrowing_large_reverse_one_balance H B 0 n
          (by omega) hB (by decide) hn hyB heB
        omega
      · rw [ha1] at hyB
        rw [hAlow] at heB
        have hbal := nongrowing_large_reverse_one_balance H B 1 n
          (by omega) hB (by decide) hn hyB heB
        omega
    have hCzero : SevenColumn.carry C 0=0 := by
      rw [hC9]
      all_goals decide +kernel
    rw [hCzero] at heD
    have hDlow := nongrowing_large_reverse_one_balance B D 0 m
      (by omega) hD (by decide) hm hyD heD
    have hD18 : 18≤D := by omega
    have hFbound := nongrowing_large_reverse_one_balance D F 0 k
      (by omega) hF (by decide) hk hyF heF
    omega
  have hCcases : C=14 ∨ C=17 := by
    rcases hAcases with ⟨hA9,_ha1,_hAlow⟩ | ⟨hA14,_ha1,_hAlow⟩
    · have hcases := (upperThirdPrior% nongrowing_nine_zero_one)
        C c hC hc hyC (by simpa only [hA9] using heC)
      rcases hcases with ⟨hC9,_hc1,_hClow⟩ | ⟨hC14,_hc1,_hClow⟩
      · exact False.elim (hDsmall hC9)
      · exact Or.inl hC14
    · have hfix : C=17 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
        simpa using
          (nongrowing_inverse_unique 14 C 0 1 c
            (by decide) (by decide) (by decide) hC (by decide) hc hyC
            (by simpa only [hA14] using heC))
      exact Or.inr hfix.1
  rcases hCcases with hC14 | hC17
  · have hfix : E=7 ∧ e=0 ∧ SevenColumn.carry E 0=0 := by
      simpa using nongrowing_inverse_unique 14 E 0 0 e
        (by decide) (by decide) (by decide) hE (by decide) he hyE
        (by simpa only [hC14] using heE)
    exact Or.inl hfix.1
  · have hfix : E=8 ∧ e=1 ∧ SevenColumn.carry E 0=0 := by
      simpa using nongrowing_inverse_unique 17 E 0 0 e
        (by decide) (by decide) (by decide) hE (by decide) he hyE
        (by simpa only [hC17] using heE)
    exact Or.inr hfix.1

private theorem overflow_drop_three
    (A B C a b c prev x y : Nat) (p s : List Nat)
    (h : OverflowTail (A::B::C::p) (a::b::c::s) prev x y) :
    ∃ z, z<2 ∧
      C=SevenColumn.lowDigit c (SevenColumn.carry b (SevenColumn.carry a x))+
        SevenColumn.lowDigit b z ∧
      OverflowTail p s c
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a x))) z := by
  obtain ⟨a0,z0,s1,hs0,_ha0,_hz0,_hy0,_he0,tail0⟩ := overflow_uncons h
  have hh0 := List.cons.inj hs0
  rw [←hh0.1,←hh0.2] at tail0
  obtain ⟨a1,z1,s2,hs1,_ha1,_hz1,_hy1,_he1,tail1⟩ := overflow_uncons tail0
  have hh1 := List.cons.inj hs1
  rw [←hh1.1,←hh1.2] at tail1
  obtain ⟨a2,z2,s3,hs2,_ha2,hz2,_hy2,he2,tail2⟩ := overflow_uncons tail1
  have hh2 := List.cons.inj hs2
  rw [←hh2.1] at he2 tail2
  rw [←hh2.2] at tail2
  exact ⟨z2,hz2,he2,tail2⟩

private theorem growing_same_fifth_lower
    (B D U V : Nat) (hB7 : 7≤B) (hB8 : B≤8)
    (h : OverflowTail [1,10,0,B,D] [9,0,0,U,V] 11 1 1) : 7≤U := by
  obtain ⟨z,hz,he,tail⟩ :=
    overflow_drop_three 1 10 0 9 0 0 11 1 1 [B,D] [U,V] h
  have hleft : SevenColumn.lowDigit 0
      (SevenColumn.carry 0 (SevenColumn.carry 9 1))=0 := by
    decide +kernel
  rw [hleft,Nat.zero_add] at he
  have hlow : SevenColumn.lowDigit 0 z=z := by
    simpa only [SevenColumn.lowDigit, Nat.zero_add] using
      (Nat.mod_eq_of_lt (by omega : z<10))
  rw [hlow] at he
  have hz0 : z=0 := by omega
  change OverflowTail [B,D] [U,V] 0 0 z at tail
  rw [hz0] at tail
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,he0,tail0⟩ := overflow_uncons tail
  have hh0 := List.cons.inj hs0
  rw [←hh0.1] at hA he0 tail0
  rw [←hh0.2] at tail0
  obtain ⟨_A1,r,_s2,_hs1,_hA1,hr,hy1,_he1,_tail1⟩ := overflow_uncons tail0
  have hbalance := growing_source_balance 0 B 0 U p r
    (by omega) hB8 (by decide) hA hp hr hy0
    (by simpa only [Nat.zero_add] using he0) hy1
  omega

private theorem nongrowing_same_fifth_lower
    (U V A B : Nat) (hU : 7≤U)
    (h : NoOverflow [11,9,0,0,U,V] [5,14,9,9,A,B] 0 0) : 13≤A := by
  obtain ⟨z,hz,he,tail⟩ :=
    nongrowing_drop_four 11 9 0 0 5 14 9 9 [U,V] [A,B] h
  have hleft : SevenColumn.lowDigit 9
      (SevenColumn.carry 9
        (SevenColumn.carry 14 (SevenColumn.carry 5 0)))=0 := by
    decide +kernel
  rw [hleft,Nat.zero_add] at he
  have hz1 : z=1 := by
    have hcases : z=0 ∨ z=1 := by omega
    rcases hcases with hzero | hone
    · rw [hzero] at he
      change 0=9 at he
      omega
    · exact hone
  change NoOverflow [U,V] [A,B] 1 z at tail
  rw [hz1] at tail
  obtain ⟨p,n,hA,_hB,hp,_hn,hyA,heA,_hyB,_heB⟩ :=
    nongrowing_two_cells U V A B 1 1 tail
  have hquot : (A+p)/10=1 := hyA
  have hA9 : 9≤A := by omega
  have hAone : SevenColumn.carry A 1=1 := by
    unfold SevenColumn.carry
    omega
  have hbal1 := (kOneReturnAccepted% low_carry_sum) A 1
  have hbalp := (kOneReturnAccepted% low_carry_sum) A p
  rw [hAone] at hbal1
  rw [hyA] at hbalp
  omega

private theorem prefix_six_of_four
    (q : Nat → Nat) (A B C D : Nat)
    (h : wordPrefix q 4=[A,B,C,D]) :
    wordPrefix q 6=[A,B,C,D,q 4,q 5] := by
  have h0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) h
  have h1 : q 1=B := congrArg (fun xs : List Nat => xs.getD 1 0) h
  have h2 : q 2=C := congrArg (fun xs : List Nat => xs.getD 2 0) h
  have h3 : q 3=D := congrArg (fun xs : List Nat => xs.getD 3 0) h
  change [q 0,q 1,q 2,q 3,q 4,q 5]=[A,B,C,D,q 4,q 5]
  rw [h0,h1,h2,h3]

private theorem same_step_six_relation
    (t L : Nat) (d e : Nat → Nat) (p s P S : List Nat)
    (hL : 6≤L)
    (hstep : SameNongrowingFourStep t L d e L p s)
    (hp : wordPrefix (columnSum d L) 6=P)
    (hs : wordPrefix (columnSum e L) 6=S) :
    NoOverflow P S 0 0 := by
  have ha : Admissible L (columnSum e L) := canonical_admissible _ _ _ hstep.1
  have hip := ((upperThirdPrior% image_six)
    (columnSum e L) L L d hL hstep.2.2.2.1).trans hp
  have hno := nongrowing_prefix (columnSum e L) L 6 P ha hL
    hstep.2.2.2.2.1 hip
  rw [hs] at hno
  exact hno

private theorem same_chain_fifth_lower
    (t L H K : Nat) (d a b c e f : Nat → Nat)
    (hL : 7≤L) (hH : 13≤H)
    (hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,H])
    (ha : SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3])
    (hb : SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1])
    (hc : SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0])
    (he : Canonical (orbit 196 (t-1-1-1-1)) e K)
    (hKL : K+1=L)
    (hmap : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i)
    (hgrow : DecimalDigits.carry (columnSum e K) K=1)
    (hep : wordPrefix (columnSum e K) 4=[11,9,0,0])
    (hf : SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9]) :
    13≤columnSum f K 4 := by
  have hpa := prefix_six_of_four (columnSum a L) 8 6 0 3 ha.2.2.2.2.2.2.1
  have hpb := prefix_six_of_four (columnSum b L) 4 3 0 1 hb.2.2.2.2.2.2.1
  have hpc := prefix_six_of_four (columnSum c L) 2 1 10 0 hc.2.2.2.2.2.2.1
  have hpe := prefix_six_of_four (columnSum e K) 11 9 0 0 hep
  have hpf := prefix_six_of_four (columnSum f K) 5 14 9 9 hf.2.2.2.2.2.2.1
  have hnoa := same_step_six_relation t L d a
    [16,12,0,7] [8,6,0,3] _ _ (by omega) ha hp hpa
  have hnob := same_step_six_relation (t-1) L a b
    [8,6,0,3] [4,3,0,1] _ _ (by omega) hb hpa hpb
  have hnoc := same_step_six_relation (t-1-1) L b c
    [4,3,0,1] [2,1,10,0] _ _ (by omega) hc hpb hpc
  have hcases := nongrowing_three_maps_fifth H
    (columnSum a L 4) (columnSum a L 5)
    (columnSum b L 4) (columnSum b L 5)
    (columnSum c L 4) (columnSum c L 5) hH hnoa hnob hnoc
  have hc7 : 7≤columnSum c L 4 := by omega
  have hc8 : columnSum c L 4≤8 := by omega
  have hK : 6≤K := by omega
  have hq : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have hnext := ((upperThirdPrior% image_six)
    (columnSum e K) K L c (by omega) hmap).trans hpc
  have htail := actual_overflowTail (columnSum e K) K 1 5 hq
    (by decide) hK hgrow
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns (columnSum e K) K) 1 5)
    (segment (columnSum e K) 1 5) (columnSum e K 0)
    (SevenColumn.carry (columnSum e K 0) 0) 1 at htail
  have hhead : columnSum e K 0=11 :=
    congrArg (fun xs : List Nat => xs.headD 0) hep
  have hrest := congrArg List.tail hnext
  change segment (nextColumns (columnSum e K) K) 1 5=
    [1,10,0,columnSum c L 4,columnSum c L 5] at hrest
  have hsource := congrArg List.tail hpe
  change segment (columnSum e K) 1 5=
    [9,0,0,columnSum e K 4,columnSum e K 5] at hsource
  rw [hrest,hsource,hhead] at htail
  change OverflowTail [1,10,0,columnSum c L 4,columnSum c L 5]
    [9,0,0,columnSum e K 4,columnSum e K 5] 11 1 1 at htail
  have he7 := growing_same_fifth_lower
    (columnSum c L 4) (columnSum c L 5)
    (columnSum e K 4) (columnSum e K 5) hc7 hc8 htail
  have hnof := same_step_six_relation (t-1-1-1-1) K e f
    [11,9,0,0] [5,14,9,9] _ _ hK hf hpe hpf
  exact nongrowing_same_fifth_lower
    (columnSum e K 4) (columnSum e K 5)
    (columnSum f K 4) (columnSum f K 5) he7 hnof

private theorem two_nongrowing_maps_last_source_small
    (A B C D F : Nat) (hA : 13≤A)
    (hcases : (C=4 ∧ D=4) ∨ (C=9 ∧ D=4) ∨ (C=9 ∧ D=9))
    (h0 : NoOverflow [5,14,9,9,A] [2,17,C,D,B] 0 0)
    (h1 : NoOverflow [2,17,C,D,B] [1,8,14,14,F] 0 0) : F≤3 := by
  obtain ⟨z,hz,he,tail⟩ :=
    nongrowing_drop_four 2 17 C D 1 8 14 14 [B] [F] h1
  change D=5+SevenColumn.lowDigit 14 z at he
  have hlow : SevenColumn.lowDigit 14 z=4+z := by
    have hbit : z=0 ∨ z=1 := by omega
    rcases hbit with rfl | rfl <;> decide +kernel
  rw [hlow] at he
  have hC9 : C=9 := by rcases hcases with h | h | h <;> omega
  have hD9 : D=9 := by rcases hcases with h | h | h <;> omega
  have hz0 : z=0 := by omega
  change NoOverflow [B] [F] 1 z at tail
  rw [hz0] at tail
  obtain ⟨r,hr,her,tailr⟩ :=
    nongrowing_drop_four 5 14 9 9 2 17 C D [A] [B] h0
  rw [hC9,hD9] at her tailr
  have hleft : SevenColumn.lowDigit 9
      (SevenColumn.carry 9
        (SevenColumn.carry 17 (SevenColumn.carry 2 0)))=0 := by
    decide +kernel
  rw [hleft,Nat.zero_add] at her
  have hr0 : r=0 := by
    have hbit : r=0 ∨ r=1 := by omega
    rcases hbit with hzero | hone
    · exact hzero
    · rw [hone] at her
      change 9=0 at her
      omega
  change NoOverflow [A] [B] 1 r at tailr
  rw [hr0] at tailr
  obtain ⟨b,n,_s,hs,_hb,_hn,hyB,heB,_tailB⟩ := nongrowing_uncons tailr
  have hb : B=b := congrArg (fun xs : List Nat => xs.headD 0) hs
  rw [←hb] at hyB heB
  have hquotB : (B+n)/10=0 := hyB
  have hB9 : B≤9 := by omega
  have hB8 : B≤8 := by
    by_cases hsmall : B≤8
    · exact hsmall
    · have hB : B=9 := by omega
      have hn0 : n=0 := by omega
      rw [hB,hn0] at heB
      change A=9 at heB
      omega
  obtain ⟨f,k,_s1,hs1,_hf,hk,hyF,heF,_tailF⟩ := nongrowing_uncons tail
  have hf : F=f := congrArg (fun xs : List Nat => xs.headD 0) hs1
  rw [←hf] at hyF heF
  have hquotF : (F+k)/10=0 := hyF
  have hF9 : F≤9 := by omega
  have hF8 : F≤8 := by
    by_cases hsmall : F≤8
    · exact hsmall
    · have hF : F=9 := by omega
      have hk0 : k=0 := by omega
      rw [hF,hk0] at heF
      change B=9 at heF
      omega
  have hlow1 : SevenColumn.lowDigit F 1=F+1 :=
    Nat.mod_eq_of_lt (by omega)
  have hlowk : SevenColumn.lowDigit F k=F+k :=
    Nat.mod_eq_of_lt (by omega)
  rw [hlow1,hlowk] at heF
  omega

private theorem prefix_five_of_four
    (q : Nat → Nat) (A B C D : Nat)
    (h : wordPrefix q 4=[A,B,C,D]) :
    wordPrefix q 5=[A,B,C,D,q 4] := by
  have hs := prefix_six_of_four q A B C D h
  exact congrArg (fun xs : List Nat => xs.take 5) hs

private theorem two_same_nongrowing_predecessors_residual_impossible
    (t L K J C D : Nat) (d e r : Nat → Nat)
    (hL : 6≤L) (hA : 13≤columnSum d L 4)
    (hKL : K=L) (hJK : J=K)
    (he : Canonical (orbit 196 (t-1)) e K)
    (hr : Canonical (orbit 196 ((t-1)-1)) r J)
    (hem : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i)
    (hrm : ∀ i, i<K → nextColumns (columnSum r J) J i=columnSum e K i)
    (hen : DecimalDigits.carry (columnSum e K) K=0)
    (hrn : DecimalDigits.carry (columnSum r J) J=0)
    (hdp : wordPrefix (columnSum d L) 4=[5,14,9,9])
    (hep : wordPrefix (columnSum e K) 4=[2,17,C,D])
    (hrp : wordPrefix (columnSum r J) 4=[1,8,14,14])
    (hcases : (C=4 ∧ D=4) ∨ (C=9 ∧ D=4) ∨ (C=9 ∧ D=9)) : False := by
  subst K
  subst J
  have hpd := prefix_five_of_four (columnSum d L) 5 14 9 9 hdp
  have hpe := prefix_five_of_four (columnSum e L) 2 17 C D hep
  have hpr := prefix_five_of_four (columnSum r L) 1 8 14 14 hrp
  have hae : Admissible L (columnSum e L) := canonical_admissible _ _ _ he
  have har : Admissible L (columnSum r L) := canonical_admissible _ _ _ hr
  have hie := ((kOneReturnAccepted% image_five)
    (columnSum e L) L L d (by omega) hem).trans hpd
  have hir := ((kOneReturnAccepted% image_five)
    (columnSum r L) L L e (by omega) hrm).trans hpe
  have hnoe := nongrowing_prefix (columnSum e L) L 5 _ hae (by omega) hen hie
  have hnor := nongrowing_prefix (columnSum r L) L 5 _ har (by omega) hrn hir
  rw [hpe] at hnoe
  rw [hpr] at hnor
  have hsmall := two_nongrowing_maps_last_source_small
    (columnSum d L 4) (columnSum e L 4) C D (columnSum r L 4)
    hA hcases hnoe hnor
  have hlarge := actual_one_eight_fourteen_fourteen_fifth_lower
    ((t-1)-1) L (columnSum r L 4) r (by omega) hr hpr
  omega

def FiveFourteenUpperFifthTailIncomingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  FiveFourteenIncomingHistory t L d ∧ 13≤columnSum d L 4 ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ 4≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    t-1<t ∧
    (DecimalDigits.carry (columnSum e K) K=1 ∨
     (DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      (wordPrefix (columnSum e K) 4=[2,17,4,4] ∨
       wordPrefix (columnSum e K) 4=[2,17,9,4] ∨
       wordPrefix (columnSum e K) 4=[2,17,9,9]) ∧
      ∃ r J,
        Canonical (orbit 196 ((t-1)-1)) r J ∧ J=K ∧
        nextWidth (columnSum r J) J=K ∧
        (∀ i, i<K → nextColumns (columnSum r J) J i=columnSum e K i) ∧
        DecimalDigits.carry (columnSum r J) J=0 ∧
        (wordPrefix (columnSum r J) 4=[1,8,9,9] ∨
         wordPrefix (columnSum r J) 4=[1,8,14,11] ∨
         wordPrefix (columnSum r J) 4=[1,8,14,14]) ∧
        (t-1)-1<t-1 ∧
        (wordPrefix (columnSum r J) 4=[1,8,9,9] ∨
         wordPrefix (columnSum r J) 4=[1,8,14,11])))

theorem refine_five_fourteen_upper_fifth_tail
    (t L : Nat) (d : Nat → Nat)
    (old : FiveFourteenIncomingHistory t L d)
    (hL : 6≤L) (hA : 13≤columnSum d L 4)
    (hp : wordPrefix (columnSum d L) 4=[5,14,9,9]) :
    FiveFourteenUpperFifthTailIncomingHistory t L d := by
  have hcopy := old
  obtain ⟨e,K,he,hK,hw,hmap,hage,hmodes⟩ := hcopy
  refine ⟨old,hA,e,K,he,hK,hw,hmap,hage,?_⟩
  rcases hmodes with hg | ⟨hn,hKL,hcases,r,J,hr,hJK,hrw,hrmap,hrn,hrcases,hrage⟩
  · exact Or.inl hg
  · refine Or.inr ⟨hn,hKL,hcases,r,J,hr,hJK,hrw,hrmap,hrn,hrcases,hrage,?_⟩
    rcases hrcases with hr0 | hr1 | hr2
    · exact Or.inl hr0
    · exact Or.inr hr1
    · rcases hcases with hp0 | hp1 | hp2
      · exact False.elim
          (two_same_nongrowing_predecessors_residual_impossible
            t L K J 4 4 d e r hL hA hKL hJK he hr hmap hrmap hn hrn
            hp hp0 hr2 (by decide +kernel))
      · exact False.elim
          (two_same_nongrowing_predecessors_residual_impossible
            t L K J 9 4 d e r hL hA hKL hJK he hr hmap hrmap hn hrn
            hp hp1 hr2 (by decide +kernel))
      · exact False.elim
          (two_same_nongrowing_predecessors_residual_impossible
            t L K J 9 9 d e r hL hA hKL hJK he hr hmap hrmap hn hrn
            hp hp2 hr2 (by decide +kernel))

def SixteenTwelveHighSixthActualAncestors
    (t L H : Nat) (d : Nat → Nat) : Prop :=
  SixteenTwelveZeroSevenActualAncestors t L d ∧ 13≤H ∧
  wordPrefix (columnSum d L) 6=[16,12,0,7,9,H] ∧
  ∃ a b c e K f,
    SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3] ∧
    SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1] ∧
    SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0] ∧
    Canonical (orbit 196 (t-1-1-1-1)) e K ∧ 5≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 4=[11,9,0,0] ∧
    OverflowTail [1,10,0] (segment (columnSum e K) 1 3) 11 1 1 ∧
    SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9] ∧
    FiveFourteenIncomingHistory (t-1-1-1-1-1) K f ∧
    t-1<t ∧ t-1-1<t-1 ∧ t-1-1-1<t-1-1 ∧
    t-1-1-1-1<t-1-1-1 ∧ t-1-1-1-1-1<t-1-1-1-1 ∧
    7≤L ∧ 6≤K ∧ 13≤columnSum f K 4 ∧
    FiveFourteenUpperFifthTailIncomingHistory (t-1-1-1-1-1) K f

theorem refine_sixteen_twelve_high_sixth_ancestors
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveZeroSevenActualAncestors t L d)
    (hH : 13≤H)
    (hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,H]) :
    SixteenTwelveHighSixthActualAncestors t L H d := by
  have hcopy := old
  obtain ⟨_hd,hL,_hp4,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,
    htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4⟩ := hcopy
  have h1 : columnSum d L 1=12 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h4 : columnSum d L 4=9 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL7 : 7≤L := by
    by_cases hlarge : 7≤L
    · exact hlarge
    · have hL6 : L=6 := by omega
      have hreflection := columnSum_symmetric d L 1 (by omega)
      have hindex : L-1-1=4 := by omega
      rw [hindex] at hreflection
      omega
  have hK6 : 6≤K := by omega
  have hfifth := same_chain_fifth_lower t L H K d a b c e f
    hL7 hH hp ha hb hc he hKL hmap hgrow hep hf
  have hnew := refine_five_fourteen_upper_fifth_tail
    (t-1-1-1-1-1) K f hprevious hK6 hfifth hf.2.2.2.2.2.2.1
  exact ⟨old,hH,hp,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,
    htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,hnew⟩

def HighFourthUpperFifthTailHistory
    (t L b p : Nat) (d : Nat → Nat) : Prop :=
  HighFourthUpperFifthActualAncestry t L b p d ∧
  ∃ u K e J F,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) e J ∧
    9≤L ∧ K=L ∧ J+1=K ∧ 8≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum e J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum e J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧
    wordPrefix (columnSum u K) 6=[7,10,3,7,17,F] ∧
    wordPrefix (columnSum e J) 6=[16,12,0,7,9,F+10] ∧
    ((p=0 ∧ F=3) ∨ (p=1 ∧ b=0 ∧ F=7) ∨ (p=1 ∧ b=1 ∧ F=8)) ∧
    t-1<t ∧ (t-1)-1<t-1 ∧
    SixteenTwelveZeroSevenActualAncestors ((t-1)-1) J e ∧
    SixteenTwelveHighSixthActualAncestors ((t-1)-1) J (F+10) e

theorem refine_high_fourth_upper_fifth_tail
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthUpperFifthActualAncestry t L b p d) :
    HighFourthUpperFifthTailHistory t L b p d := by
  have hcopy := old
  obtain ⟨_hd,_hL,_hb,_hpbit,_hp,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,
    huw,hew,hum,hem,hun,heg,hup,hep,hcases,hage0,hage1,hprevious⟩ := hcopy
  have hH : 13≤F+10 := by
    rcases hcases with h | h | h <;> omega
  have hnew := refine_sixteen_twelve_high_sixth_ancestors
    ((t-1)-1) J (F+10) e hprevious hH hep
  exact ⟨old,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,
    hup,hep,hcases,hage0,hage1,hprevious,hnew⟩

theorem actual_fifteen_zero_seven_high_fourth_upper_fifth_tail
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthUpperFifthTailHistory t L b p d := by
  have old := actual_fifteen_zero_seven_high_fourth_upper_fifth_ancestry
    t L b p d hL hb hpbit hd hp
  exact refine_high_fourth_upper_fifth_tail t L b p d old

end Actual196HighFourthUpperFifthTailRestriction

#print axioms Actual196HighFourthUpperFifthTailRestriction.refine_five_fourteen_upper_fifth_tail
#print axioms Actual196HighFourthUpperFifthTailRestriction.refine_sixteen_twelve_high_sixth_ancestors
#print axioms Actual196HighFourthUpperFifthTailRestriction.refine_high_fourth_upper_fifth_tail
#print axioms Actual196HighFourthUpperFifthTailRestriction.actual_fifteen_zero_seven_high_fourth_upper_fifth_tail
