import OneEightLow111OneSuccessor
import HeadTenTransientReflectedCarries

namespace P196.Research.OneEightLow111OneUpperEntry
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111Corridor
open P196.Research.OneEightLow111OneSuccessor
open P196.Research.HeadTenTransientReflectedCarries
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def OneUpperEntry (P U : Nat → Nat) (W L i : Nat) : Prop :=
  UpperMismatch P W (i+2) ∧ U (i+2)=10 ∧
  carry U (L-(i+3))=0 ∧
  nextColumns U L (i+2)=0 ∧
  nextColumns (nextColumns U L) L (i+2)=carry (nextColumns U L) (L-(i+3)) ∧
  nextColumns (nextColumns (nextColumns U L) L) L (i+2)=
    1+2*carry (nextColumns U L) (L-(i+3))+
      carry (nextColumns (nextColumns U L) L) (L-(i+3)) ∧
  ((carry (nextColumns U L) (L-(i+3))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(i+3))=0 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (i+2)=1) ∨
   (carry (nextColumns U L) (L-(i+3))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(i+3))=1 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (i+2)=2) ∨
   (carry (nextColumns U L) (L-(i+3))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(i+3))=1 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4)) ∧
  carry U (i+3)=1 ∧ carry (nextColumns U L) (i+3)=0 ∧
  carry (nextColumns (nextColumns U L) L) (i+3)=0 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (i+2)=1

theorem same_one_upper_entry
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i)
    (hExit : OneEightLow111ExitPorts P U W L i)
    (hOne : U (i+1)=1)
    (hHigh : carry U (L-(i+2))=1) :
    OneUpperEntry P U W L i := by
  have successor := same_low111_one_matched_successor
    P U W L i hP hU hT hR hLW hGrowP hPU hcU hcT hExit hOne
  have upperAndTen : UpperMismatch P W (i+2) ∧ U (i+2)=10 := by
    rcases successor.2 with ⟨zero,_normal⟩ | ⟨_one,upper,ten⟩
    · omega
    · exact ⟨upper,ten⟩
  obtain ⟨_matched,_notNine,ports,_q3,_q8,_q12,_q17,_values⟩ := hExit
  obtain ⟨room,rows,_ancestor,_aBit,_bBit,_cBit,ul,tl,rl,_nine⟩ := ports
  have chosen : nextColumns U L (i+1)=4 ∧
      nextColumns (nextColumns U L) L (i+1)=9 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 := by
    rcases rows with ⟨u0,_⟩ | ⟨_u1,a0,_⟩ |
      ⟨_u1,_a1,_b0,_c0,t4,r9,q9⟩ | ⟨u4,_⟩ | ⟨u9,_⟩
    · omega
    · omega
    · exact ⟨t4,r9,q9⟩
    · omega
    · omega
  have lowU : carry U (i+2)=0 := by
    simpa only [hOne,Nat.reduceAdd,Nat.reduceDiv] using ul
  have lowT : carry (nextColumns U L) (i+2)=0 := by
    simpa only [chosen.1,Nat.reduceAdd,Nat.reduceDiv] using tl
  have lowR : carry (nextColumns (nextColumns U L) L) (i+2)=1 := by
    simpa only [chosen.2.1,Nat.reduceAdd,Nat.reduceDiv] using rl
  have highU : carry U (L-(i+3))=0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      same_head_ten_upper_reflected_zero
        P U W L (i+2) hP hU hLW hGrowP hPU hP0 room upperAndTen.1
  have inside : i+2<L := by omega
  have index : L-1-(i+2)=L-(i+3) := by omega
  let b := carry (nextColumns U L) (L-(i+3))
  let c := carry (nextColumns (nextColumns U L) L) (L-(i+3))
  have bBit : b≤1 := carry_bounded (nextColumns U L) L hT.2.2.1 _ (Nat.sub_le _ _)
  have cBit : c≤1 := carry_bounded (nextColumns (nextColumns U L) L) L hR.2.2.1 _ (Nat.sub_le _ _)
  have bSmall : b<10 := by omega
  have bOneSmall : b+1<10 := by omega
  have bcSmall : b+c<10 := by omega
  have tZero : nextColumns U L (i+2)=0 := by
    simpa only [index,upperAndTen.2,lowU,highU,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using
      folded_emission_no_overflow U L (i+2) inside hU.2.2.2.1 hcU
  have rValue : nextColumns (nextColumns U L) L (i+2)=b := by
    simpa only [index,tZero,lowT,Nat.zero_add,Nat.reduceMod,Nat.mod_eq_of_lt bSmall,b] using
      folded_emission_no_overflow (nextColumns U L) L (i+2) inside hT.2.2.2.1 hcT
  have qEmission := folded_emission_no_overflow
    (nextColumns (nextColumns U L) L) L (i+2) inside hR.2.2.2.1 hcR
  have qValue : nextColumns (nextColumns (nextColumns U L) L) L (i+2)=1+2*b+c := by
    have emission : nextColumns (nextColumns (nextColumns U L) L) L (i+2)=
        (b+1)%10+(b+c)%10 := by
      simpa only [index,rValue,lowR,c] using qEmission
    rw [Nat.mod_eq_of_lt bOneSmall,Nat.mod_eq_of_lt bcSmall] at emission
    omega
  have support := P196.Research.NineZeroLowFutureTransition.future_nine_zero_next_low_support
    (nextColumns (nextColumns (nextColumns U L) L) L) L i
    hQ hB (by omega) hcQ hcB hcC hsmall
    hFuture.1 hFuture.2.1 hFuture.2.2.1 hFuture.2.2.2
  obtain ⟨_qLow,_qBack,bLow,cLow,_futureCases⟩ := support.2.2.2.2.2 chosen.2.2
  have supportNext := P196.Research.NineZeroLowFutureTransition.future_nine_zero_next_low_support
    (nextColumns (nextColumns (nextColumns U L) L) L) L (i+1)
    hQ hB (by omega) hcQ hcB hcC hsmall chosen.2.2 support.1
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using bLow)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using cLow)
  have qNotThree : nextColumns (nextColumns (nextColumns U L) L) L (i+2)≠3 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using supportNext.2.1
  have combinations :
      (b=0 ∧ c=0 ∧ nextColumns (nextColumns (nextColumns U L) L) L (i+2)=1) ∨
      (b=0 ∧ c=1 ∧ nextColumns (nextColumns (nextColumns U L) L) L (i+2)=2) ∨
      (b=1 ∧ c=1 ∧ nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4) := by omega
  have nextLowU : carry U (i+3)=1 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,upperAndTen.2,lowU,Nat.add_zero,Nat.reduceDiv] using
      (folded_carry_transition U L (i+2) inside hU.2.2.2.1).1
  have nextLowT : carry (nextColumns U L) (i+3)=0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,tZero,lowT,Nat.reduceDiv] using
      (folded_carry_transition (nextColumns U L) L (i+2) inside hT.2.2.2.1).1
  have nextLowR : carry (nextColumns (nextColumns U L) L) (i+3)=0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,rValue,lowR,Nat.div_eq_of_lt bOneSmall] using
      (folded_carry_transition (nextColumns (nextColumns U L) L) L (i+2) inside hR.2.2.2.1).1
  refine ⟨upperAndTen.1,upperAndTen.2,highU,tZero,rValue,qValue,combinations,
    nextLowU,nextLowT,nextLowR,?_⟩
  simpa only [Nat.add_assoc,Nat.reduceAdd] using supportNext.1

#print axioms same_one_upper_entry
end P196.Research.OneEightLow111OneUpperEntry
