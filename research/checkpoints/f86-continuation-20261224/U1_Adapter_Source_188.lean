import OneEightLow111Corridor
import MatchedZeroReflectedSuccessor

namespace P196.Research.OneEightLow111OneSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111Corridor
open P196.Research.MatchedZeroReflectedSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem same_low111_one_matched_successor
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hExit : OneEightLow111ExitPorts P U W L i)
    (hOne : U (i+1)=1) :
    Matched P W (i+1) 0 ∧
      ((carry U (L-(i+2))=0 ∧
          ∃ base, base≤9 ∧ Matched P W (i+2) base ∧ U (i+2)=base) ∨
       (carry U (L-(i+2))=1 ∧ UpperMismatch P W (i+2) ∧ U (i+2)=10)) := by
  obtain ⟨_before,_notNine,ports,_q3,_q8,_q12,_q17,_values⟩ := hExit
  obtain ⟨room,rows,ancestor,_aBit,_bBit,_cBit,ul,tl,_rl,_nine⟩ := ports
  have matchedZero : Matched P W (i+1) 0 := by
    rcases ancestor with ⟨u0,_⟩ | ⟨_u1,matched⟩ | ⟨u4,_⟩ | ⟨u9,_⟩
    · omega
    · exact matched
    · omega
    · omega
  refine ⟨matchedZero,?_⟩
  rcases rows with ⟨u0,_⟩ | ⟨_u1,a0,_⟩ |
    ⟨_u1,a1,b0,c0,t4,_r9,_q9⟩ | ⟨u4,_⟩ | ⟨u9,_⟩
  · omega
  · have normal := same_matched_zero_reflected_zero_successor
      P U W L (i+1) hP hU hLW hGrowP hPU (by omega) matchedZero
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using a0)
    refine Or.inl ⟨a0,?_⟩
    simpa only [Nat.add_assoc,Nat.reduceAdd] using normal
  · have lowU : carry U (i+2)=0 := by
      simpa only [hOne,Nat.reduceAdd,Nat.reduceDiv] using ul
    have lowT : carry (nextColumns U L) (i+2)=0 := by
      simpa only [t4,Nat.reduceAdd,Nat.reduceDiv] using tl
    have upper := same_matched_zero_low00_high100_upper_successor
      P U W L (i+1) hP hU hT hR hLW hGrowP hPU (by omega) matchedZero hcU hcT
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using lowU)
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using lowT)
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using a1)
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using b0)
      (by simpa only [Nat.add_assoc,Nat.reduceAdd] using c0)
    refine Or.inr ⟨a1,?_⟩
    simpa only [Nat.add_assoc,Nat.reduceAdd] using upper
  · omega
  · omega

#print axioms same_low111_one_matched_successor
end P196.Research.OneEightLow111OneSuccessor
