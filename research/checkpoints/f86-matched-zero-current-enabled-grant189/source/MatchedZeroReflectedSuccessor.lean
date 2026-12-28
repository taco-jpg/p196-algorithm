import ActualAncestorPhaseClosure

namespace P196.Research.MatchedZeroReflectedSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem same_matched_zero_reflected_zero_successor
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hRoom : i+1<W) (hMatch : Matched P W i 0)
    (hBack : carry U (L-(i+1))=0) :
    ∃ base, base≤9 ∧ Matched P W (i+1) base ∧ U (i+1)=base := by
  have inside : i+1<L := by omega
  have index : L-1-(i+1)=L-((i+1)+1) := by omega
  have back : 0=(U (i+1)+carry U (L-((i+1)+1)))/10 := by
    simpa only [index,hBack] using
      (folded_carry_transition U L (i+1) inside hU.2.2.2.1).2
  have bound : U (i+1)≤9 := by omega
  have transition := same_matched_ancestor_phase_step
    P U W i 0 hP hRoom hGrowP hPU (by decide) hMatch
  rcases transition.2 with ⟨base,baseBound,matched,emission⟩ |
    ⟨_lower,impossible⟩ | ⟨_upper,ten⟩
  · exact ⟨base,baseBound,matched,by simpa only [Nat.zero_add] using emission⟩
  · omega
  · omega

theorem same_matched_zero_low00_high100_upper_successor
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hRoom : i+1<W) (hMatch : Matched P W i 0)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hUl : carry U (i+1)=0) (hTl : carry (nextColumns U L) (i+1)=0)
    (hUh : carry U (L-(i+1))=1)
    (hTh : carry (nextColumns U L) (L-(i+1))=0)
    (hRh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0) :
    UpperMismatch P W (i+1) ∧ U (i+1)=10 := by
  have inside : i+1<L := by omega
  have index : L-1-(i+1)=L-((i+1)+1) := by omega
  have transition := same_matched_ancestor_phase_step
    P U W i 0 hP hRoom hGrowP hPU (by decide) hMatch
  have bound : U (i+1)≤10 := by
    rcases transition.2 with ⟨_base,baseBound,_matched,emission⟩ |
      ⟨_lower,impossible⟩ | ⟨_upper,ten⟩
    · omega
    · omega
    · omega
  have uBit := carry_bounded U L hU.2.2.1
    (L-((i+1)+1)) (Nat.sub_le _ _)
  have uBack : 1=(U (i+1)+carry U (L-((i+1)+1)))/10 := by
    simpa only [index,hUh] using
      (folded_carry_transition U L (i+1) inside hU.2.2.2.1).2
  have options : U (i+1)=9 ∨ U (i+1)=10 := by omega
  have ten : U (i+1)=10 := by
    rcases options with nine | ten
    · have uNextBack : carry U (L-((i+1)+1))=1 := by omega
      have tNine : nextColumns U L (i+1)=9 := by
        simpa only [index,hUl,nine,uNextBack,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using
          folded_emission_no_overflow U L (i+1) inside hU.2.2.2.1 hcU
      have tBit := carry_bounded (nextColumns U L) L hT.2.2.1
        (L-((i+1)+1)) (Nat.sub_le _ _)
      have tBack : 0=(9+carry (nextColumns U L) (L-((i+1)+1)))/10 := by
        simpa only [index,hTh,tNine] using
          (folded_carry_transition (nextColumns U L) L (i+1) inside hT.2.2.2.1).2
      have tNextBack : carry (nextColumns U L) (L-((i+1)+1))=0 := by omega
      have rEighteen : nextColumns (nextColumns U L) L (i+1)=18 := by
        simpa only [index,hTl,tNine,tNextBack,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using
          folded_emission_no_overflow (nextColumns U L) L (i+1) inside hT.2.2.2.1 hcT
      have rBack : 0=(18+carry (nextColumns (nextColumns U L) L) (L-((i+1)+1)))/10 := by
        simpa only [index,hRh,rEighteen] using
          (folded_carry_transition (nextColumns (nextColumns U L) L) L (i+1) inside hR.2.2.2.1).2
      omega
    · exact ten
  rcases transition.2 with ⟨_base,baseBound,_matched,emission⟩ |
    ⟨_lower,impossible⟩ | ⟨upper,_emission⟩
  · omega
  · omega
  · exact ⟨upper,ten⟩

#print axioms same_matched_zero_reflected_zero_successor
#print axioms same_matched_zero_low00_high100_upper_successor
end P196.Research.MatchedZeroReflectedSuccessor
