import OneEightLow111OneUpperEntry

namespace P196.Research.OneEightLow111OneImmediateReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111Corridor
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111OneUpperEntry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem same_upper_zero_reflected_next_positive
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hk : k<W) (upper : UpperMismatch P W k)
    (hLowU : carry U (k+1)=1)
    (hLowT : carry (nextColumns U L) (k+1)=0)
    (hBackT : carry (nextColumns U L) (L-(k+1))=0)
    (hBackR : carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) :
    ∃ base, 1≤base ∧ base≤9 ∧ Matched P W (k+1) base ∧
      U (k+1)+1=base := by
  have room : k+1<W := by
    by_cases enough : k+1<W
    · exact enough
    · have terminal : W=k+1 := by omega
      have reflection := hP.2.2.2.1 k hk
      have index : W-1-k=0 := by omega
      rw [index,hP0] at reflection
      have nonhead := upper.1
      omega
  obtain ⟨_backOne,transition⟩ :=
    P196.Research.ActualAncestorPhaseClosure.same_upper_ancestor_phase_step
      P U W k hP room hGrowP hPU upper
  rcases transition with ⟨base,positive,bound,matched,emission⟩ |
      ⟨nextUpper,nine,_farOne⟩
  · exact ⟨base,positive,bound,matched,emission⟩
  · have highU : carry U (L-(k+2))=0 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        same_head_ten_upper_reflected_zero
          P U W L (k+1) hP hU hLW hGrowP hPU hP0 room nextUpper
    have inside : k+1<L := by omega
    have index : L-1-(k+1)=L-(k+2) := by omega
    have tNine : nextColumns U L (k+1)=9 := by
      simpa only [index,nine,hLowU,highU,Nat.reduceAdd,Nat.reduceMod] using
        folded_emission_no_overflow U L (k+1) inside hU.2.2.2.1 hcU
    have tBit := carry_bounded (nextColumns U L) L hT.2.2.1
      (L-(k+2)) (Nat.sub_le _ _)
    have tHighStep := (folded_carry_transition
      (nextColumns U L) L (k+1) inside hT.2.2.2.1).2
    rw [index,tNine,hBackT] at tHighStep
    have tBackZero : carry (nextColumns U L) (L-(k+2))=0 := by omega
    have rEighteen : nextColumns (nextColumns U L) L (k+1)=18 := by
      simpa only [index,tNine,hLowT,tBackZero,Nat.reduceAdd,Nat.reduceMod] using
        folded_emission_no_overflow (nextColumns U L) L (k+1) inside hT.2.2.2.1 hcT
    have rHighStep := (folded_carry_transition
      (nextColumns (nextColumns U L) L) L (k+1) inside hR.2.2.2.1).2
    rw [rEighteen,hBackR] at rHighStep
    omega

theorem same_low111_one_q_one_immediate_positive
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
    nextColumns (nextColumns (nextColumns U L) L) L (i+2)=1 →
      ∃ base, 1≤base ∧ base≤9 ∧ Matched P W (i+3) base ∧ U (i+3)+1=base := by
  intro qOne
  have entry := same_one_upper_entry
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall hFuture hExit hOne hHigh
  obtain ⟨upper,_ten,_highU,_tZero,_rValue,_qValue,correlated,uLow,tLow,_rLow,_qLow⟩ := entry
  have backZero : carry (nextColumns U L) (L-(i+3))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(i+3))=0 := by
    rcases correlated with ⟨b0,c0,_q1⟩ | ⟨_b0,_c1,q2⟩ | ⟨_b1,_c1,q4⟩
    · exact ⟨b0,c0⟩
    · omega
    · omega
  have room : i+2<W := hExit.2.2.1.1
  have next := same_upper_zero_reflected_next_positive
    P U W L (i+2) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT room upper
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using uLow)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using tLow)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using backZero.1)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using backZero.2)
  simpa only [Nat.add_assoc,Nat.reduceAdd] using next

#print axioms same_upper_zero_reflected_next_positive
#print axioms same_low111_one_q_one_immediate_positive

theorem same_upper_zero_reflected_next_base_at_most_two
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hk : k<W) (upper : UpperMismatch P W k)
    (hLowU : carry U (k+1)=1)
    (hLowT : carry (nextColumns U L) (k+1)=0)
    (hBackT : carry (nextColumns U L) (L-(k+1))=0)
    (hBackR : carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) :
    ∃ base, 1≤base ∧ base≤2 ∧ Matched P W (k+1) base ∧
      U (k+1)+1=base  := by
  obtain ⟨base,positive,bound,matched,emission⟩ :=
    same_upper_zero_reflected_next_positive
      P U W L k hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hk upper
      hLowU hLowT hBackT hBackR
  have inside : k+1<L := by omega
  have index : L-1-(k+1)=L-(k+2) := by omega
  have uBit := carry_bounded U L hU.2.2.1 (L-(k+2)) (Nat.sub_le _ _)
  have tHighStep := (folded_carry_transition
    (nextColumns U L) L (k+1) inside hT.2.2.2.1).2
  rw [index,hBackT] at tHighStep
  have tSmall : nextColumns U L (k+1)+
      carry (nextColumns U L) (L-(k+2))<10 := by omega
  have rHighStep := (folded_carry_transition
    (nextColumns (nextColumns U L) L) L (k+1) inside hR.2.2.2.1).2
  rw [index,hBackR] at rHighStep
  have rSmall : nextColumns (nextColumns U L) L (k+1)<10 := by omega
  have tEmission := folded_emission_no_overflow
    U L (k+1) inside hU.2.2.2.1 hcU
  rw [index,hLowU] at tEmission
  have tValue : nextColumns U L (k+1)=
      2*U (k+1)+1+carry U (L-(k+2)) := by omega
  have rEmission := folded_emission_no_overflow
    (nextColumns U L) L (k+1) inside hT.2.2.2.1 hcT
  rw [index,hLowT,Nat.add_zero] at rEmission
  have rValue : nextColumns (nextColumns U L) L (k+1)=
      2*nextColumns U L (k+1)+carry (nextColumns U L) (L-(k+2)) := by omega
  exact ⟨base,positive,by omega,matched,emission⟩

theorem same_low111_one_q_one_base_at_most_two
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
    nextColumns (nextColumns (nextColumns U L) L) L (i+2)=1 →
      ∃ base, 1≤base ∧ base≤2 ∧ Matched P W (i+3) base ∧ U (i+3)+1=base := by
  intro qOne
  have entry := same_one_upper_entry
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall hFuture hExit hOne hHigh
  obtain ⟨upper,_ten,_highU,_tZero,_rValue,_qValue,correlated,uLow,tLow,_rLow,_qLow⟩ := entry
  have backZero : carry (nextColumns U L) (L-(i+3))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(i+3))=0 := by
    rcases correlated with ⟨b0,c0,_q1⟩ | ⟨_b0,_c1,q2⟩ | ⟨_b1,_c1,q4⟩
    · exact ⟨b0,c0⟩
    · omega
    · omega
  have room : i+2<W := hExit.2.2.1.1
  have next := same_upper_zero_reflected_next_base_at_most_two
    P U W L (i+2) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT room upper
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using uLow)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using tLow)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using backZero.1)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using backZero.2)
  simpa only [Nat.add_assoc,Nat.reduceAdd] using next

#print axioms same_upper_zero_reflected_next_base_at_most_two
#print axioms same_low111_one_q_one_base_at_most_two
end P196.Research.OneEightLow111OneImmediateReturn
