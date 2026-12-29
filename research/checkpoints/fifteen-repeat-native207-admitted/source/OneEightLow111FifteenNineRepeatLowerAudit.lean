import OneEightLow111FifteenNineRepeatLower

namespace P196.Research.OneEightLow111FifteenNineRepeatLowerLiteralAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111FifteenNineRepeatLower
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_fifteen_nine_repeat_frame
    (P U : Nat → Nat)
    (W L i : Nat)
    (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1)
    (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : (i<W ∧ (P i = 6 + 9 * carry P (W - i) ∧
  carry P (i + 1) = carry P (W - i)) ∧ U i=15 ∧ (nextColumns U L) i=11 ∧ (nextColumns (nextColumns U L) L) i=4 ∧
    carry U i=0 ∧ carry (nextColumns U L) i=1 ∧ carry (nextColumns (nextColumns U L) L) i=1 ∧
    carry U (L-(i+1))=1 ∧ carry (nextColumns U L) (L-(i+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+1))=0))
    (qRepeat : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9) :
    ((i+1)<W ∧ (P (i+1) = 9 + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=15 ∧ (nextColumns U L) (i+1)=11 ∧ (nextColumns (nextColumns U L) L) (i+1)=4 ∧
    carry U (i+1)=1 ∧ carry (nextColumns U L) (i+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (i+1)=0 ∧
    carry U (L-((i+1)+1))=0 ∧ carry (nextColumns U L) (L-((i+1)+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-((i+1)+1))=1) := by
  exact same_fifteen_nine_repeat_frame P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qRepeat

#check literal_same_fifteen_nine_repeat_frame
#print axioms literal_same_fifteen_nine_repeat_frame

theorem literal_same_fifteen_nine_repeated_frame_lower_exit
    (P U : Nat → Nat)
    (W L i : Nat)
    (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1)
    (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (state : (i<W ∧ (P i = 9 + 9 * carry P (W - i) ∧
  carry P (i + 1) = carry P (W - i)) ∧ U i=15 ∧ (nextColumns U L) i=11 ∧ (nextColumns (nextColumns U L) L) i=4 ∧
    carry U i=1 ∧ carry (nextColumns U L) i=1 ∧ carry (nextColumns (nextColumns U L) L) i=0 ∧
    carry U (L-(i+1))=0 ∧ carry (nextColumns U L) (L-(i+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+1))=1)) :
    i+1<W ∧ (P (i+1) = 9 ∧ carry P ((i+1) + 1) = 1 ∧ carry P (W - (i+1)) = 0) ∧ U (i+1)=8 ∧
      (∃ lowerExitIndex lowerExitBase,(i+1)<lowerExitIndex ∧ lowerExitIndex<W ∧ lowerExitBase≤8 ∧
    (P lowerExitIndex = lowerExitBase + 9 * carry P (W - lowerExitIndex) ∧
  carry P (lowerExitIndex + 1) = carry P (W - lowerExitIndex)) ∧ U lowerExitIndex=lowerExitBase+10 ∧
    (∀ s,(i+1)≤s → s<lowerExitIndex →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((i+1)<s → U s=9))) := by
  exact same_fifteen_nine_repeated_frame_lower_exit P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT state

#check literal_same_fifteen_nine_repeated_frame_lower_exit
#print axioms literal_same_fifteen_nine_repeated_frame_lower_exit

theorem literal_same_fifteen_nine_repeat_finite_lower_return
    (P U : Nat → Nat)
    (W L i : Nat)
    (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1)
    (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : (i<W ∧ (P i = 6 + 9 * carry P (W - i) ∧
  carry P (i + 1) = carry P (W - i)) ∧ U i=15 ∧ (nextColumns U L) i=11 ∧ (nextColumns (nextColumns U L) L) i=4 ∧
    carry U i=0 ∧ carry (nextColumns U L) i=1 ∧ carry (nextColumns (nextColumns U L) L) i=1 ∧
    carry U (L-(i+1))=1 ∧ carry (nextColumns U L) (L-(i+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+1))=0))
    (qRepeat : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9) :
    ((i+1)<W ∧ (P (i+1) = 9 + 9 * carry P (W - (i+1)) ∧
  carry P ((i+1) + 1) = carry P (W - (i+1))) ∧ U (i+1)=15 ∧ (nextColumns U L) (i+1)=11 ∧ (nextColumns (nextColumns U L) L) (i+1)=4 ∧
    carry U (i+1)=1 ∧ carry (nextColumns U L) (i+1)=1 ∧ carry (nextColumns (nextColumns U L) L) (i+1)=0 ∧
    carry U (L-((i+1)+1))=0 ∧ carry (nextColumns U L) (L-((i+1)+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-((i+1)+1))=1) ∧
      i+2<W ∧ (P (i+2) = 9 ∧ carry P ((i+2) + 1) = 1 ∧ carry P (W - (i+2)) = 0) ∧ U (i+2)=8 ∧
      (∃ lowerExitIndex lowerExitBase,(i+2)<lowerExitIndex ∧ lowerExitIndex<W ∧ lowerExitBase≤8 ∧
    (P lowerExitIndex = lowerExitBase + 9 * carry P (W - lowerExitIndex) ∧
  carry P (lowerExitIndex + 1) = carry P (W - lowerExitIndex)) ∧ U lowerExitIndex=lowerExitBase+10 ∧
    (∀ s,(i+2)≤s → s<lowerExitIndex →
      (P s = 9 ∧ carry P (s + 1) = 1 ∧ carry P (W - s) = 0) ∧ ((i+2)<s → U s=9))) := by
  exact same_fifteen_nine_repeat_finite_lower_return P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qRepeat

#check literal_same_fifteen_nine_repeat_finite_lower_return
#print axioms literal_same_fifteen_nine_repeat_finite_lower_return

end P196.Research.OneEightLow111FifteenNineRepeatLowerLiteralAudit
