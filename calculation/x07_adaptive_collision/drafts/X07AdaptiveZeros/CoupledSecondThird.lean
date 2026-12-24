import P196.X07AdaptiveZeros.FrontPairInitialSlack

/-!
The third coefficients of the two actual zero-front windows after the
first two phase-sixteen steps. The existing two-step pair theorem supplies
the gap, width, outer coefficient and first two coefficients at each front.
Only two new literal source coefficients and the resulting third emissions
are proved here. All carries belong to the same actual source word.
-/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Two additional coefficients of the established literal phase16 word. -/
theorem regular_front_third_source_columns (r : Nat) (hr : 20≤r) :
    regularColumns r 4=12 ∧ regularColumns r (r+3)=10 := by
  have hlen := phase16_length r (by omega)
  have hf (i : Nat) (hi : i<(phaseWord 16 r).length) :
      regularColumns r i=digitAt (phaseWord 16 r) i+
        digitAt (phaseWord 16 r) (2*r+9-i) := by
    unfold regularColumns
    rw [←columnSum_list _ i hi]
    simp only [Agent422BaseDigits.columnSum,Agent422BaseDigits.reflected,hlen]
    congr 2 <;> omega
  have hhigh : digitAt (phaseWord 16 r) (2*r+5)=6 := by
    simp only [phaseWord,sourceRow,Row.word,band]
    rw [digitAt_append_right [7,2,9,6,6,5,2] _ (2*r+5) (by
      simp only [List.length_cons,List.length_nil]
      omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_right (List.replicate (r-7) 0) _ (2*r+5-7) (by
      simp only [List.length_replicate]
      omega)]
    simp only [List.length_replicate]
    rw [digitAt_append_right [5,8,5,5,5,4,5,8,5] _ (2*r+5-7-(r-7)) (by
      simp only [List.length_cons,List.length_nil]
      omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_right (List.replicate (r-7) 0) _
        (2*r+5-7-(r-7)-9) (by
      simp only [List.length_replicate]
      omega)]
    simp only [List.length_replicate]
    rw [show 2*r+5-7-(r-7)-9-(r-7)=3 by omega]
    rfl
  have hmiddle (j : Nat) (hj : j<9) :
      digitAt (phaseWord 16 r) (r+j)=digitAt [5,8,5,5,5,4,5,8,5] j := by
    simp only [phaseWord,sourceRow,Row.word,band]
    rw [digitAt_append_right [7,2,9,6,6,5,2] _ (r+j) (by
      simp only [List.length_cons,List.length_nil]
      omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_right (List.replicate (r-7) 0) _ (r+j-7) (by
      simp only [List.length_replicate]
      omega)]
    simp only [List.length_replicate]
    rw [show r+j-7-(r-7)=j by omega]
    exact digitAt_append_left _ _ j (by
      simp only [List.length_cons,List.length_nil]
      omega)
  constructor
  · rw [hf 4 (by omega),show 2*r+9-4=2*r+5 by omega,hhigh]
    rfl
  · rw [hf (r+3) (by omega),hmiddle 3 (by decide),
      show 2*r+9-(r+3)=r+6 by omega,hmiddle 6 (by decide)]
    rfl

/-- The first normalization computes the third exterior coefficients
from fixed neighboring columns and their actual bounded carries. -/
theorem regular_first_front_third_values (r : Nat) (hr : 20≤r) :
    nextColumns (regularColumns r) (phaseWord 16 r).length 5=3 ∧
      nextColumns (regularColumns r) (phaseWord 16 r).length (r+2)=8 := by
  let q := regularColumns r
  let L := (phaseWord 16 r).length
  have ha : Admissible L q := regular_admissible r
  have hlen : L=2*r+10 := phase16_length r (by omega)
  obtain ⟨h4,hR3⟩ := regular_front_third_source_columns r hr
  obtain ⟨h5,hR2⟩ := regular_front_pair_carry_columns r hr
  obtain ⟨h6,hR1⟩ := regular_far_front_values r hr
  have hg : carry q L=0 := (regular_first_outer_transition r hr).2.1
  change q 4=12 at h4
  change q 5=11 at h5
  change q 6=8 at h6
  change q (r+1)=13 at hR1
  change q (r+2)=13 at hR2
  change q (r+3)=10 at hR3
  have hcl : carry q 5=1 := by
    have hb := carry_bounded q L ha.2.2.1 4 (by omega)
    have he := carry_pred q 5 (by decide)
    change carry q 5=(q 4+carry q 4)/10 at he
    rw [h4] at he
    omega
  have hcr : carry q (L-6)=0 := by
    have hb := carry_bounded q L ha.2.2.1 (L-6-1) (by omega)
    have he := right_entry_carry q L 6 ha (by omega)
    rw [h6] at he
    omega
  have hcRlow : carry q (r+2)=1 := by
    have hb := carry_bounded q L ha.2.2.1 (r+1) (by omega)
    have he := carry_pred q (r+2) (by omega)
    rw [show r+2-1=r+1 by omega,hR1] at he
    omega
  have hcRhigh : carry q (L-(r+3))=1 := by
    have hb := carry_bounded q L ha.2.2.1 (L-(r+3)-1) (by omega)
    have he := right_entry_carry q L (r+3) ha (by omega)
    rw [hR3] at he
    omega
  have hl := next_no_overflow q L 5 ha hg (by omega)
  rw [h5,hcl,show L-1-5=L-6 by omega,hcr] at hl
  have hh := next_no_overflow q L (r+2) ha hg (by omega)
  rw [hR2,hcRlow,show L-1-(r+2)=L-(r+3) by omega,hcRhigh] at hh
  exact ⟨hl,hh⟩

/-- Reuses the accepted two-step pair data to recover the unchanged first
gap and its existing two-column windows. Only the third emissions are new. -/
theorem regular_two_step_third_front_values (r : Nat) (hr : 20≤r) :
    (iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 6=11 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 (r+2)=15 := by
  let q := regularColumns r
  let L := (phaseWord 16 r).length
  let q1 := nextColumns q L
  have ha : Admissible L q := regular_admissible r
  have hlen : L=2*r+10 := phase16_length r (by omega)
  obtain ⟨_,hg0,houter⟩ := regular_first_outer_transition r hr
  change carry q L=0 at hg0
  change q1 0=17 at houter
  have hw1 : (iterPairs q L 1).1=L := by
    change nextWidth q L=L
    simp [nextWidth,hg0]
  have ha1 : Admissible L q1 := by
    have h := iterPairs_admissible q L 1 ha
    rw [hw1] at h
    exact h
  have hg1 : carry q1 L=1 := by
    have hb := carry_bounded q1 L ha1.2.2.1 (L-1) (by omega)
    have he := carry_top q1 L ha1
    rw [houter] at he
    omega
  have hgap2 := (regular_two_step_front_pair_data r hr).1
  change gapStep (iterPairs q L 1).2 (iterPairs q L 1).1
    (regularGap r 1)=(9,r) at hgap2
  rw [hw1] at hgap2
  change gapStep q1 L (regularGap r 1)=(9,r) at hgap2
  have hcoords : ((regularGap r 1).1+1,(regularGap r 1).2)=(9,r) := by
    simpa only [gapStep,hg1,Nat.one_ne_zero,if_false] using hgap2
  have hlo := congrArg (fun z : Nat×Nat => z.1) hcoords
  have hhi := congrArg (fun z : Nat×Nat => z.2) hcoords
  dsimp only at hlo hhi
  have hgap1 : regularGap r 1=(8,r) :=
    Prod.ext (by omega) hhi
  have hfirst := regular_actual_first_front_pair_state r hr
  change (q1 0,
    (q1 ((regularGap r 1).1-1),q1 ((regularGap r 1).1-2)),
    (q1 (regularGap r 1).2,q1 ((regularGap r 1).2+1)))=
      (17,(6,17),(11,7)) at hfirst
  rw [hgap1] at hfirst
  have h6 : q1 6=17 :=
    congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.1.2) hfirst
  have hR1 : q1 (r+1)=7 :=
    congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.2.2) hfirst
  obtain ⟨h5,hR2⟩ := regular_first_front_third_values r hr
  change q1 5=3 at h5
  change q1 (r+2)=8 at hR2
  have hcl : carry q1 6=0 := by
    have hb := carry_bounded q1 L ha1.2.2.1 5 (by omega)
    have he := carry_pred q1 6 (by decide)
    change carry q1 6=(q1 5+carry q1 5)/10 at he
    rw [h5] at he
    omega
  have hcr : carry q1 (L-6)=1 := by
    have hb := carry_bounded q1 L ha1.2.2.1 (L-6-1) (by omega)
    have he := right_entry_carry q1 L 6 ha1 (by omega)
    rw [h6] at he
    omega
  have hcRlow : carry q1 (r+2)=0 := by
    have hb := carry_bounded q1 L ha1.2.2.1 (r+1) (by omega)
    have he := carry_pred q1 (r+2) (by omega)
    rw [show r+2-1=r+1 by omega,hR1] at he
    omega
  have hcRhigh : carry q1 (L-(r+2))=0 := by
    have hb := carry_bounded q1 L ha1.2.2.1 (L-(r+2)-1) (by omega)
    have he := right_entry_carry q1 L (r+2) ha1 (by omega)
    rw [hR2] at he
    omega
  have hl := next_overflow_pos q1 L 6 ha1 hg1 (by decide) (by omega)
  rw [h6,hcl,h5,hcr] at hl
  have hh := next_overflow_pos q1 L (r+2) ha1 hg1 (by omega) (by omega)
  rw [hR2,hcRlow,show r+2-1=r+1 by omega,hR1,hcRhigh] at hh
  have hq2 : (iterPairs q L 2).2=nextColumns q1 L := by
    change nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1=nextColumns q1 L
    rw [hw1]
    rfl
  change (iterPairs q L 2).2 6=11 ∧ (iterPairs q L 2).2 (r+2)=15
  rw [hq2]
  exact ⟨hl,hh⟩

#print axioms regular_front_third_source_columns
#print axioms regular_first_front_third_values
#print axioms regular_two_step_third_front_values
end X07AdaptiveZeros
