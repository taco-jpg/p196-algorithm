import P196.X07AdaptiveZeros.FrontPairBothReachable
import P196.X07AdaptiveZeros.FrontPairInitial
import P196.X07AdaptiveZeros.InitialCarry
import P196.X07AdaptiveZeros.FrontPairActual

/-! The first shared outer carry and both deeper front carries are fixed
by the actual phase-sixteen word. The resulting exact first transition is
retained in an eight-edge entry to the two-front critical cycle. Only this
first transition is identified with the actual word; subsequent ports
belong to the same existing finite relaxation. -/

namespace X07AdaptiveZeros
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open DecimalDigits FoldedDecimal RunAncestry

/-- The two earlier coefficients that force the deeper carry ports. -/
theorem regular_front_pair_carry_columns (r : Nat) (hr : 20≤r) :
    regularColumns r 5=11 ∧ regularColumns r (r+2)=13 := by
  have hlen := phase16_length r (by omega)
  have hf (i : Nat) (hi : i<(phaseWord 16 r).length) :
      regularColumns r i=digitAt (phaseWord 16 r) i+
        digitAt (phaseWord 16 r) (2*r+9-i) := by
    unfold regularColumns
    rw [←columnSum_list _ i hi]
    simp only [Agent422BaseDigits.columnSum,Agent422BaseDigits.reflected,hlen]
    congr 2 <;> omega
  have hhigh : digitAt (phaseWord 16 r) (2*r+4)=6 := by
    simp only [phaseWord,sourceRow,Row.word,band]
    rw [digitAt_append_right [7,2,9,6,6,5,2] _ (2*r+4) (by
      simp only [List.length_cons,List.length_nil,List.length_replicate]
      omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_right (List.replicate (r-7) 0) _ (2*r+4-7) (by
      simp only [List.length_replicate]
      omega)]
    simp only [List.length_replicate]
    rw [digitAt_append_right [5,8,5,5,5,4,5,8,5] _ (2*r+4-7-(r-7)) (by
      simp only [List.length_cons,List.length_nil]
      omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_right (List.replicate (r-7) 0) _
        (2*r+4-7-(r-7)-9) (by
      simp only [List.length_replicate]
      omega)]
    simp only [List.length_replicate]
    rw [show 2*r+4-7-(r-7)-9-(r-7)=2 by omega]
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
  · rw [hf 5 (by omega),show 2*r+9-5=2*r+4 by omega,hhigh]
    rfl
  · rw [hf (r+2) (by omega),hmiddle 2 (by decide),
      show 2*r+9-(r+2)=r+7 by omega,hmiddle 7 (by decide)]
    rfl

/-- Each input is a carry of the same complete phase-sixteen word. -/
theorem regular_first_front_pair_ports (r : Nat) (hr : 20≤r) :
    carry (regularColumns r) ((phaseWord 16 r).length-1)=1 ∧
    carry (regularColumns r) 6=1 ∧
    carry (regularColumns r) ((phaseWord 16 r).length-r-2)=1 := by
  let q := regularColumns r
  let L := (phaseWord 16 r).length
  have ha : Admissible L q := regular_admissible r
  have hlen : L=2*r+10 := phase16_length r (by omega)
  obtain ⟨h5,h2⟩ := regular_front_pair_carry_columns r hr
  change q 5=11 at h5
  change q (r+2)=13 at h2
  refine ⟨(regular_first_outer_transition r hr).1,?_,?_⟩
  · have hb := carry_bounded q L ha.2.2.1 5 (by omega)
    have he := carry_pred q 6 (by decide)
    change carry q 6=(q 5+carry q 5)/10 at he
    rw [h5] at he
    change carry q 6=1
    omega
  · have hb := carry_bounded q L ha.2.2.1 (L-(r+2)-1) (by omega)
    have he := right_entry_carry q L (r+2) ha (by omega)
    rw [h2] at he
    have hh : carry q (L-(r+2))=1 := by omega
    change carry q (L-r-2)=1
    simpa only [show L-(r+2)=L-r-2 by omega] using hh

/-- The one retained initial transition is also an identity for the
actual normalized paired columns, with both front windows relocated by
the established gap update. -/
theorem regular_actual_first_front_pair_state (r : Nat) (hr : 20≤r) :
    let q := regularColumns r
    let L := (phaseWord 16 r).length
    let p := gapStep q L (8,r)
    (nextColumns q L 0,
      (nextColumns q L (p.1-1),nextColumns q L (p.1-2)),
      (nextColumns q L p.2,nextColumns q L (p.2+1))) =
        (17,(6,17),(11,7)) := by
  let q := regularColumns r
  let L := (phaseWord 16 r).length
  have ha : Admissible L q := regular_admissible r
  have hlen : L=2*r+10 := phase16_length r (by omega)
  have hz : PaperBandBudgets.Band q 8 r 0 := by
    intro i hi hir
    exact phase16_zero_columns r i hr hi hir
  obtain ⟨h0,h7,hR⟩ := regular_front_values r hr
  obtain ⟨h6,hR1⟩ := regular_far_front_values r hr
  obtain ⟨_,hcl,hcr⟩ := regular_first_front_pair_ports r hr
  obtain ⟨_,hg,houter⟩ := regular_first_outer_transition r hr
  change q 7=3 at h7
  change q r=5 at hR
  change q 6=8 at h6
  change q (r+1)=13 at hR1
  change carry q 6=1 at hcl
  change carry q (L-r-2)=1 at hcr
  change carry q L=0 at hg
  change nextColumns q L 0=17 at houter
  have hl := left_front_pair_transition q L 8 r ha (by decide) (by omega) (by omega) hz
  have hh := right_front_pair_transition q L 8 r ha (by decide) (by omega) (by omega) hz
  change (nextColumns q L ((gapStep q L (8,r)).1-1),
    nextColumns q L ((gapStep q L (8,r)).1-2)) =
      frontPairStep (carry q L) (q 7) (q 6) (carry q 6) at hl
  rw [hg,h7,h6,hcl] at hl
  rw [hg,hR,hR1,hcr] at hh
  change (nextColumns q L ((gapStep q L (8,r)).1-1),
    nextColumns q L ((gapStep q L (8,r)).1-2))=(6,17) at hl
  change (nextColumns q L (gapStep q L (8,r)).2,
    nextColumns q L ((gapStep q L (8,r)).2+1))=(11,7) at hh
  change (nextColumns q L 0,
    (nextColumns q L ((gapStep q L (8,r)).1-1),
      nextColumns q L ((gapStep q L (8,r)).1-2)),
    (nextColumns q L (gapStep q L (8,r)).2,
      nextColumns q L ((gapStep q L (8,r)).2+1)))=(17,(6,17),(11,7))
  rw [houter,hl,hh]

namespace FrontPairBothReachable

def actualEntryStates : List State :=
  [(8,(3,8),(5,13)),(17,(6,17),(11,7)),(8,(6,14),(2,9)),
   (17,(13,8),(4,18)),(8,(4,12),(4,13)),(16,(9,4),(9,6)),
   (7,(9,13),(9,15)),(14,(1,9),(1,9)),(5,(1,11),(1,11))]

def actualEntryInputs : List Input :=
  [(1,1,1),(0,0,0),(1,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,1)]

def actualEntryGrowths : List Nat := [0,1,0,1,0,1,0,1]
def actualEntryErosions : List Nat := [0,1,0,1,0,1,2,1]
def actualEntryStateAt (i : Nat) : State := actualEntryStates.getD i initial
def actualEntryInputAt (i : Nat) : Input := actualEntryInputs.getD i (0,0,0)

theorem actual_entry_domains : ∀ i : Fin 9,
    valid (actualEntryStateAt i.val)=true := by decide

theorem actual_entry_edges : ∀ i : Fin 8,
    let s := actualEntryStateAt i.val
    let u := actualEntryInputAt i.val
    step s u=actualEntryStateAt (i.val+1) ∧
      growth s u=actualEntryGrowths.getD i.val 0 ∧
      erosion s u=actualEntryErosions.getD i.val 0 := by decide

/-- All three initial inputs in the path are the actual phase16 carries. -/
theorem actual_entry_first_ports (r : Nat) (hr : 20≤r) :
    (actualEntryInputAt 0).1.val=
        carry (regularColumns r) ((phaseWord 16 r).length-1) ∧
    (actualEntryInputAt 0).2.1.val=carry (regularColumns r) 6 ∧
    (actualEntryInputAt 0).2.2.val=
        carry (regularColumns r) ((phaseWord 16 r).length-r-2) := by
  obtain ⟨ho,hl,hright⟩ := regular_first_front_pair_ports r hr
  rw [ho,hl,hright]
  decide

theorem actual_prefix_reaches_diagonal_critical :
    run initial actualEntryInputs=diagonal (FrontPairOptimal.stateAt 10) := by decide

theorem actual_entry_totals :
    actualEntryInputs.length=8 ∧ actualEntryStates.length=9 ∧
      growthCount initial actualEntryInputs=4 ∧
      erosionCount initial actualEntryInputs=6 ∧
      validTrace initial actualEntryInputs=true := by decide

end FrontPairBothReachable

#print axioms regular_front_pair_carry_columns
#print axioms regular_first_front_pair_ports
#print axioms regular_actual_first_front_pair_state
#print axioms FrontPairBothReachable.actual_entry_domains
#print axioms FrontPairBothReachable.actual_entry_edges
#print axioms FrontPairBothReachable.actual_entry_first_ports
#print axioms FrontPairBothReachable.actual_prefix_reaches_diagonal_critical
#print axioms FrontPairBothReachable.actual_entry_totals
end X07AdaptiveZeros
