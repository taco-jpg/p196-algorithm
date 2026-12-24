import P196.X07AdaptiveZeros.PhasePotential
import P196.X07AdaptiveZeros.Front

/-! The actual phase16 second pair coefficient fixes its incoming outer
carry. This extra physical datum is absent from the three-coordinate
independent-input relaxation. The existing literal phase table is reused. -/
namespace X07AdaptiveZeros
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open DecimalDigits FoldedDecimal RunAncestry

theorem regular_second_column (r : Nat) (hr : 20≤r) :
    regularColumns r 1=10 := by
  have hlen := phase16_length r (by omega)
  have hhigh : digitAt (phaseWord 16 r) (2*r+8)=8 := by
    simp only [phaseWord,sourceRow,Row.word,band]
    rw [digitAt_append_right [7,2,9,6,6,5,2] _ (2*r+8) (by
      simp only [List.length_cons,List.length_nil,List.length_replicate]
      omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_right (List.replicate (r-7) 0) _ (2*r+8-7) (by
      simp only [List.length_cons,List.length_nil,List.length_replicate]
      omega)]
    simp only [List.length_replicate]
    rw [digitAt_append_right [5,8,5,5,5,4,5,8,5] _ (2*r+8-7-(r-7)) (by
      simp only [List.length_cons,List.length_nil,List.length_replicate]
      omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_right (List.replicate (r-7) 0) _
        (2*r+8-7-(r-7)-9) (by
      simp only [List.length_cons,List.length_nil,List.length_replicate]
      omega)]
    simp only [List.length_replicate]
    rw [show 2*r+8-7-(r-7)-9-(r-7)=6 by omega]
    rfl
  unfold regularColumns
  rw [←columnSum_list (phaseWord 16 r) 1 (by omega)]
  change digitAt (phaseWord 16 r) 1+
    digitAt (phaseWord 16 r) ((phaseWord 16 r).length-1-1)=10
  rw [hlen,show 2*r+10-1-1=2*r+8 by omega,hhigh]
  rfl

/-- All carries are computed from the actual complete phase16 word. -/
theorem regular_first_outer_transition (r : Nat) (hr : 20≤r) :
    carry (regularColumns r) ((phaseWord 16 r).length-1)=1 ∧
    carry (regularColumns r) (phaseWord 16 r).length=0 ∧
    nextColumns (regularColumns r) (phaseWord 16 r).length 0=17 := by
  let q := regularColumns r
  let L := (phaseWord 16 r).length
  have ha : Admissible L q := regular_admissible r
  have hlen : L=2*r+10 := phase16_length r (by omega)
  have h0 : q 0=8 := (regular_front_values r hr).1
  have h1 : q 1=10 := regular_second_column r hr
  have hb := carry_bounded q L ha.2.2.1 (L-1-1) (by omega)
  have he := right_entry_carry q L 1 ha (by omega)
  have hcarry : carry q (L-1)=1 := by rw [h1] at he; omega
  have hf := right_entry_carry q L 0 ha ha.1
  simp only [Nat.sub_zero,h0,hcarry] at hf
  have hg : carry q L=0 := hf
  have hn := next_no_overflow q L 0 ha hg ha.1
  simp only [Nat.sub_zero,h0,hcarry,carry,Nat.add_zero] at hn
  exact ⟨hcarry,hg,hn⟩

#print axioms regular_second_column
#print axioms regular_first_outer_transition
end X07AdaptiveZeros
