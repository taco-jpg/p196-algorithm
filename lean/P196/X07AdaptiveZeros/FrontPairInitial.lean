import P196.X07AdaptiveZeros.PhasePotential

/-! The two farther boundary coefficients in the established phase16
word. The phase table and its actual canonical interpretation are reused. -/
namespace X07AdaptiveZeros
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

theorem regular_far_front_values (r : Nat) (hr : 20≤r) :
    regularColumns r 6=8 ∧ regularColumns r (r+1)=13 := by
  have hlen := phase16_length r (by omega)
  have hf (i : Nat) (hi : i<(phaseWord 16 r).length) :
      regularColumns r i=digitAt (phaseWord 16 r) i+
        digitAt (phaseWord 16 r) (2*r+9-i) := by
    unfold regularColumns
    rw [←columnSum_list _ i hi]
    simp only [Agent422BaseDigits.columnSum,Agent422BaseDigits.reflected,hlen]
    congr 2 <;> omega
  have hhigh : digitAt (phaseWord 16 r) (2*r+3)=6 := by
    simp only [phaseWord,sourceRow,Row.word,band]
    rw [digitAt_append_right [7,2,9,6,6,5,2] _ (2*r+3) (by
      simp only [List.length_cons,List.length_nil,List.length_replicate]
      omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_right (List.replicate (r-7) 0) _ (2*r+3-7) (by
      simp only [List.length_replicate]
      omega)]
    simp only [List.length_replicate]
    rw [digitAt_append_right [5,8,5,5,5,4,5,8,5] _ (2*r+3-7-(r-7)) (by
      simp only [List.length_cons,List.length_nil]
      omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_right (List.replicate (r-7) 0) _
        (2*r+3-7-(r-7)-9) (by
      simp only [List.length_replicate]
      omega)]
    simp only [List.length_replicate]
    rw [show 2*r+3-7-(r-7)-9-(r-7)=1 by omega]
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
  · rw [hf 6 (by omega),show 2*r+9-6=2*r+3 by omega,hhigh]
    rfl
  · rw [hf (r+1) (by omega),hmiddle 1 (by decide),
      show 2*r+9-(r+1)=r+8 by omega,hmiddle 8 (by decide)]
    rfl

#print axioms regular_far_front_values
end X07AdaptiveZeros
