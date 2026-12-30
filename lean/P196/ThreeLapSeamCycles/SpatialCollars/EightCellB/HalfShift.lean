import P196.ThreeLapSeamCycles.SpatialCollars.EightCellB.Core

/-! Exact 114-time / four-cell covariance of the existing literal table.
Only the finite literal table identity is new: it is checked in one list
traversal. No cap-row temporal period or physical-frame identity is assumed.
-/
namespace N228SpatialEightB

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private def rotateFour (w : List Nat) : List Nat :=
  [w.getD 4 0,w.getD 5 0,w.getD 6 0,w.getD 7 0,
   w.getD 0 0,w.getD 1 0,w.getD 2 0,w.getD 3 0]

private def halfWords : List (List Nat) := phaseWords.take 114

private theorem halfWords_length : halfWords.length=114 := by
  change min 114 phaseWords.length=114
  rw [phaseWords_length]
  decide

private theorem table_halves :
    phaseWords=halfWords++halfWords.map rotateFour := by
  decide +kernel

private theorem rotateFour_getD (w : List Nat) (j : Nat) (hj : j<8) :
    (rotateFour w).getD j 0=w.getD ((j+4)%8) 0 := by
  have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem row_first (i : Nat) (hi : i<114) :
    phaseWords.getD i []=halfWords.getD i [] := by
  have h : i<halfWords.length := by simpa only [halfWords_length] using hi
  rw [table_halves]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

private theorem row_second (i : Nat) (hi : i<114) :
    phaseWords.getD (i+114) []=rotateFour (halfWords.getD i []) := by
  have h : halfWords.length≤i+114 := by rw [halfWords_length]; omega
  have hlt : i<halfWords.length := by simpa only [halfWords_length] using hi
  rw [table_halves]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right h,
    halfWords_length,Nat.add_sub_cancel_right,List.getElem?_map,
    List.getElem?_eq_getElem hlt,Option.map_some,Option.getD_some]
  rfl

/-- The original table advances by four spatial cells after114 actual
steps. This is a relation between two different phase rows, not equality
of independently quantified cap words. -/
theorem cell_time114 (t j : Nat) : cell (t+114) j=cell t (j+4) := by
  have ht : t%228<228 := Nat.mod_lt _ (by decide)
  have hj : j%8<8 := Nat.mod_lt _ (by decide)
  by_cases h : t%228<114
  · have hm : (t+114)%228=t%228+114 := by omega
    have hjm : (j%8+4)%8=(j+4)%8 := by omega
    unfold cell
    rw [hm,row_second (t%228) h,rotateFour_getD _ _ hj,
      row_first (t%228) h,hjm]
  · let i := t%228-114
    have hi : i<114 := by dsimp [i]; omega
    have hm : (t+114)%228=i := by dsimp [i]; omega
    have hs : t%228=i+114 := by dsimp [i]; omega
    have hj' : (j+4)%8<8 := Nat.mod_lt _ (by decide)
    have hjm : ((j+4)%8+4)%8=j%8 := by omega
    unfold cell
    rw [hm,hs,row_first i hi,row_second i hi,
      rotateFour_getD _ _ hj',hjm]

theorem word_time114 (t s : Nat) : word (t+114) s=word t (s+4) := by
  simp only [word,cell_time114]

theorem cell_mod228 (t j : Nat) : cell (t%228) j=cell t j := by
  simp only [cell,Nat.mod_mod]

theorem cell_mod8 (t j : Nat) : cell t (j%8)=cell t j := by
  simp only [cell,Nat.mod_mod]

theorem word_mod8 (t s : Nat) : word t (s%8)=word t s := by
  have hs (k : Nat) : (s%8+k)%8=(s+k)%8 := by omega
  simp only [word,cell,Nat.mod_mod,hs]

#print axioms cell_time114
#print axioms word_time114
#print axioms word_mod8
end N228SpatialEightB
