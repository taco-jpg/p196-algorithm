import P196.X07AdaptiveZeros.OuterTwoActual

/-! Exact next inverse-prefix constraints for the exceptional fifth row.
The executable inverse and its actual projection are reused. The final
finite path is only a prefix-relaxation witness, never an ordinary orbit. -/
namespace X07AdaptiveZeros.ExceptionalHigherPrefix
open DecimalDigits FoldedDecimal SevenColumnProjection
set_option Elab.async false

theorem predecessors_ten_fourteen :
    SevenColumn.prefixPredecessors [10,14]=[[5,7]] := by
  decide +kernel

theorem predecessors_five_seven :
    SevenColumn.prefixPredecessors [5,7]=[[2,13],[14,2],[14,11]] := by
  decide +kernel

theorem predecessors_ten_fourteen_nine :
    SevenColumn.prefixPredecessors [10,14,9]=[[5,7,4]] := by
  decide +kernel

theorem predecessors_five_seven_four :
    SevenColumn.prefixPredecessors [5,7,4]=
      [[2,13,11],[14,2,2],[14,2,11],[14,11,2],[14,11,11]] := by
  decide +kernel

/-- The sixth row's nongrowth and both inward carry ports are physical. -/
theorem actual_sixth_boundary (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2≤L)
    (hzero : nextColumns q L 0=10) (hone : nextColumns q L 1=14) :
    q 0=5 ∧ q 1=7 ∧ carry q L=0 ∧
      carry q 2=0 ∧ carry q (L-2)=0 := by
  have hp := actual_mem_prefixPredecessors q L 2 ha (by decide) hL
  change [q 0,q 1]∈SevenColumn.prefixPredecessors
    [nextColumns q L 0,nextColumns q L 1] at hp
  rw [hzero,hone,predecessors_ten_fourteen] at hp
  have hprefix : q 0=5 ∧ q 1=7 := by simpa using hp
  obtain ⟨hmap,hcarry⟩ := outer_two_actual_transition q L ha hL
  rw [hprefix.1,hprefix.2,hzero,hone] at hmap
  have hsecond := congrArg Prod.snd hmap
  have he := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hinner : (7+carry q (L-2))/10=0 := by omega
  have hhigh : carry q (L-2)=0 := by
    simp [outerTwoNext,outerTwoCarry,hinner] at hsecond
    omega
  have hlow : carry q 2=0 := by
    change (q 1+(q 0+0)/10)/10=0
    rw [hprefix.1,hprefix.2]
  have hg : carry q L=0 := by
    have h := hcarry.symm
    rw [hprefix.1,hprefix.2,hhigh] at h
    exact h
  exact ⟨hprefix.1,hprefix.2,hg,hlow,hhigh⟩

theorem actual_sixth_three_prefix (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3≤L)
    (h : wordPrefix (nextColumns q L) 3=[10,14,9]) :
    wordPrefix q 3=[5,7,4] := by
  have hp := actual_mem_prefixPredecessors q L 3 ha (by decide) hL
  rw [h,predecessors_ten_fourteen_nine] at hp
  simpa using hp

theorem actual_seventh_three_prefix (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3≤L)
    (h : wordPrefix (nextColumns q L) 3=[5,7,4]) :
    wordPrefix q 3∈[[2,13,11],[14,2,2],[14,2,11],[14,11,2],[14,11,11]] := by
  have hp := actual_mem_prefixPredecessors q L 3 ha (by decide) hL
  rwa [h,predecessors_five_seven_four] at hp

/-- A failed three-prefix exclusion: every edge belongs to the EXISTING
inverse relation. Interior carries remain relaxed; no complete-word lift. -/
def relaxedPath : List (List Nat) := [[8,10,10],
  [17,1,2],
  [8,9,3],
  [16,18,6],
  [7,16,15],
  [15,13,12],
  [6,10,7],
  [13,0,15],
  [4,4,6],
  [8,8,13],
  [16,17,6],
  [7,15,14],
  [15,11,9],
  [6,8,1],
  [12,16,3],
  [3,10,10],
  [7,1,1],
  [14,2,2],
  [5,7,4],
  [10,14,9]]

theorem relaxed_phase16_path :
    relaxedPath.headD []=[8,10,10] ∧
    relaxedPath.getD 19 []=[10,14,9] ∧
    ∀ i : Fin 19, relaxedPath.getD i.val []∈
      SevenColumn.prefixPredecessors (relaxedPath.getD (i.val+1) []) := by
  decide +kernel

#print axioms predecessors_ten_fourteen
#print axioms predecessors_five_seven
#print axioms predecessors_ten_fourteen_nine
#print axioms predecessors_five_seven_four
#print axioms actual_sixth_boundary
#print axioms actual_sixth_three_prefix
#print axioms actual_seventh_three_prefix
#print axioms relaxed_phase16_path
end X07AdaptiveZeros.ExceptionalHigherPrefix

