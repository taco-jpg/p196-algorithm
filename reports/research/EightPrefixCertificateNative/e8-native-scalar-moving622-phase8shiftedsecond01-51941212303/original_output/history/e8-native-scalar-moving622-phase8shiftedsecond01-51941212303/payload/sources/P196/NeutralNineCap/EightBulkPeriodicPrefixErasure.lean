import P196.NeutralNineCap.EightBulkPrefixReturn

/-! Exact erasure of one displayed prefix coefficient from a whole periodic
walk. The same source row supplies its last coefficient and reverse inlet.
The accepted single-edge erasure is reused without reproving normalization.
No finite graph census or head-rigidity result is asserted here. -/
namespace NeutralNineCap.EightBulkPeriodicPrefixErasure

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open NeutralNineCap.EightBulkPrefixReturn

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

def erasedRows (P : Nat → List Nat) (t : Nat) : List Nat :=
  (P t).dropLast

def erasedInlet (P : Nat → List Nat) (b : Nat → Nat) (t : Nat) : Nat :=
  ((P t).getLast?.getD 0+b t)/10

private theorem append_last (L : List Nat) (hL : L ≠ []) :
    L.dropLast++[L.getLast?.getD 0]=L := by
  simpa only [List.getLast?_eq_getLast hL,Option.getD_some] using
    List.dropLast_concat_getLast hL

/-- Erasing one displayed coefficient preserves the entire original period.
Every erased inlet is the quotient of that same row's last coefficient
plus its original inlet. No independently chosen carry is introduced. -/
theorem periodic_prefix_erasure (depth k : Nat)
    (P : Nat → List Nat) (b : Nat → Nat)
    (hw : PeriodicPrefixWalk (depth+1) k P b) :
    PeriodicPrefixWalk depth k (erasedRows P) (erasedInlet P b) := by
  have hn (t : Nat) : P t ≠ [] := by
    intro he
    have hl := (hw.1 t).1
    rw [he] at hl
    simp only [List.length_nil] at hl
    omega
  have hl (t : Nat) : (erasedRows P t).length=depth := by
    simp only [erasedRows,List.length_dropLast,(hw.1 t).1,Nat.add_sub_cancel]
  have hz (t : Nat) : (P t).getLast?.getD 0≤18 := by
    simpa only [List.getLast?_eq_getLast (hn t),Option.getD_some] using
      (hw.1 t).2.1 _ (List.getLast_mem (hn t))
  refine ⟨?_,?_,?_⟩
  · intro t
    refine ⟨hl t,?_,?_⟩
    · intro x hx
      exact (hw.1 t).2.1 x ((List.dropLast_subset (P t)) hx)
    · have hb := (hw.1 t).2.2
      have hlast := hz t
      dsimp only [erasedInlet]
      omega
  · intro t
    have he := hw.2.1 t
    have hsource := append_last (P t) (hn t)
    have htarget := append_last (P (t+1)) (hn (t+1))
    rw [← hsource,← htarget] at he
    exact EightBulkPrefixLift.erase_last_cell
      (EightBulkTwoColumnGraph.clock t) (erasedRows P t) (erasedRows P (t+1))
      ((P t).getLast?.getD 0) ((P (t+1)).getLast?.getD 0) (b t)
      (by rw [hl t,hl (t+1)]) he
  · intro t
    have hp := hw.2.2 t
    constructor
    · simp only [erasedRows,hp.1]
    · simp only [erasedInlet,hp.1,hp.2]

#print axioms periodic_prefix_erasure
end NeutralNineCap.EightBulkPeriodicPrefixErasure
