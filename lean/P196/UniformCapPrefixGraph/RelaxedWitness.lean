import P196.UniformCapPrefixGraph.Data
import Init.Data.List.Nat.Range
import Init.Data.List.Lemmas

/-! An exact closed loop in the TWO-COEFFICIENT RELAXATION only.
The independent omitted-suffix carries have no asserted physical realization.
This refutes bulk-head forcing from PrefixOrbit alone, not from full acceptance. -/
namespace N76UniformCapPrefixGraph
namespace Six.RelaxedWitness
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def rows : Array (Nat × Nat × Nat × Nat) := #[
  (0,0,0,0),
  (2,0,0,0),
  (4,0,0,0),
  (12,4,0,0),
  (5,9,0,1),
  (10,15,0,0),
  (2,11,0,0),
  (4,4,2,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,0,0),
  (8,8,0,0),
  (16,16,11,1),
  (14,4,0,0),
  (10,9,0,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,4,0),
  (10,9,0,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,2,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,0,0),
  (8,8,0,0),
  (16,16,11,1),
  (14,4,0,0),
  (10,9,0,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,9,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,0,0),
  (8,8,4,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,0,0),
  (8,8,0,0),
  (16,16,11,1),
  (14,4,0,0),
  (10,9,0,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,9,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,2,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,0,0),
  (8,8,3,0),
  (16,11,0,1),
  (14,4,0,0),
  (10,9,0,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,4,0),
  (10,9,0,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,9,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,2,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,0,0),
  (8,8,0,0),
  (16,16,11,1),
  (14,4,0,0),
  (10,9,0,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,4,0),
  (10,9,0,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,2,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,0,0),
  (8,8,0,0),
  (16,16,11,1),
  (14,4,0,0),
  (10,9,0,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,9,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,0,0),
  (8,8,4,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,0,0),
  (8,8,0,0),
  (16,16,11,1),
  (14,4,0,0),
  (10,9,0,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,9,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,2,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,0,0),
  (10,10,0,1),
  (2,2,0,0),
  (4,4,0,0),
  (8,8,3,0),
  (16,11,0,1),
  (14,4,0,0),
  (10,9,0,1),
  (2,0,0,0),
  (4,2,0,0),
  (8,4,0,0),
  (16,12,0,0),
  (14,5,6,0),
  (10,11,0,1),
  (2,4,0,0),
  (4,6,0,0),
  (8,12,0,0),
  (16,11,0,1),
  (14,4,0,0),
  (10,9,9,1)
]

def row (t : Fin 228) : Nat × Nat × Nat × Nat := rows.getD t.val (0,0,0,0)
def A (t : Fin 228) : Fin 19 := ⟨(row t).1%19,Nat.mod_lt _ (by decide)⟩
def B (t : Fin 228) : Fin 19 := ⟨(row t).2.1%19,Nat.mod_lt _ (by decide)⟩
def E (t : Fin 228) : Fin 19 := ⟨(row t).2.2.1%19,Nat.mod_lt _ (by decide)⟩
def Beta (t : Fin 228) : Fin 2 := ⟨(row t).2.2.2%2,Nat.mod_lt _ (by decide)⟩

private def Point (t : Fin 228) : Prop :=
    (moving t=false → (E t).val=0) ∧
    localStep (high t) (moving t) (value ⟨0,by decide⟩ t)
      (A t) (B t) (E t) (Beta t)=
        some ((A (cycNext 228 (by decide) t)).val,
          (B (cycNext 228 (by decide) t)).val)

private instance (t : Fin 228) : Decidable (Point t) := by
  unfold Point
  infer_instance

private def checkB : Bool := (List.range 228).all fun n =>
  decide (Point ⟨n%228,Nat.mod_lt _ (by decide)⟩)

private theorem checked_bool : checkB=true := by
  decide +kernel

theorem checked_trace : ∀ t : Fin 228,
    (moving t=false → (E t).val=0) ∧
    localStep (high t) (moving t) (value ⟨0,by decide⟩ t)
      (A t) (B t) (E t) (Beta t)=
        some ((A (cycNext 228 (by decide) t)).val,
          (B (cycNext 228 (by decide) t)).val) := by
  intro t
  have hb := checked_bool
  unfold checkB at hb
  have hx := List.all_eq_true.mp hb t.val (List.mem_range.mpr t.isLt)
  have hp : Point ⟨t.val%228,Nat.mod_lt _ (by decide)⟩ := of_decide_eq_true hx
  have he : (⟨t.val%228,Nat.mod_lt _ (by decide)⟩ : Fin 228)=t := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt t.isLt
  rw [he] at hp
  exact hp

/-- All228 exact relaxed edges, including227-to0. -/
theorem closed_trace : PrefixOrbit 228 (by decide) high moving
    (value ⟨0,by decide⟩) A B := by
  intro t
  have hc := checked_trace t
  refine ⟨E t,Beta t,?_,?_,hc.1,hc.2⟩
  · have hb := (E t).isLt
    omega
  · have hb := (Beta t).isLt
    omega

theorem nonbulk_head :
    (A ⟨0,by decide⟩).val≠value ⟨0,by decide⟩ ⟨0,by decide⟩ := by
  decide +kernel

/-- A proof using only this two-cell graph cannot force every head to equal
the bulk. Complete omitted-suffix compatibility is still required. -/
theorem bulk_head_forcing_false :
    ¬ (∀ a b : Fin 228 → Fin 19,
      PrefixOrbit 228 (by decide) high moving (value ⟨0,by decide⟩) a b →
      ∀ t, (a t).val=value ⟨0,by decide⟩ t) := by
  intro h
  exact nonbulk_head (h A B closed_trace ⟨0,by decide⟩)

#print axioms checked_trace
#print axioms closed_trace
#print axioms nonbulk_head
#print axioms bulk_head_forcing_false
end Six.RelaxedWitness
end N76UniformCapPrefixGraph
