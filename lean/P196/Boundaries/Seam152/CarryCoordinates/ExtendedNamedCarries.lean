import P196.Boundaries.Seam152.CarryCoordinates.NamedCarries
import P196.Boundaries.Seam152.CarryCoordinates.EvenLowCarries

/-! Append-only completion of the verified54-name prefix by the eight
separately proved even successor carries. All earlier source proofs remain intact. -/
namespace N152CarryCoordinates

open MovingWall N152Audit

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def additionalEvenCarryRows : List CarryRow :=
  exportedEvenLowRows.map (fun r => ⟨false,r.1,r.2.1,r.2.2⟩)

def registeredCarryRows62 : List CarryRow := registeredCarryRows ++ additionalEvenCarryRows

def exportedEvenCarryNameValues : List (String × Nat) :=
  [("a_23_43",0), ("a_31_44",0), ("a_61_48",0), ("a_69_49",0),
   ("a_99_53",0), ("a_107_54",0), ("a_137_58",0), ("a_145_59",0)]

def exportedCarryNameValues62 : List (String × Nat) :=
  exportedCarryNameValues ++ exportedEvenCarryNameValues

theorem exported_even_carry_names_eq :
    exportedEvenCarryNameValues = additionalEvenCarryRows.map (fun r => (carryName r,r.value)) := by
  decide +kernel

theorem exported_62_carry_names_eq :
    exportedCarryNameValues62 = registeredCarryRows62.map (fun r => (carryName r,r.value)) := by
  simp only [exportedCarryNameValues62, registeredCarryRows62, List.map_append,
    ← exported_carry_names_eq, ← exported_even_carry_names_eq]

theorem first152_carry_rows62 (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (r : CarryRow) (hr : r ∈ registeredCarryRows62) : physicalCarry Q r = r.value := by
  rcases List.mem_append.mp hr with h | h
  · exact first152_carry_rows Q hQ hE r h
  · obtain ⟨p,hp,he⟩ := List.mem_map.mp h
    rw [← he]
    exact first152_even_low Q hQ hE p.1 p.2.1 p.2.2 hp

theorem first152_named_carry62 (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (name : String) (v : Nat) (hm : (name,v) ∈ exportedCarryNameValues62) :
    ∃ r ∈ registeredCarryRows62, carryName r = name ∧ physicalCarry Q r = v := by
  rw [exported_62_carry_names_eq] at hm
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  have hn : carryName r = name := congrArg Prod.fst he
  have hv : r.value = v := congrArg Prod.snd he
  exact ⟨r,hr,hn,(first152_carry_rows62 Q hQ hE r hr).trans hv⟩

theorem exported_62_carry_shape :
    exportedCarryNameValues62.length = 62 ∧
      (exportedCarryNameValues62.map Prod.fst).Nodup := by
  decide +kernel

theorem registered_62_carry_bounds (r : CarryRow) (hr : r ∈ registeredCarryRows62) :
    r.phase < 152 ∧ 0 < r.column ∧ r.column < 65 ∧ r.value ≤ 1 := by
  rcases List.mem_append.mp hr with h | h
  · exact registered_carry_row_bounds r h
  · have hc : additionalEvenCarryRows.all (fun r => decide
        (r.phase < 152 ∧ 0 < r.column ∧ r.column < 65 ∧ r.value ≤ 1)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hc r h)

#print axioms exported_even_carry_names_eq
#print axioms exported_62_carry_names_eq
#print axioms first152_carry_rows62
#print axioms first152_named_carry62
#print axioms exported_62_carry_shape
#print axioms registered_62_carry_bounds
end N152CarryCoordinates
