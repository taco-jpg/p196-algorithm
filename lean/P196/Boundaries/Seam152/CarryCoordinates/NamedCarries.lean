import P196.Boundaries.Seam152.CarryCoordinates.HighCarries
import P196.Boundaries.Seam152.CarryCoordinates.OddLowCarries

/-! Literal names for actual normalized carries in the original/enriched N152
coordinate convention. No arbitrary numerical valuation is identified with
these physical readings. The name table itself is checked by the kernel. -/
namespace N152CarryCoordinates

open MovingWall N152Audit

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

structure CarryRow where
  high : Bool
  phase : Nat
  column : Nat
  value : Nat
  deriving DecidableEq, Repr

def carryName (r : CarryRow) : String :=
  (if r.high then "b_" else "a_") ++ toString r.phase ++ "_" ++ toString r.column

def physicalCarry (Q : Nat → List Nat) (r : CarryRow) : Nat :=
  if r.high then highAt Q r.phase r.column else lowAt Q r.phase r.column

def registeredCarryRows : List CarryRow :=
  exportedHighFixedRows.map (fun r => ⟨true,r.1,r.2.1,r.2.2⟩) ++
    exportedOddLowRows.map (fun r => ⟨false,r.1,r.2.1,r.2.2⟩)

theorem first152_carry_rows (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (r : CarryRow) (hr : r ∈ registeredCarryRows) : physicalCarry Q r = r.value := by
  rcases List.mem_append.mp hr with hh | hl
  · obtain ⟨p,hp,he⟩ := List.mem_map.mp hh
    rw [← he]
    exact first152_high_fixed Q hQ hE p.1 p.2.1 p.2.2 hp
  · obtain ⟨p,hp,hp'⟩ := List.mem_map.mp hl
    rw [← hp']
    exact first152_odd_low Q hQ hE p.1 p.2.1 p.2.2 hp

def exportedCarryNameValues : List (String × Nat) :=
  [("b_7_22",0), ("b_7_23",1), ("b_15_23",1), ("b_15_24",1),
   ("b_37_26",0), ("b_37_27",0), ("b_45_27",0), ("b_45_28",0),
   ("b_53_28",0), ("b_53_29",0), ("b_60_29",0), ("b_60_30",0),
   ("b_68_30",0), ("b_75_31",0), ("b_75_32",0), ("b_83_32",0),
   ("b_83_33",1), ("b_91_33",1), ("b_91_34",1), ("b_113_36",0),
   ("b_113_37",0), ("b_121_37",0), ("b_121_38",0), ("b_129_38",0),
   ("b_129_39",0), ("b_136_39",0), ("b_136_40",0), ("b_144_40",0),
   ("b_151_41",0), ("b_151_42",0), ("a_7_40",0), ("a_8_41",1),
   ("a_15_41",0), ("a_16_42",1), ("a_37_44",0), ("a_38_45",0),
   ("a_45_45",0), ("a_46_46",1), ("a_53_46",0), ("a_54_47",1),
   ("a_75_49",0), ("a_76_50",0), ("a_83_50",0), ("a_84_51",1),
   ("a_91_51",0), ("a_92_52",1), ("a_113_54",0), ("a_114_55",0),
   ("a_121_55",0), ("a_122_56",1), ("a_129_56",0), ("a_130_57",1),
   ("a_151_59",0), ("a_0_40",0)]

theorem exported_carry_names_eq :
    exportedCarryNameValues = registeredCarryRows.map (fun r => (carryName r,r.value)) := by
  decide +kernel

theorem exported_carry_name_count : exportedCarryNameValues.length = 54 := by decide +kernel

theorem exported_carry_names_unique : (exportedCarryNameValues.map Prod.fst).Nodup := by
  decide +kernel

theorem registered_carry_row_bounds (r : CarryRow) (hr : r ∈ registeredCarryRows) :
    r.phase < 152 ∧ 0 < r.column ∧ r.column < 65 ∧ r.value ≤ 1 := by
  have hc : registeredCarryRows.all (fun r => decide
      (r.phase < 152 ∧ 0 < r.column ∧ r.column < 65 ∧ r.value ≤ 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc r hr)

/-- Every exported literal name selects a proved actual carry at its stated
phase and column. This conclusion does not assume a numerical solver model. -/
theorem first152_named_carry (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (name : String) (v : Nat) (hm : (name,v) ∈ exportedCarryNameValues) :
    ∃ r ∈ registeredCarryRows, carryName r = name ∧ physicalCarry Q r = v := by
  rw [exported_carry_names_eq] at hm
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  have hn : carryName r = name := congrArg Prod.fst he
  have hv : r.value = v := congrArg Prod.snd he
  exact ⟨r,hr,hn,(first152_carry_rows Q hQ hE r hr).trans hv⟩

def exportedHighTripleNames : List (String × String × String) :=
  [("p_7_22","b_7_23","b_7_22"),
   ("p_15_23","b_15_24","b_15_23"),
   ("p_22_24","b_22_25","b_22_24"),
   ("p_30_25","b_30_26","b_30_25"),
   ("p_37_26","b_37_27","b_37_26"),
   ("p_45_27","b_45_28","b_45_27"),
   ("p_53_28","b_53_29","b_53_28"),
   ("p_60_29","b_60_30","b_60_29"),
   ("p_68_30","b_68_31","b_68_30"),
   ("p_75_31","b_75_32","b_75_31"),
   ("p_83_32","b_83_33","b_83_32"),
   ("p_91_33","b_91_34","b_91_33"),
   ("p_98_34","b_98_35","b_98_34"),
   ("p_106_35","b_106_36","b_106_35"),
   ("p_113_36","b_113_37","b_113_36"),
   ("p_121_37","b_121_38","b_121_37"),
   ("p_129_38","b_129_39","b_129_38"),
   ("p_136_39","b_136_40","b_136_39"),
   ("p_144_40","b_144_41","b_144_40"),
   ("p_151_41","b_151_42","b_151_41")]

theorem exported_high_triple_names_eq :
    exportedHighTripleNames = exportedHighTriples.map (fun r =>
      ("p_" ++ toString r.1 ++ "_" ++ toString r.2.1,
       "b_" ++ toString r.1 ++ "_" ++ toString (r.2.1 + 1),
       "b_" ++ toString r.1 ++ "_" ++ toString r.2.1)) := by
  decide +kernel

#print axioms first152_carry_rows
#print axioms exported_carry_names_eq
#print axioms exported_carry_name_count
#print axioms exported_carry_names_unique
#print axioms registered_carry_row_bounds
#print axioms first152_named_carry
#print axioms exported_high_triple_names_eq
end N152CarryCoordinates
