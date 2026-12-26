import P196.Bands.Interfaces.IsolatedInterfaces.Update

/-! Exact covariance for a complete overflow itinerary. -/

namespace PaperIsolatedInterfaces

noncomputable def run : List Bool → Profile → Profile
  | [], u=>u
  | d::ds, u=>run ds (u.update d)

def overflows : List Bool → Int
  | []=>0
  | d::ds=>offset d+overflows ds

theorem overflows_bounds (ds : List Bool) : 0≤overflows ds ∧ overflows ds≤ds.length := by
  induction ds with
  | nil => simp [overflows]
  | cons d ds ih => cases d <;> simp only [overflows,offset,List.length_cons,Int.natCast_add] <;> omega

theorem run_lo (ds : List Bool) (u : Profile) :
    (run ds u).lo=u.lo-(ds.length:Int)+overflows ds := by
  induction ds generalizing u with
  | nil => simp [run,overflows]
  | cons d ds ih =>
      rw [run,ih]
      simp only [Profile.update,overflows,List.length_cons,Int.natCast_add]
      omega

theorem run_hi (ds : List Bool) (u : Profile) :
    (run ds u).hi=u.hi+(ds.length:Int) := by
  induction ds generalizing u with
  | nil => simp [run]
  | cons d ds ih =>
      rw [run,ih]
      simp only [Profile.update,List.length_cons,Int.natCast_add]
      omega

theorem run_ext (ds : List Bool) (u v : Profile) (h : u.row=v.row) :
    (run ds u).row=(run ds v).row := by
  induction ds generalizing u v with
  | nil => exact h
  | cons d ds ih => exact ih _ _ (update_ext u v h d)

theorem shift_add (a b : Int) (u : Row) :
    shiftRow a (shiftRow b u)=shiftRow (a+b) u := by
  funext i
  unfold shiftRow
  rw [show i-a-b=i-(a+b) by omega]

theorem reflect_shift (a : Int) (u : Row) :
    reflect (shiftRow a u)=shiftRow (-a) (reflect u) := by
  funext i
  unfold reflect shiftRow
  rw [show -i-a= -(i-(-a)) by omega]

theorem run_translation (ds : List Bool) (u : Profile) (v : Int) :
    (run ds (u.shift v)).row=shiftRow v (run ds u).row := by
  induction ds generalizing u with
  | nil => rfl
  | cons d ds ih =>
      change (run ds ((u.shift v).update d)).row=shiftRow v (run ds (u.update d)).row
      calc
        _=(run ds ((u.update d).shift v)).row:=run_ext ds _ _ (update_translation u v d)
        _=shiftRow v (run ds (u.update d)).row:=ih (u.update d)

/-- REPORT_205 D3: the reflection shift is exactly the total number of
overflow modes in the chosen itinerary. -/
theorem run_reflection (ds : List Bool) (u : Profile) :
    (run ds u.reflected).row=shiftRow (overflows ds) (reflect (run ds u).row) := by
  induction ds generalizing u with
  | nil => funext i; simp [run,overflows,Profile.reflected,shiftRow]
  | cons d ds ih =>
      change (run ds (u.reflected.update d)).row=_
      calc
        _=(run ds ((u.update d).reflected.shift (offset d))).row:=
          run_ext ds _ _ (update_reflection u d)
        _=shiftRow (offset d) (run ds (u.update d).reflected).row:=
          run_translation ds (u.update d).reflected (offset d)
        _=shiftRow (offset d) (shiftRow (overflows ds) (reflect (run ds (u.update d)).row)):=
          congrArg (shiftRow (offset d)) (ih (u.update d))
        _=shiftRow (overflows (d::ds)) (reflect (run (d::ds) u).row):=shift_add _ _ _

theorem reflected_return_velocity (ds : List Bool) (u : Profile) (v : Int)
    (h : (run ds u).row=shiftRow v u.row) :
    (run ds u.reflected).row=shiftRow (overflows ds-v) u.reflected.row := by
  rw [run_reflection,h,reflect_shift,shift_add]
  rfl

theorem translated_return_velocity (ds : List Bool) (u : Profile) (p v : Int)
    (h : (run ds u).row=shiftRow v u.row) :
    (run ds (u.shift p)).row=shiftRow (p+v) u.row := by
  rw [run_translation,h,shift_add]

end PaperIsolatedInterfaces

#print axioms PaperIsolatedInterfaces.run_lo
#print axioms PaperIsolatedInterfaces.run_hi
#print axioms PaperIsolatedInterfaces.run_translation
#print axioms PaperIsolatedInterfaces.run_reflection
#print axioms PaperIsolatedInterfaces.reflected_return_velocity
