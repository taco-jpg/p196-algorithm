import P196.Obstructions.PeriodicReturns.PeriodTwoBound.Local

/-! Contracted cores for an arbitrary finite sequence of actual carry maps.
Only the initial literal interval and a real overflow in the itinerary are
assumed; no later agreement or prescribed boundary carry is assumed. -/

namespace PaperPeriodTwoBound

open PaperIsolatedInterfaces

theorem constant_run (ds : List Bool) (u : Profile) (lo hi : Int)
    (h : ConstantOn u.row lo hi) :
    ConstantOn (run ds u).row (lo+2*(ds.length:Int)) (hi-2*(ds.length:Int)) := by
  induction ds generalizing u lo hi with
  | nil => simpa only [run,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero,Int.sub_zero] using h
  | cons d ds ih =>
      have hh:=ih (u.update d) (lo+2) (hi-2) (constant_step u d lo hi h)
      simpa only [run,List.length_cons,Int.natCast_add,Int.natCast_one,
        Int.mul_add,Int.mul_one,Int.add_assoc,
        show lo+2+2*(ds.length:Int)=lo+(2*(ds.length:Int)+2) by omega,
        show hi-2-2*(ds.length:Int)=hi-(2*(ds.length:Int)+2) by omega] using hh

theorem periodic_run (ds : List Bool) (u : Profile) (lo hi : Int)
    (h : PeriodicOn u.row lo hi) :
    PeriodicOn (run ds u).row (lo+2*(ds.length:Int)) (hi-2*(ds.length:Int)) := by
  induction ds generalizing u lo hi with
  | nil => simpa only [run,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero,Int.sub_zero] using h
  | cons d ds ih =>
      have hh:=ih (u.update d) (lo+2) (hi-2) (periodic_step u d lo hi h).1
      have hl : lo+2+2*(ds.length:Int)=lo+2*((ds.length+1:Nat):Int) := by omega
      have hr : hi-2-2*(ds.length:Int)=hi-2*((ds.length+1:Nat):Int) := by omega
      simpa only [run,List.length_cons,hl,hr] using hh

theorem overflow_run (ds : List Bool) (u : Profile) (lo hi : Int)
    (h : PeriodicOn u.row lo hi) (ho : true∈ds) :
    ConstantOn (run ds u).row (lo+2*(ds.length:Int)) (hi-2*(ds.length:Int)) := by
  induction ds generalizing u lo hi with
  | nil => simp at ho
  | cons d ds ih =>
      have hs:=periodic_step u d lo hi h
      have hh : ConstantOn (run ds (u.update d)).row
          (lo+2+2*(ds.length:Int)) (hi-2-2*(ds.length:Int)) := by
        cases d with
        | false =>
            apply ih _ _ _ hs.1
            simpa using ho
        | true => exact constant_run ds (u.update true) (lo+2) (hi-2) (hs.2 rfl)
      have hl : lo+2+2*(ds.length:Int)=lo+2*((ds.length+1:Nat):Int) := by omega
      have hr : hi-2-2*(ds.length:Int)=hi-2*((ds.length+1:Nat):Int) := by omega
      simpa only [run,List.length_cons,hl,hr] using hh

theorem overflows_pos_iff (ds : List Bool) : 0<overflows ds ↔ true∈ds := by
  induction ds with
  | nil => simp [overflows]
  | cons d ds ih =>
      have hb:=overflows_bounds ds
      cases d <;> simp only [overflows,offset,List.mem_cons] <;> simp_all <;> omega

end PaperPeriodTwoBound
