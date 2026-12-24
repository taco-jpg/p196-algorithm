import Init

namespace N228ClosingPrefix856.Finite
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem third_six_checked : ∀ d : Fin 19, ∀ k : Fin 2,
    (d.val+k.val)/10=1 →
    d.val%10+(d.val+k.val)%10=6 →
    d.val=13 ∧ k.val=0 := by decide +kernel

theorem fourth_ports_checked : ∀ e : Fin 19, ∀ k : Fin 2,
    (e.val+k.val)/10=0 →
    ((e.val+1)%10+(e.val+k.val)%10=8 → e.val=3 ∧ k.val=1) ∧
    ((e.val+1)%10+(e.val+k.val)%10=16 → e.val=7 ∧ k.val=1) ∧
    ((e.val+1)%10+(e.val+k.val)%10=17 → e.val=8 ∧ k.val=0) := by
  decide +kernel

theorem middle_bounds_checked : ∀ y z : Fin 19, ∀ k : Fin 2,
    let e := y.val%10+3+(y.val+(z.val+k.val)/10)/10
    let f := (z.val+y.val/10)%10+(y.val+(z.val+k.val)/10)%10
    (e=3 → f≤10) ∧ (e=7 → f≤14) ∧ (e=8 → 4≤f) := by
  decide +kernel

theorem fifth_bounds_checked : ∀ f : Fin 19, ∀ k : Fin 2,
    ((f.val+k.val)/10=1 → f.val≤10 →
      f.val%10+(f.val+k.val)%10=0 ∨
      f.val%10+(f.val+k.val)%10=1 ∨
      f.val%10+(f.val+k.val)%10=9) ∧
    ((f.val+k.val)/10=1 → f.val≤14 →
      f.val%10+(f.val+k.val)%10≤9) ∧
    ((f.val+k.val)/10=0 → 4≤f.val →
      8≤f.val%10+(f.val+k.val)%10) := by
  decide +kernel

#print axioms third_six_checked
#print axioms fourth_ports_checked
#print axioms middle_bounds_checked
#print axioms fifth_bounds_checked
end N228ClosingPrefix856.Finite
