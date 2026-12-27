import P196.UniformSixRelaxationProbe.Query22C0TenArmEleventhRefinement

/-! Attach the low later mode to its actual next spatial layer. All depth-eleven
laws remain in explicit Boundary. This lower bound is intended for the shared
later-tail propagation core and preserves the original observed ten-arm profile. -/
namespace UniformSixRelaxationProbe.Query22C0LowModeNextLayer
open Query22ThirdObservedLapTenthRules Query22C0TenArmEleventhRefinement
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure LowModeLayer (A L H : Nat → Nat → Nat) : Prop where
  coefficient12 : A 12 11=6+L 18 7
  inlet12 : L 12 10=0
  high12 : H 12 11=0
  coefficient13 : A 13 11=6+L 18 7+L 12 11+(A 12 12)%10
  lower13 : 6+L 18 7≤A 13 11

private theorem small_mode_layer (b t h q k v s : Nat)
    (hb : b≤1) (ht : t≤1) (hh : h≤1)
    (low : k=(6+b+t)/10) (high : v=(6+b+h)/10)
    (step : s=(6+b+t)%10+(q+v)%10) :
    k=0 ∧ v=0 ∧ s=6+b+t+q%10 ∧ 6+b≤s := by
  have low_small : 6+b+t<10 := by omega
  have high_small : 6+b+h<10 := by omega
  have kz : k=0 := low.trans (Nat.div_eq_of_lt low_small)
  have vz : v=0 := high.trans (Nat.div_eq_of_lt high_small)
  have first : (6+b+t)%10=6+b+t := Nat.mod_eq_of_lt low_small
  have value : s=6+b+t+q%10 := by
    simpa only [first,vz,Nat.add_zero] using step
  exact ⟨kz,vz,value,by omega⟩

theorem low_mode_layer_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (selected : A 12 11=6+L 18 7) : LowModeLayer A L H := by
  obtain ⟨k,h,value,lower⟩ := small_mode_layer
    (L 18 7) (L 12 11) (H 12 10) (A 12 12) (L 12 10) (H 12 11) (A 13 11)
    (r.bounds 18 (by decide) 7).2.1
    (r.bounds 12 (by decide) 11).2.1 (r.bounds 12 (by decide) 10).2.2
    (by simpa only [selected] using (extra.low10 12 (by decide)))
    (by simpa only [selected] using (extra.high11 12 (by decide)))
    (by simpa only [selected] using (extra.even11 12 (by decide) (by decide)))
  exact ⟨selected,k,h,value,lower⟩

theorem observed_high_eight_ten_low_mode_layer {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0)
    (az : A 9 10=8) (lf : L 9 10=1) (selected : A 11 10=10) :
    HighEightTenProfile A L H ∧ LowModeLayer A L H := by
  have original := observed_high_eight_ten_refinement r extra values inlets zero az lf selected
  have ports : TenTwoPorts A L := original.2.2.2.2.2.2
  have mode : A 12 11=6+L 18 7 := by
    simpa only [ports.bit18,Nat.add_zero] using ports.eleventh12
  exact ⟨original,low_mode_layer_core r extra mode⟩

#print axioms UniformSixRelaxationProbe.Query22C0LowModeNextLayer.low_mode_layer_core
#print axioms UniformSixRelaxationProbe.Query22C0LowModeNextLayer.observed_high_eight_ten_low_mode_layer
end UniformSixRelaxationProbe.Query22C0LowModeNextLayer
