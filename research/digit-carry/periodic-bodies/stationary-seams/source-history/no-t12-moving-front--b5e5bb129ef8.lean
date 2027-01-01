import MovingHeadCycleData0
import MovingHeadCycleData2
import MovingHeadCycleData3
import MovingHeadCyclePeriodic

namespace Fusion196.MovingHeadCycle
open Periodic
set_option autoImplicit false
set_option warningAsError true

theorem no_T12_moving_front (q:Nat→List Nat) (r:Nat→Nat)
    (hN:∀t,(q t).length=4) (hB:∀t a,a∈q t→a≤18)
    (hP:∀t,q (t+12)=q t)
    (hStep:∀t,Move (clock t) (r t) (q t) (q (t+1)))
    (t:Nat):r t≠1:=
  Periodic.no_retreat q r hN hB hP hStep Data0.no_cycle Data2.no_cycle Data3.no_cycle t

#print axioms no_T12_moving_front
end Fusion196.MovingHeadCycle
