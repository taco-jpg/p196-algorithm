import Std
namespace Direct196Overflow.Research15915
/- SOURCE_ONLY_UNCOMPILED. Exact final growing cell used by the pending actual15915 incoming proof. -/
theorem saturated_cell (b c f x : Nat)
    (hb : b≤1) (hc : c≤1) (hf : f≤1) (hx : x≤18)
    (reverse : (x+f)/10=c)
    (emission : 15=(x+b)%10+(5+9*b+c)%10) :
    b=0 ∧ c=1 ∧ x=9 ∧ f=1 := by
  omega
end Direct196Overflow.Research15915
