import P196.UniformHeadZeroCut.Arithmetic
import P196.FixedTraceK4Cut.Core

/-! Source binding to the previously verified literal four-cell window.
This module does not introduce a new normalization model. -/
namespace N76UniformHeadZeroCut
open N152CarrySeparation
open N76FixedTraceK4Cut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Only the heads and clocks are fixed. Both second coefficients remain
parameters of the already checked `N76FixedTraceK4Cut.Step` relation. -/
def parameters (i b b' : Nat) : Params :=
  ⟨high i,moving i,value i,value i,b,nextHead i,b'⟩

def actualCarries (bulk : Nat) (move : Bool) (b c d e k : Nat) : Carries :=
  let lb := (b+bulk)/10
  let lc := (c+lb)/10
  let ld := (d+lc)/10
  let le := (e+ld)/10
  let hh := if move then (e+k)/10 else k
  let hd := (d+hh)/10
  let hc := (c+hd)/10
  let hb := (b+hc)/10
  ⟨lb,lc,ld,le,hb,hc,hd,hh⟩

private theorem div_normal (x : Nat) : Quotient10 (x/10) x := by
  unfold Quotient10
  omega

theorem actual_carries_normal (bulk : Nat) (move : Bool) (b c d e k : Nat)
    (hu : bulk≤1) (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (he : e≤18) (hk : k≤1) :
    Normal bulk move b c d e k (actualCarries bulk move b c d e k) := by
  have hlb : (b+bulk)/10≤1 := by omega
  have hlc : (c+(b+bulk)/10)/10≤1 := by omega
  have hld : (d+(c+(b+bulk)/10)/10)/10≤1 := by omega
  have hle : (e+(d+(c+(b+bulk)/10)/10)/10)/10≤1 := by omega
  have hhh : (if move then (e+k)/10 else k)≤1 := by
    cases move <;> simp <;> omega
  have hhd : (d+(if move then (e+k)/10 else k))/10≤1 := by omega
  have hhc : (c+(d+(if move then (e+k)/10 else k))/10)/10≤1 := by omega
  have hhb : (b+(c+(d+(if move then (e+k)/10 else k))/10)/10)/10≤1 := by omega
  refine ⟨hlb,hlc,hld,hle,hhb,hhc,hhd,hhh,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact div_normal _
  · exact div_normal _
  · exact div_normal _
  · exact div_normal _
  · exact div_normal _
  · exact div_normal _
  · exact div_normal _
  · cases move <;> simp [actualCarries,div_normal]

/-- A consequence of the exact literal window, using its actual shared
source coefficients and the same omitted-suffix carry. -/
theorem literal_step_implies_linear (i b c d e k b' c' d' : Nat)
    (hi : i<8) (hs : BoundedTriple b c d) (he : e≤18) (hk : k≤1)
    (hstep : Step (parameters i b b') c d e k c' d') :
    LinearRow i b c d e k b' c' d' := by
  have hic : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  have hv : value i/10≤1 := by
    rcases hic with h | h | h | h | h | h | h | h <;> simp [h,value]
  have hn := actual_carries_normal (value i/10) (moving i) b c d e k
    hv hs.1 hs.2.1 hs.2.2 he hk
  unfold Step at hstep
  have hx := congrArg (List.drop 2) hstep
  refine ⟨actualCarries (value i/10) (moving i) b c d e k,hn,?_,?_⟩
  all_goals
    rcases hic with h | h | h | h | h | h | h | h
    all_goals
      simp [h,parameters,high,moving,value,nextHead,actualCarries,
        Normal,Quotient10,rawWindow,targetWindow,Params.shift,Params.nextValue,
        digits,List.reverse_cons] at hx hn ⊢ <;> omega

#print axioms actual_carries_normal
#print axioms literal_step_implies_linear
end N76UniformHeadZeroCut
