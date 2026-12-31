import Std
import Lean.Elab.Tactic.Omega

/-! Scalar consequence of the retained phase26 head formula and the
complete phase28 first cell. The two boundary implications are explicit
inputs; the list-level consumer must prove them from the same words.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseTwentyEightCarryScalar

theorem phase28_four_port_carry_scalar
    (q t r u a b c x g y s v : Nat)
    (hq : q≤1) (ht : t≤1) (hr : r≤1) (hu : u≤1)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hs : s≤1) (hv : v≤1)
    (hX : x=(6+4*q+2*t+r+1)%10+(4+(6+4*q+2*t+r+u)/10))
    (hS : (x+a)/10=s)
    (hG : g=x%10+(x+a)%10)
    (hY : y=(g+1)%10+(6+s+(g+b)/10))
    (hV : (y+c)/10=v)
    (hFour : x=4 → a=1)
    (hFive : x=5 → a=1 → c=0) :
    (q=0 ∧ v=s) ∨ (q=1 ∧ v+s=1) := by
  have hHigh (hxLower : 11≤x) (hxUpper : x≤13) : v=s := by
    clear hX hFour hFive hq ht hr hu
    have hsOne : s=1 := by
      clear hG hY hV
      omega
    have hGLinear : g+20=2*x+a := by
      clear hY hV
      have hxMod : x%10=x-10 := by omega
      have hxaMod : (x+a)%10=x+a-10 := by omega
      omega
    clear hG hS
    have hgLower : 2≤g := by
      clear hY hV
      omega
    have hgUpper : g≤7 := by
      clear hY hV
      omega
    have hYLinear : y=g+8 := by
      clear hV
      have hgMod : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
      have hgbDiv : (g+b)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
    clear hY
    have hvOne : v=1 := by omega
    omega
  have hLow (hxLower : 6≤x) (hxUpper : x≤8) : v+s=1 := by
    clear hX hFour hFive hq ht hr hu
    have hsZero : s=0 := by
      clear hG hY hV
      omega
    have hGLinear : g=2*x+a := by
      clear hY hV
      have hxMod : x%10=x := Nat.mod_eq_of_lt (by omega)
      have hxaMod : (x+a)%10=x+a := Nat.mod_eq_of_lt (by omega)
      omega
    clear hG hS
    have hgLower : 12≤g := by
      clear hY hV
      omega
    have hgUpper : g≤17 := by
      clear hY hV
      omega
    have hYLinear : y+2=g := by
      clear hV
      have hgMod : (g+1)%10=g-9 := by omega
      have hgbDiv : (g+b)/10=1 := by omega
      omega
    clear hY
    have hvOne : v=1 := by omega
    omega
  have hQ : q=0 ∨ q=1 := by omega
  have hT : t=0 ∨ t=1 := by omega
  have hR : r=0 ∨ r=1 := by omega
  have hU : u=0 ∨ u=1 := by omega
  rcases hQ with hq0|hq1
  · left
    refine ⟨hq0,?_⟩
    rcases hT with ht0|ht1
    · have hx : x=11+r := by omega
      exact hHigh (by omega) (by omega)
    · rcases hR with hr0|hr1
      · have hx : x=13 := by omega
        exact hHigh (by omega) (by omega)
      · rcases hU with hu0|hu1
        · have hx : x=4 := by omega
          have ha1 := hFour hx
          omega
        · have hx : x=5 := by omega
          by_cases ha1 : a=1
          · have hc0 := hFive hx ha1
            omega
          · have ha0 : a=0 := by omega
            omega
  · right
    refine ⟨hq1,?_⟩
    rcases hT with ht0|ht1
    · have hx : x=6+r := by omega
      exact hLow (by omega) (by omega)
    · rcases hR with hr0|hr1
      · have hx : x=8 := by omega
        exact hLow (by omega) (by omega)
      · have hx : x=9 := by omega
        have hA : a=0 ∨ a=1 := by omega
        rcases hA with ha0|ha1 <;> omega

#print axioms phase28_four_port_carry_scalar
end B581U9PhaseTwentyEightCarryScalar
end UniformCapLeftTailDynamics
