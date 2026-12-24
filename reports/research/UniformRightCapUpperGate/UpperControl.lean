import Lean.Elab.Tactic.Omega

/-! Guided carry arithmetic, preserving the original public control statement. -/
namespace N76UniformRightCapCorner
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem small_carry (x k : Nat) (hx : x≤18) (hk : k≤1) :
    (x+k)/10≤1 := by omega

private theorem shifted_head_decomposition (D C a B : Nat)
    (hDlo : 5≤D) (hDhi : D≤8) (hC : C≤1) (ha : a≤18) (hB : B≤1)
    (hp : (a+C)%10+(D+9*C+(a+B)/10)%10=2*D) :
    a=D+9*((a+B)/10) ∧ (a+C)/10=(a+B)/10 := by
  have hA := small_carry a B ha hB
  have hL := small_carry a C ha hC
  have hU : (D+9*C+(a+B)/10)/10=C := by
    clear hp
    have hc : C=0 ∨ C=1 := by omega
    rcases hc with hc | hc <;> omega
  have hlinear : a+(a+B)/10=D+10*((a+C)/10) := by omega
  clear hp hU
  have hbit : (a+C)/10=0 ∨ (a+C)/10=1 := by omega
  rcases hbit with hbit | hbit
  · have ha8 : a≤8 := by omega
    have hA0 : (a+B)/10=0 := by omega
    constructor <;> omega
  · have ha14 : 14≤a := by omega
    have hA1 : (a+B)/10=1 := by omega
    constructor <;> omega

private theorem second_linear (D a b L B q : Nat)
    (ha : a=D+9*((a+B)/10)) (hL : L=(a+B)/10)
    (hq : (b+L)%10+(a+B)%10=q) :
    q+10*((b+L)/10)=b+D+B := by omega

private theorem second_lower (D b L B q : Nat) (hL : L≤1)
    (hq : q+10*((b+L)/10)=b+D+B) : D≤q+1 := by omega

private theorem second_carry_order (D b L E q : Nat)
    (hD : D≤8) (hb : b≤18) (hL : L≤1) (hE : E≤1)
    (hq : q+10*((b+L)/10)=b+D+(b+E)/10) (hq9 : 9≤q) :
    (b+L)/10≤(b+E)/10 := by
  have hM := small_carry b L hb hL
  have hB := small_carry b E hb hE
  by_cases hn : (b+L)/10≤(b+E)/10
  · exact hn
  · have hM1 : (b+L)/10=1 := by omega
    have hB0 : (b+E)/10=0 := by omega
    have hb9 : b=9 := by omega
    omega

private theorem second_slope (D b L E q s digit : Nat)
    (hE : E≤1) (hd : digit≤9)
    (horder : (b+L)/10≤(b+E)/10)
    (hq : q+10*((b+L)/10)=b+D+(b+E)/10)
    (hs : digit+(b+E)%10=s) : s+D≤q+10 := by omega

theorem parametric_shifted_middle_control (D C a b e k q s : Nat)
    (hDlo : 5≤D) (hDhi : D≤8) (hC : C≤1)
    (ha : a≤18) (hb : b≤18) (he : e≤18) (hk : k≤1)
    (hp : (a+C)%10+(D+9*C+(a+(b+(e+k)/10)/10)/10)%10=2*D)
    (hq : (b+(a+C)/10)%10+(a+(b+(e+k)/10)/10)%10=q)
    (hs : (e+(b+(a+C)/10)/10)%10+(b+(e+k)/10)%10=s) :
    D≤q+1 ∧ (9≤q → s+D≤q+10) := by
  have hE := small_carry e k he hk
  have hB := small_carry b ((e+k)/10) hb hE
  have hL := small_carry a C ha hC
  have hd := shifted_head_decomposition D C a ((b+(e+k)/10)/10)
    hDlo hDhi hC ha hB hp
  have hqlinear := second_linear D a b ((a+C)/10) ((b+(e+k)/10)/10) q
    hd.1 hd.2 hq
  constructor
  · exact second_lower D b ((a+C)/10) ((b+(e+k)/10)/10) q hL hqlinear
  · intro hq9
    have horder := second_carry_order D b ((a+C)/10) ((e+k)/10) q
      hDhi hb hL hE hqlinear hq9
    have hdigit : (e+(b+(a+C)/10)/10)%10≤9 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    exact second_slope D b ((a+C)/10) ((e+k)/10) q s
      ((e+(b+(a+C)/10)/10)%10) hE hdigit horder hqlinear hs

#print axioms parametric_shifted_middle_control
end N76UniformRightCapCorner
