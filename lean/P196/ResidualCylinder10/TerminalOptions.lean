import P196.ResidualCylinder10.Prefix

/-! The original phase-zero right-cap border forces its terminal coefficient.
The argument uses only bounded decimal carries and the actual accepted last
output cell.  It does not enumerate the finite cylinder or assume either of
the two terminal alternatives. -/
namespace P196ResidualCylinder10
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def phaseZero : CapFrame :=
  ⟨0,1,0,[0],[2],[],true,true,[1],[2],[],true,true,[],[5]⟩

private theorem phaseZero_eq : capFrame 0=phaseZero := by
  unfold capFrame
  rw [Nat.zero_mod, N76LiteralBridge.frame0_eq]
  rfl

private theorem terminal_window (A : List Nat) (e c : Nat) :
    (window (A++[e]) 0 1 [c] [2] []).getLastD 0 = c+(e+1)%10 := by
  have hhigh : (digits (A++[e]).reverse 1).reverse =
      (digits A.reverse ((e+1)/10)).reverse ++ [(e+1)%10] := by
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, digits]
  have hlen : (digits (A++[e]) 0).length =
      ([2] ++ (digits A.reverse ((e+1)/10)).reverse).length := by
    simp only [digits_length, List.length_append, List.length_cons,
      List.length_nil, List.length_reverse]
    omega
  unfold window
  rw [hhigh]
  simp only [List.append_nil]
  rw [← List.append_assoc, List.zipWith_append hlen]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left,
    List.getLastD_concat]

/-- For an arbitrary prefix, the actual phase-zero acceptance border gives
the complete scalar equation for a tail ending in `1,e`. -/
theorem phase0_terminal_equation (P Z : List Nat) (e : Nat)
    (hcap : capStep 0 (P++[1,e]) Z) :
    e ≤ 18 ∧ e/10+(e+1)%10=5 := by
  unfold capStep at hcap
  rw [phaseZero_eq] at hcap
  change Accept phaseZero ([2,2]++(P++[1,e])) ([4,4]++Z) at hcap
  let A := [2,2]++P
  have h : Accept phaseZero (A++[1,e]) ([4,4]++Z) := by
    simpa only [A, List.append_assoc] using hcap
  have he : e ≤ 18 := h.1 e (by simp)
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 0 ≤ 1 := exit_bound A 0 (by decide) hA
  have hreset : (1+exitCarry A 0)/10=0 := by omega
  have hout : exitCarry (A++[1,e]) 0=e/10 := by
    simp only [exit_append, exitCarry, hreset, Nat.add_zero]
  have hpad : (if exitCarry (A++[1,e]) 0=0 then [0] else [1])=[e/10] := by
    rw [hout]
    by_cases hz : e/10=0
    · simp [hz]
    · have ho : e/10=1 := by omega
      simp only [ho, Nat.one_ne_zero, if_false]
  have hw : window (A++[1,e]) 0 1 [e/10] [2] [] = ([4,4]++Z)++[5] := by
    simpa only [frameWindow, phaseZero, ite_self, List.nil_append, hpad]
      using h.2.2.1
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw
  dsimp only at hlast
  have hsplit : A++[1,e]=(A++[1])++[e] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hsplit, terminal_window, List.getLastD_concat] at hlast
  exact ⟨he, hlast⟩

/-- The terminal alternatives are consequences of original cap acceptance,
independently of the length or values of the earlier bounded prefix. -/
theorem terminal_options_of_accept (P Z : List Nat) (e : Nat)
    (hcap : capStep 0 (P++[1,e]) Z) : e=4 ∨ e=13 := by
  obtain ⟨he, hsum⟩ := phase0_terminal_equation P Z e hcap
  clear hcap P Z
  have hq : e/10=0 ∨ e/10=1 := by omega
  have hr : (e+1)/10=0 ∨ (e+1)/10=1 := by omega
  rcases hq with hq|hq <;> rcases hr with hr|hr <;> omega

/-- The residual cylinder's formerly selected terminal values exhaust all
possibilities allowed by its actual first accepted edge. -/
theorem cylinder10_terminal_options (a b e : Nat) (Z : List Nat)
    (hcap : capStep 0 [0,0,a,b,10,10,0,1,1,4,1,1,e] Z) :
    e=4 ∨ e=13 := by
  exact terminal_options_of_accept [0,0,a,b,10,10,0,1,1,4,1] Z e hcap

#print axioms phase0_terminal_equation
#print axioms terminal_options_of_accept
#print axioms cylinder10_terminal_options
end P196ResidualCylinder10
