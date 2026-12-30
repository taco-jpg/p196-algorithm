import P196.SeamPeriod76.LiteralCheckerBridge.Adapter

/-! The exact last-cell restriction of original phase 20.
The arbitrary prefix contributes its actual forward normalization carry.
No width, supplied-carry, or target-bound premise is added. -/
namespace N76LiteralBridge
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open MovingWall N76CycleLift
set_option Elab.async false

private def phase20Frame : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,1,0,[0],[0],[],true,true,[1],[1],[],true,true,[],[5]⟩

private theorem table20_eq : tableFrame 20 = phase20Frame := rfl

/-- The last cell of a complete shifted window retains its actual low exit.
The left high-border value cannot affect this rightmost cell. -/
private theorem shifted_window_last (P : List Nat) (a l h k : Nat) :
    (window (P++[a]) l h [exitCarry (P++[a]) l] [k] []).getLastD 0 =
      exitCarry (P++[a]) l + (a+h)%10 := by
  unfold window
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,digits,List.append_nil]
  change (List.zipWith (·+·)
    (digits (P++[a]) l ++ [exitCarry (P++[a]) l])
    (([k] ++ (digits P.reverse ((a+h)/10)).reverse) ++ [(a+h)%10])).getLastD 0 = _
  rw [List.zipWith_append (by simp [digits_length, Nat.add_comm])]
  simp

/-- Exact scalar right-border equation, with the actual prefix carry. -/
theorem phase20_right_border_equation (P Z : List Nat) (a : Nat)
    (hE : mwedgeOK 10 (localEdge 20 (P++[a]) Z) = true) :
    (a + exitCarry P 0)/10 + (a+1)%10 = 5 := by
  have e := (table_accept_iff_original 20 (by decide) (P++[a]) Z).mpr hE
  rw [table20_eq] at e
  have hlo := exit_bound (P++[a]) 0 (by decide) e.1
  have hhi := exit_bound (P++[a]).reverse 1 (by decide)
    (fun x hx => e.1 x (List.mem_reverse.mp hx))
  have hl : exitCarry (P++[a]) 0 = 0 ∨ exitCarry (P++[a]) 0 = 1 := by omega
  have hh : exitCarry (P++[a]).reverse 1 = 0 ∨ exitCarry (P++[a]).reverse 1 = 1 := by omega
  have hw : window (P++[a]) 0 1 [exitCarry (P++[a]) 0]
      [exitCarry (P++[a]).reverse 1] [] = Z++[5] := by
    rcases hl with hl|hl <;> rcases hh with hh|hh
    all_goals simpa only [frameWindow,phase20Frame,hl,hh,Nat.one_ne_zero,
      ite_true,ite_false,List.nil_append] using e.2.2.1
  have he := congrArg (fun L : List Nat => L.getLastD 0) hw
  have he' : exitCarry (P++[a]) 0 + (a+1)%10 = 5 := by
    simpa only [shifted_window_last,List.getLastD_concat] using he
  simpa only [exit_append,exitCarry] using he'

/-- Any nonempty original phase-20 source ends in coefficient 4 or 13,
regardless of its preceding word or its physical width. -/
theorem phase20_right_end_gate (Q Z P : List Nat) (a : Nat)
    (hQ : Q=P++[a])
    (hE : mwedgeOK 10 (localEdge 20 Q Z) = true) :
    a=4 ∨ a=13 := by
  subst Q
  have e := (table_accept_iff_original 20 (by decide) (P++[a]) Z).mpr hE
  have ha : a≤18 := e.1 a (by simp)
  have hb : exitCarry P 0≤1 := exit_bound P 0 (by decide)
    (fun x hx => e.1 x (List.mem_append_left [a] hx))
  have he := phase20_right_border_equation P Z a hE
  have hc : (a+exitCarry P 0)/10 ≤ 1 := by omega
  have hc_cases : (a+exitCarry P 0)/10=0 ∨ (a+exitCarry P 0)/10=1 := by omega
  rcases hc_cases with hc0|hc1 <;> omega

#print axioms shifted_window_last
#print axioms phase20_right_border_equation
#print axioms phase20_right_end_gate
end N76LiteralBridge
