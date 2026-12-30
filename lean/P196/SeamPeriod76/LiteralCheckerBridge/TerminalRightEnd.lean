import P196.SeamPeriod76.LiteralCheckerBridge.Adapter

/-! Explicit terminal fields for a full literal-frame right-border test.
Left border values, left target, prefix guard, suffix guard, and move are
otherwise unrestricted. Every application still assumes complete Accept. -/
namespace N76LiteralBridge.TerminalRightEnd
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false

def Fields (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (k0 k1 : Nat) : Prop :=
  f.lowIn≤1 ∧ f.highIn=1 ∧
  f.lowHead0=[0] ∧ f.lowHead1=[1] ∧
  f.highLeft0=[k0] ∧ f.highLeft1=[k1] ∧
  f.highRight0=[] ∧ f.highRight1=[] ∧ f.targetRight=[5]

instance (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (k0 k1 : Nat) : Decidable (Fields f k0 k1) := by
  unfold Fields
  infer_instance

/-- Structural final-cell identity; c and k are the supplied boundary cells
of this raw window, with no realizability claim about these arguments. -/
private theorem raw_last_cell (P : List Nat) (a l h c k : Nat) :
    (window (P++[a]) l h [c] [k] []).getLastD 0 = c+(a+h)%10 := by
  unfold window
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,digits,List.append_nil]
  change (List.zipWith (·+·) (digits (P++[a]) l ++ [c])
    (([k] ++ (digits P.reverse ((a+h)/10)).reverse) ++ [(a+h)%10])).getLastD 0 = _
  rw [List.zipWith_append (by simp [digits_length,Nat.add_comm])]
  simp

/-- Complete acceptance forces this equation with the actual prefix exit. -/
theorem equation (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (k0 k1 : Nat) (hf : Fields f k0 k1)
    (P Z : List Nat) (a : Nat) (h : Accept f (P++[a]) Z) :
    (a+exitCarry P f.lowIn)/10+(a+1)%10=5 := by
  rcases hf with ⟨hin,hhi,hl0,hl1,hh0,hh1,hr0,hr1,htr⟩
  have hb := exit_bound (P++[a]) f.lowIn hin h.1
  have hc : exitCarry (P++[a]) f.lowIn=0 ∨
      exitCarry (P++[a]) f.lowIn=1 := by omega
  have hw : window (P++[a]) f.lowIn 1 [exitCarry (P++[a]) f.lowIn]
      [if exitCarry (P++[a]).reverse 1=0 then k0 else k1] [] =
      (f.targetLeft++Z)++[5] := by
    rcases hc with hc|hc
    all_goals by_cases hh : exitCarry (P++[a]).reverse 1=0
    all_goals simpa only [frameWindow,hhi,hl0,hl1,hh0,hh1,hr0,hr1,htr,
      hc,hh,Nat.one_ne_zero,ite_true,ite_false,List.append_assoc] using h.2.2.1
  have he := congrArg (fun L : List Nat => L.getLastD 0) hw
  have he' : exitCarry (P++[a]) f.lowIn+(a+1)%10=5 := by
    simpa only [raw_last_cell,List.getLastD_concat] using he
  simpa only [exit_append,exitCarry] using he'

/-- The terminal-field condition is independent of the preceding word. -/
theorem last_coefficient (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (k0 k1 : Nat) (hf : Fields f k0 k1)
    (P Z : List Nat) (a : Nat) (h : Accept f (P++[a]) Z) : a=4 ∨ a=13 := by
  have ha : a≤18 := h.1 a (by simp)
  have hb : exitCarry P f.lowIn≤1 := exit_bound P f.lowIn hf.1
    (fun x hx => h.1 x (List.mem_append_left [a] hx))
  have he := equation f k0 k1 hf P Z a h
  have hc : (a+exitCarry P f.lowIn)/10≤1 := by omega
  have hc_cases : (a+exitCarry P f.lowIn)/10=0 ∨
      (a+exitCarry P f.lowIn)/10=1 := by omega
  rcases hc_cases with hc0|hc1 <;> omega

#print axioms equation
#print axioms last_coefficient
end N76LiteralBridge.TerminalRightEnd

namespace N76LiteralBridge
open MovingWall N76CycleLift
open N152CarrySeparation
set_option Elab.async false

/-- Separate instantiation of the reusable fields; the earlier frozen
PhaseTwentyRightEnd module is not changed or reproved here. -/
theorem phase20_right_end_via_terminal_fields (Q Z P : List Nat) (a : Nat)
    (hQ : Q=P++[a]) (hE : mwedgeOK 10 (localEdge 20 Q Z)=true) :
    a=4 ∨ a=13 := by
  subst Q
  exact TerminalRightEnd.last_coefficient (tableFrame 20) 0 1 (by decide) P Z a
    ((table_accept_iff_original 20 (by decide) _ _).mpr hE)

/-- The changed left high-border cells at phase24 do not change the
rightmost-cell equation. The actual inlet remains zero. -/
theorem phase24_right_border_equation (P Z : List Nat) (a : Nat)
    (hE : mwedgeOK 10 (localEdge 24 (P++[a]) Z)=true) :
    (a+exitCarry P 0)/10+(a+1)%10=5 := by
  exact TerminalRightEnd.equation (tableFrame 24) 1 2 (by decide) P Z a
    ((table_accept_iff_original 24 (by decide) _ _).mpr hE)

theorem phase24_right_end_gate (Q Z P : List Nat) (a : Nat)
    (hQ : Q=P++[a]) (hE : mwedgeOK 10 (localEdge 24 Q Z)=true) :
    a=4 ∨ a=13 := by
  subst Q
  exact TerminalRightEnd.last_coefficient (tableFrame 24) 1 2 (by decide) P Z a
    ((table_accept_iff_original 24 (by decide) _ _).mpr hE)

#print axioms phase20_right_end_via_terminal_fields
#print axioms phase24_right_border_equation
#print axioms phase24_right_end_gate
end N76LiteralBridge
