import P196.Boundaries.Seam76.LiteralBridge.Adapter
import P196.Boundaries.Seam152.CarrySeparation.TerminalPrefixConstruct

namespace N76LiteralBridge
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open MovingWall N76CycleLift
set_option Elab.async false

private def g27 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,0,0,[2],[],[2],true,true,[3],[],[2],false,true,[],[4]⟩
private def g28 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,0,[4],[7],[],true,true,[5],[8],[],true,true,[],[5]⟩

private theorem rightmost_window (P : List Nat) (a c k : Nat) :
    (window (P++[a]) 0 0 [c] [k] []).getLastD 0 = c+a%10 := by
  unfold window
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,digits,List.append_nil,Nat.add_zero]
  change (List.zipWith (·+·) (digits (P++[a]) 0 ++ [c])
    (([k] ++ (digits P.reverse (a/10)).reverse) ++ [a%10])).getLastD 0 = _
  rw [List.zipWith_append (by simp [digits_length,Nat.add_comm])]
  simp

/-- The actual last-cell equation at original phase28, with no width premise. -/
theorem phase28_right_border_equation (P Z : List Nat) (a : Nat)
    (hE : mwedgeOK 10 (localEdge 28 (P++[a]) Z)=true) :
    (a+exitCarry P 0)/10+a%10=1 := by
  have h := (table_accept_iff_original 28 (by decide) (P++[a]) Z).mpr hE
  rw [show tableFrame 28=g28 from rfl] at h
  have hb : exitCarry (P++[a]) 0≤1 := exit_bound (P++[a]) 0 (by decide) h.1
  have hc : exitCarry (P++[a]) 0=0 ∨ exitCarry (P++[a]) 0=1 := by omega
  have hw : window (P++[a]) 0 0 [4+exitCarry (P++[a]) 0]
      [if exitCarry (P++[a]).reverse 0=0 then 7 else 8] [] = Z++[5] := by
    rcases hc with hc|hc
    all_goals by_cases hh : exitCarry (P++[a]).reverse 0=0
    all_goals simpa only [frameWindow,g28,hc,hh,Nat.one_ne_zero,ite_true,ite_false,
      List.nil_append,Nat.add_zero] using h.2.2.1
  have he := congrArg (fun L : List Nat => L.getLastD 0) hw
  have he' : 4+exitCarry (P++[a]) 0+a%10=5 := by
    simpa only [rightmost_window,List.getLastD_concat] using he
  have hx : exitCarry (P++[a]) 0=(a+exitCarry P 0)/10 := by
    simp only [exit_append,exitCarry]
  rw [hx] at he'
  omega

theorem phase28_right_end_gate (Q Z P : List Nat) (a : Nat)
    (hQ : Q=P++[a]) (hE : mwedgeOK 10 (localEdge 28 Q Z)=true) :
    a=1 ∨ a=10 := by
  subst Q
  have h := (table_accept_iff_original 28 (by decide) (P++[a]) Z).mpr hE
  have ha : a≤18 := h.1 a (by simp)
  have hb : exitCarry P 0≤1 := exit_bound P 0 (by decide)
    (fun x hx => h.1 x (List.mem_append_left [a] hx))
  have he := phase28_right_border_equation P Z a hE
  have hc : (a+exitCarry P 0)/10=0 ∨ (a+exitCarry P 0)/10=1 := by omega
  rcases hc with hc|hc <;> omega

/-- A complete original27 edge followed by original28 acceptance constrains
the terminal coefficient together with its actual inward carry. -/
theorem phase27_to28_right_tail (Q27 Q28 Q29 P : List Nat) (a : Nat)
    (hQ : Q27=P++[a])
    (h27 : mwedgeOK 10 (localEdge 27 Q27 Q28)=true)
    (h28 : mwedgeOK 10 (localEdge 28 Q28 Q29)=true) :
    (a=0 ∧ exitCarry P 1=1) ∨ (a=5 ∧ exitCarry P 1=0) := by
  subst Q27
  have e27 := (table_accept_iff_original 27 (by decide) (P++[a]) Q28).mpr h27
  rw [show tableFrame 27=g27 from rfl] at e27
  have hbQ : exitCarry (P++[a]) 1≤1 := exit_bound (P++[a]) 1 (by decide) e27.1
  have hcQ : exitCarry (P++[a]) 1=0 ∨ exitCarry (P++[a]) 1=1 := by omega
  have hw : window (P++[a]) 1 0 [2+exitCarry (P++[a]) 1] [] [2]=Q28++[4] := by
    rcases hcQ with hcQ|hcQ
    all_goals by_cases hh : exitCarry (P++[a]).reverse 0=0
    all_goals simpa only [frameWindow,g27,hcQ,hh,Nat.one_ne_zero,ite_true,ite_false,
      List.nil_append,Nat.add_zero] using e27.2.2.1
  have inv := odd_window_inverse (P++[a]) Q28 2 hw
  let R := List.zipWith (·+·) (digits P 1) (digits P.reverse (a/10)).reverse
  have hend : Q28=R++[(a+exitCarry P 1)%10+a%10] := by
    rw [←inv.1]
    unfold NeutralRunInverse.aligned
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,digits_append,digits,List.append_nil,Nat.add_zero]
    rw [List.zipWith_append (by simp [digits_length])]
    rfl
  have hd := phase28_right_end_gate Q28 Q29 R
    ((a+exitCarry P 1)%10+a%10) hend h28
  have hb : exitCarry P 1≤1 := exit_bound P 1 (by decide)
    (fun x hx => e27.1 x (List.mem_append_left [a] hx))
  have hout : (a+exitCarry P 1)/10=0 := by
    simpa only [exit_append,exitCarry] using inv.2
  have hs : a+exitCarry P 1<10 := by omega
  have ha : a<10 := by omega
  simp only [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ha] at hd
  rcases hd with hd|hd
  · left; omega
  · right; omega

#print axioms phase28_right_border_equation
#print axioms phase28_right_end_gate
#print axioms phase27_to28_right_tail
end N76LiteralBridge
