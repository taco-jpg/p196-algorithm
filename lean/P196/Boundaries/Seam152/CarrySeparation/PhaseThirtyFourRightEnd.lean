import P196.Boundaries.Seam76.LiteralBridge.TerminalRightEnd
import P196.Boundaries.Seam152.CarrySeparation.TerminalPrefixConstruct

namespace N76LiteralBridge
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open MovingWall N76CycleLift
set_option Elab.async false

private def g33 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩

private theorem odd_window_inverse_zero (A B : List Nat) (k : Nat)
    (h : window A 0 0 [k+exitCarry A 0] [] [k]=B++[2*k]) :
    NeutralRunInverse.aligned A 0 0=B ∧ exitCarry A 0=0 := by
  rw [odd_window] at h
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at h
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) h
  simp at hlast
  have hz : exitCarry A 0=0 := by omega
  refine ⟨?_,hz⟩
  have ha : NeutralRunInverse.aligned A 0 0++[2*k]=B++[2*k] := by
    simpa [hz,Nat.two_mul] using h
  exact List.append_cancel_right ha

/-- Full original phase34 acceptance retains the actual inward carry. -/
theorem phase34_right_border_equation (P Z : List Nat) (a : Nat)
    (hE : mwedgeOK 10 (localEdge 34 (P++[a]) Z)=true) :
    (a+exitCarry P 1)/10+(a+1)%10=5 := by
  exact TerminalRightEnd.equation (tableFrame 34) 1 2 (by decide) P Z a
    ((table_accept_iff_original 34 (by decide) _ _).mpr hE)

theorem phase34_right_end_gate (Q Z P : List Nat) (a : Nat)
    (hQ : Q=P++[a]) (hE : mwedgeOK 10 (localEdge 34 Q Z)=true) :
    a=4 ∨ a=13 := by
  subst Q
  exact TerminalRightEnd.last_coefficient (tableFrame 34) 1 2 (by decide) P Z a
    ((table_accept_iff_original 34 (by decide) _ _).mpr hE)

/-- The actual phase33 source tail, including its prefix carry, is constrained
by two successive complete original edge checks on the same intermediate word. -/
theorem phase33_to34_right_tail (Q33 Q34 Q35 P : List Nat) (a : Nat)
    (hQ : Q33=P++[a])
    (h33 : mwedgeOK 10 (localEdge 33 Q33 Q34)=true)
    (h34 : mwedgeOK 10 (localEdge 34 Q34 Q35)=true) :
    (a=2 ∧ exitCarry P 0=0) ∨ (a=6 ∧ exitCarry P 0=1) := by
  subst Q33
  have e33 := (table_accept_iff_original 33 (by decide) (P++[a]) Q34).mpr h33
  rw [show tableFrame 33=g33 from rfl] at e33
  have hbQ : exitCarry (P++[a]) 0≤1 := exit_bound (P++[a]) 0 (by decide) e33.1
  have hcQ : exitCarry (P++[a]) 0=0 ∨ exitCarry (P++[a]) 0=1 := by omega
  have hw : window (P++[a]) 0 0 [5+exitCarry (P++[a]) 0] [] [5]=Q34++[10] := by
    rcases hcQ with hcQ|hcQ
    all_goals by_cases hh : exitCarry (P++[a]).reverse 0=0
    all_goals simpa only [frameWindow,g33,hcQ,hh,Nat.one_ne_zero,ite_true,ite_false,
      List.nil_append,Nat.add_zero] using e33.2.2.1
  have inv := odd_window_inverse_zero (P++[a]) Q34 5 hw
  let R := NeutralRunInverse.aligned P 0 (a/10)
  have hend : Q34=R++[(a+exitCarry P 0)%10+a%10] := by
    rw [←inv.1,aligned_append]
    rfl
  have hd := phase34_right_end_gate Q34 Q35 R
    ((a+exitCarry P 0)%10+a%10) hend h34
  have hb : exitCarry P 0≤1 := exit_bound P 0 (by decide)
    (fun x hx => e33.1 x (List.mem_append_left [a] hx))
  have hout : (a+exitCarry P 0)/10=0 := by
    simpa only [exit_append,exitCarry] using inv.2
  have hs : a+exitCarry P 0<10 := by omega
  have ha : a<10 := by omega
  simp only [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ha] at hd
  rcases hd with hd|hd
  · left; omega
  · right; omega

#print axioms phase34_right_border_equation
#print axioms phase34_right_end_gate
#print axioms phase33_to34_right_tail
end N76LiteralBridge
