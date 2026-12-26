import P196.Boundaries.Seam76.LiteralBridge.TerminalRightEnd
import P196.Boundaries.Seam152.CarrySeparation.TerminalPrefixConstruct

namespace N76LiteralBridge
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open MovingWall N76CycleLift
set_option Elab.async false

private theorem aligned_last (P : List Nat) (a l h : Nat) :
    NeutralRunInverse.aligned (P++[a]) l h =
      List.zipWith (·+·) (digits P l) (digits P.reverse ((a+h)/10)).reverse ++
      [(a+exitCarry P l)%10+(a+h)%10] := by
  unfold NeutralRunInverse.aligned
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,digits_append,digits,List.append_nil]
  rw [List.zipWith_append (by simp [digits_length])]
  rfl

/-- A complete original23 edge followed by original24 acceptance forces
one of two last-cell/prefix-carry pairs at the phase23 source. -/
theorem phase23_to24_right_tail (Q23 Q24 Q25 P : List Nat) (a : Nat)
    (hQ : Q23=P++[a])
    (h23 : mwedgeOK 10 (localEdge 23 Q23 Q24)=true)
    (h24 : mwedgeOK 10 (localEdge 24 Q24 Q25)=true) :
    (a=2 ∧ exitCarry P 1=0) ∨ (a=6 ∧ exitCarry P 1=1) := by
  subst Q23
  have e23 := (table_accept_iff_original 23 (by decide) (P++[a]) Q24).mpr h23
  rw [show tableFrame 23=f5 from rfl] at e23
  have raw23 := (accept5 (P++[a]) Q24).mp e23
  have inv := odd_window_inverse (P++[a]) Q24 5 raw23.2.2
  let R := List.zipWith (·+·) (digits P 1) (digits P.reverse (a/10)).reverse
  have hend : Q24=R++[(a+exitCarry P 1)%10+a%10] := by
    calc
      Q24 = NeutralRunInverse.aligned (P++[a]) 1 0 := inv.1.symm
      _ = R++[(a+exitCarry P 1)%10+a%10] := by
        simpa only [R,Nat.add_zero] using aligned_last P a 1 0
  have hd := phase24_right_end_gate Q24 Q25 R
    ((a+exitCarry P 1)%10+a%10) hend h24
  have hb : exitCarry P 1≤1 := exit_bound P 1 (by decide)
    (fun x hx => e23.1 x (List.mem_append_left [a] hx))
  have hout : (a+exitCarry P 1)/10=0 := by
    simpa only [exit_append,exitCarry] using inv.2
  have hs : a+exitCarry P 1<10 := by omega
  have ha : a<10 := by omega
  simp only [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ha] at hd
  rcases hd with hd|hd
  · left; omega
  · right; omega

#print axioms aligned_last
#print axioms phase23_to24_right_tail
end N76LiteralBridge
