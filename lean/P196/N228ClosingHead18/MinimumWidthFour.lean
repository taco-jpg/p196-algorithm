import P196.N228ClosingHead18.PairRestriction
import P196.N76MovingCutPorts.PhysicalOdd
import P196.N228RootSuffixCarry.RootTwoGate

namespace N228ClosingHead18
open MovingWall N76AssemblyMod11 N76CycleLift N76Construction
open N76LiteralBridge N76MovingCutPorts
set_option Elab.async false
set_option maxHeartbeats 8000000

set_option diagnostics true in
/-- Transport the existing physical odd-cut theorem to each actual lap root. -/
private theorem actual_root_last_four (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (P : List Nat) (a : Nat)
    (hroot : Q (76*k.val)=P++[a]) : a=4 := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+227)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hm : s%76=75 := by dsimp [s]; omega
  have hz : (s+1)%228=76*k.val := by dsimp [s]; omega
  have hk : 76*k.val<228 := by omega
  have hk1 : 76*k.val+1<228 := by omega
  have hkmod : (76*k.val)%76=0 := by omega
  have ht75 :
      N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Accept
        (tableFrame 75) (Q s) (Q (76*k.val)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,hz] using hl s hs
  have ha75 := Eq.mp (congrArg
    (fun Z => N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Accept
      (tableFrame 75) (Q s) Z) hroot) ht75
  have h75 : mwedgeOK 10 (localEdge 75 (Q s) (P++[a]))=true :=
    (table_accept_iff_original 75 (by decide) (Q s) (P++[a])).mp ha75
  have ht0 :
      N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Accept
        (tableFrame 0) (Q (76*k.val)) (Q (76*k.val+1)) := by
    simpa only [hkmod,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hk1] using hl (76*k.val) hk
  have ha0 := Eq.mp (congrArg
    (fun Z => N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Accept
      (tableFrame 0) Z (Q (76*k.val+1))) hroot) ht0
  have h0 : mwedgeOK 10 (localEdge 0 (P++[a]) (Q (76*k.val+1)))=true :=
    (table_accept_iff_original 0 (by decide) (P++[a]) (Q (76*k.val+1))).mp ha0
  let i : Fin 6 := ⟨5,by decide⟩
  have hphase : (oddCuts i).phase=75 := rfl
  have hnext : N76MovingCutPhysical.oddNextPhase i=0 := by
    change (75+1)%76=0
    decide +kernel
  have htail : (oddCuts i).forcedTail=4 := rfl
  have hE : mwedgeOK 10 (localEdge (oddCuts i).phase (Q s) (P++[a]))=true :=
    Eq.mpr (congrArg
      (fun t => mwedgeOK 10 (localEdge t (Q s) (P++[a]))=true) hphase) h75
  have hN : mwedgeOK 10 (localEdge (N76MovingCutPhysical.oddNextPhase i) (P++[a])
      (Q (76*k.val+1)))=true :=
    Eq.mpr (congrArg
      (fun t => mwedgeOK 10 (localEdge t (P++[a]) (Q (76*k.val+1)))=true)
      hnext) h0
  have hc := N76MovingCutPhysical.accepted_odd_cut_canonical
    i (Q s) P (Q (76*k.val+1)) a hE hN
  exact hc.2.1.trans htail

/-- The remaining head18 pairs cannot occur in a three-cell physical word.
The last-cell law and the penultimate-cell opening law are existing theorems. -/
theorem first228_head18_width_at_least_four (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=18::T) : 4≤(Q (76*k.val)).length := by
  obtain ⟨b,c,U,hT,hb⟩ := first228_head18_shape Q h k T hroot
  cases U with
  | nil =>
    have hr : Q (76*k.val)=[18,b,c] := by simpa using hT
    have hc := actual_root_last_four Q h k [18,b] c (by simpa using hr)
    subst c
    have hb' := N76RootSuffixCarry.RootTwoGate.first228_root_two_gate
      Q h k [18] b (by simpa using hr)
    rcases hb with h16 | h18 <;> rcases hb' with h1 | h10 <;> omega
  | cons d U =>
    rw [hT]
    simp

#print axioms first228_head18_width_at_least_four
end N228ClosingHead18
