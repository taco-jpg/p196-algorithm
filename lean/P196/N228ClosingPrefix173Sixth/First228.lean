import P196.N228ClosingPrefix173Sixth.Closing

namespace N228ClosingPrefix173Sixth
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N228ClosingPrefix
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Each root uses its own actual incoming pair:226/227,74/75,150/151.
    Width at least7 is a stated premise, satisfied by the width64 search. -/
theorem first228_prefix1731_sixth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (w x y : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,1,w,x,y]++T)
    (hlen : 7≤(Q (76*k.val)).length) (hw : w=13 ∨ w=15) (hx : 5≤x) :
    (w=13 → (x%2=0 → x≤y+2) ∧ (x%2=1 → y≤x ∨ y=9)) ∧
    (w=15 → (x%2=0 → x≤y+4) ∧ (x%2=1 → y+2≤x ∨ y=9)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (Q (76*k.val)) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1
  have hlength := N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier.accepted_length closingOdd (Q (s+1)) (Q (76*k.val))
    (by decide) h75
  have hwidth : 7≤(Q (s+1)).length := by omega
  rw [hroot] at h75
  exact literal_closing_prefix1731_sixth (Q s) (Q (s+1)) T w x y
    h74 h75 hwidth hw hx

#print axioms first228_prefix1731_sixth
end N228ClosingPrefix173Sixth
