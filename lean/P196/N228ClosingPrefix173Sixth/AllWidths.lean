import P196.N228ClosingPrefix173Sixth.First228
import P196.N228ClosingPrefix173Sixth.ShortWidth

namespace N228ClosingPrefix173Sixth
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge N228ClosingPrefix
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem incoming_pair (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    ∃ P Z, Accept closingEven P Z ∧ Accept closingOdd Z (Q (76*k.val)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  refine ⟨Q s,Q (s+1),?_,?_⟩
  · simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  · have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1

/-- A necessary physical-width conclusion, derived separately for each
    original root from its own incoming pair. -/
theorem first228_prefix1731_width_seven (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (w x : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,1,w,x]++T)
    (hw : w=13 ∨ w=15) (hx : 5≤x) : 7≤(Q (76*k.val)).length := by
  obtain ⟨P,Z,h74,h75⟩ := incoming_pair Q h k
  have hl := accepted_length closingOdd Z (Q (76*k.val)) (by decide) h75
  rw [hroot] at h75
  have hn := literal_closing_prefix1731_width_seven P Z T w x h74 h75 hw hx
  omega

/-- The sixth-cell restriction now follows without any independent
    physical-width assumption. Fifth at least5 remains explicit. -/
theorem first228_prefix1731_sixth_all_widths (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (w x y : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,1,w,x,y]++T)
    (hw : w=13 ∨ w=15) (hx : 5≤x) :
    (w=13 → (x%2=0 → x≤y+2) ∧ (x%2=1 → y≤x ∨ y=9)) ∧
    (w=15 → (x%2=0 → x≤y+4) ∧ (x%2=1 → y+2≤x ∨ y=9)) := by
  have hn := first228_prefix1731_width_seven Q h k w x (y::T) hroot hw hx
  exact first228_prefix1731_sixth Q h k w x y T hroot hn hw hx

#print axioms first228_prefix1731_width_seven
#print axioms first228_prefix1731_sixth_all_widths
end N228ClosingPrefix173Sixth
