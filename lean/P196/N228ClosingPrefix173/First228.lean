import P196.N228ClosingPrefix173.Core
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228ClosingPrefix173
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N228ClosingPrefix
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- The three lap roots use their own actual incoming edges, including227-to0. -/
theorem first228_prefix173_next (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val) = 17::3::T) :
    ∃ z U, T=z::U ∧ z≤10 := by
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
  have h75 : Accept closingOdd (Q (s+1)) (17::3::T) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz,hroot] using he1
  exact literal_closing_prefix173_next (Q s) (Q (s+1)) T h74 h75

theorem first228_prefix173_third_le_ten (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (z : Nat) (T : List Nat)
    (hroot : Q (76*k.val) = [17,3,z]++T) : z≤10 := by
  obtain ⟨c,C,hT,hc⟩ := first228_prefix173_next Q h k (z::T) hroot
  simp only [List.cons.injEq] at hT
  omega

#print axioms first228_prefix173_next
#print axioms first228_prefix173_third_le_ten
end N228ClosingPrefix173
