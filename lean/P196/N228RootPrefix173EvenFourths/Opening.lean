import P196.N228RootPrefix173EvenFourths.Phase00
import P196.N228RootPrefix173EvenFourths.Phase04
import P196.N228RootPrefix173EvenFourths.Phase08
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228RootPrefix173EvenFourths
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The eight saved fifth-cell families fail twelve actual opening edges. -/
theorem no_literal_twelve (Q : Nat → List Nat)
    (h0 : HasPrefix prefixes0 (Q 0))
    (he : ∀ t, t<12 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h1 := step0 (Q 0) (Q 1) (he 0 (by decide)) h0
  have h2 := step1 (Q 1) (Q 2) (he 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (he 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (he 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (he 4 (by decide)) h4
  have h6 := step5 (Q 5) (Q 6) (he 5 (by decide)) h5
  have h7 := step6 (Q 6) (Q 7) (he 6 (by decide)) h6
  have h8 := step7 (Q 7) (Q 8) (he 7 (by decide)) h7
  have h9 := step8 (Q 8) (Q 9) (he 8 (by decide)) h8
  have h10 := step9 (Q 9) (Q 10) (he 9 (by decide)) h9
  have h11 := step10 (Q 10) (Q 11) (he 10 (by decide)) h10
  have h12 := step11 (Q 11) (Q 12) (he 11 (by decide)) h11
  obtain ⟨P,hP,_,_⟩ := h12
  exact List.not_mem_nil hP

theorem first228_no_selected_fifths (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    ¬HasPrefix prefixes0 (Q (76*k.val)) := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_twelve (fun i => Q (76*k.val+i))
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i<228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms no_literal_twelve
#print axioms first228_no_selected_fifths
end N228RootPrefix173EvenFourths
