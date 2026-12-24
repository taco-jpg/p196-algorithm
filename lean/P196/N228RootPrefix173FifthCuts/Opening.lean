import P196.N228RootPrefix173FifthCuts.Phase00
import P196.N228RootPrefix173FifthCuts.Phase04
import P196.N228RootPrefix173FifthCuts.Phase08
import P196.N228RootPrefix173FifthCuts.Phase12
import P196.N228RootPrefix173FifthCuts.Phase16
import P196.N228RootPrefix173FifthCuts.Phase20
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228RootPrefix173FifthCuts
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Eight selected saved sixth-cell families, with all overlapping
    OddFourths prefixes handled by its already checked actual transfers. -/
theorem no_literal_twenty_four (Q : Nat → List Nat)
    (h0 : HasPrefix prefixes0 (Q 0))
    (he : ∀ t, t<24 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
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
  have h13 := step12 (Q 12) (Q 13) (he 12 (by decide)) h12
  have h14 := step13 (Q 13) (Q 14) (he 13 (by decide)) h13
  have h15 := step14 (Q 14) (Q 15) (he 14 (by decide)) h14
  have h16 := step15 (Q 15) (Q 16) (he 15 (by decide)) h15
  have h17 := step16 (Q 16) (Q 17) (he 16 (by decide)) h16
  have h18 := step17 (Q 17) (Q 18) (he 17 (by decide)) h17
  have h19 := step18 (Q 18) (Q 19) (he 18 (by decide)) h18
  have h20 := step19 (Q 19) (Q 20) (he 19 (by decide)) h19
  have h21 := step20 (Q 20) (Q 21) (he 20 (by decide)) h20
  have h22 := step21 (Q 21) (Q 22) (he 21 (by decide)) h21
  have h23 := step22 (Q 22) (Q 23) (he 22 (by decide)) h22
  have h24 := step23 (Q 23) (Q 24) (he 23 (by decide)) h23
  obtain ⟨P,hP,_,_⟩ := h24
  exact List.not_mem_nil hP

theorem first228_no_selected_sixths (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    ¬HasPrefix prefixes0 (Q (76*k.val)) := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_twenty_four (fun i => Q (76*k.val+i))
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i<228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms no_literal_twenty_four
#print axioms first228_no_selected_sixths
end N228RootPrefix173FifthCuts
