import P196.N228RootPrefix1730.Phase00
import P196.N228RootPrefix1730.Phase04
import P196.N228RootPrefix1730.Phase08
import P196.N228RootPrefix1730.Phase12
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228RootPrefix1730
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

open MovingWall N76CycleLift
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct

/-- The other eighteen fourth coefficients reach the already certified phase16
family.  The checked suffix of the old proof is reused verbatim. -/
theorem no_literal_other_fourth (Q : Nat → List Nat) (c : Nat) (T : List Nat)
    (hc : c ≤ 18) (hne : c ≠ 7)
    (hroot : Q 0 = [17,3,0,c] ++ T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) :=
    ⟨[17,3,0,c],initial_member c hc hne,T,hroot⟩
  have h1 := step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := step1 (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (hE 4 (by decide)) h4
  have h6 := step5 (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := step6 (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := step7 (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := step8 (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := step9 (Q 9) (Q 10) (hE 9 (by decide)) h9
  have h11 := step10 (Q 10) (Q 11) (hE 10 (by decide)) h10
  have h12 := step11 (Q 11) (Q 12) (hE 11 (by decide)) h11
  have h13 := step12 (Q 12) (Q 13) (hE 12 (by decide)) h12
  have h14 := step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := step15 (Q 15) (Q 16) (hE 15 (by decide)) h15
  rw [prefixes16_eq_old] at h16
  have h17 := N228RootPrefix17307.step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := N228RootPrefix17307.step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := N228RootPrefix17307.step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := N228RootPrefix17307.step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := N228RootPrefix17307.step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  have h22 := N228RootPrefix17307.step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := N228RootPrefix17307.step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨P,hP,_,_⟩ := h23
  exact List.not_mem_nil hP

/-- The exact three-cell word fails the physical right border of frame0. -/
theorem short_word_impossible (Z : List Nat) :
    ¬ Accept (tableFrame 0) [17,3,0] Z := by
  intro h
  have hf : tableFrame 0 = f0 := by rfl
  rw [hf] at h
  have he := congrArg (fun L : List Nat => L.reverse.head?) h.2.2.1
  simpa [frameWindow,f0,window,digits,exitCarry] using he

/-- No width bound or tail restriction is imposed.  The case already proved
for fourth coefficient7 is imported, rather than recomputed. -/
theorem no_literal_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,3,0] ++ T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  cases T with
  | nil =>
      have he := hE 0 (by decide)
      rw [hroot] at he
      exact short_word_impossible (Q 1) he
  | cons c C =>
      have he := hE 0 (by decide)
      have hc : c ≤ 18 := he.1 c (by simp [hroot])
      by_cases h7 : c = 7
      · subst c
        exact N228RootPrefix17307.no_literal_twenty_three Q C hroot hE
      · exact no_literal_other_fourth Q c C hc h7 hroot hE

theorem no_original_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,3,0] ++ T)
    (hE : ∀ t, t < 23 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) :
    False := by
  apply no_literal_twenty_three Q T hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

/-- Applied separately to the three actual lap roots, with their original
indices and edges retained. -/
theorem first228_no_prefix1730 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,3,0] ++ T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_twenty_three (fun i => Q (76*k.val+i)) T
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms no_original_twenty_three
#print axioms first228_no_prefix1730
end N228RootPrefix1730
