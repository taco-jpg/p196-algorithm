import P196.N228RootPrefix818.Phase00
import P196.N228RootPrefix818.Phase01
import P196.N228RootPrefix818.Phase02
import P196.N228RootPrefix818.Phase03
import P196.N228RootPrefix818.Phase04
import P196.N228RootPrefix818.Phase05
import P196.N228RootPrefix818.Phase06
import P196.N228RootPrefix818.Phase07
import P196.N228RootPrefix818.Phase08
import P196.N228RootPrefix818.Phase09
import P196.N228RootPrefix818.Phase10
import P196.N228RootPrefix818.Phase11
import P196.N228RootPrefix818.Phase12
import P196.N228RootPrefix818.Phase13
import P196.N228RootPrefix818.Phase14
import P196.N228RootPrefix818.Phase15
import P196.N228RootPrefix818.Phase16
import P196.N228RootPrefix818.Phase17
import P196.N228RootPrefix818.Phase18
import P196.N228RootPrefix818.Phase19
import P196.N228RootPrefix818.Phase20
import P196.N228RootPrefix818.Phase21
import P196.N228RootPrefix818.Phase22
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem no_literal_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0=[8,18]++T) (hwidth : 4≤(Q 0).length)
    (hE : ∀ t, t<23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) := by
    cases T with
    | nil => simp [hroot] at hwidth
    | cons a T =>
      have ha : a≤18 := (hE 0 (by decide)).1 a (by rw [hroot]; simp)
      exact ⟨[8,18,a],initial_mem ⟨a,by omega⟩,T,by simpa using hroot⟩
  have len1 := accepted_length (tableFrame 0) (Q 0) (Q 1) (by decide) (hE 0 (by decide))
  have len2 := accepted_length (tableFrame 1) (Q 1) (Q 2) (by decide) (hE 1 (by decide))
  have len3 := accepted_length (tableFrame 2) (Q 2) (Q 3) (by decide) (hE 2 (by decide))
  have len4 := accepted_length (tableFrame 3) (Q 3) (Q 4) (by decide) (hE 3 (by decide))
  have len5 := accepted_length (tableFrame 4) (Q 4) (Q 5) (by decide) (hE 4 (by decide))
  have len6 := accepted_length (tableFrame 5) (Q 5) (Q 6) (by decide) (hE 5 (by decide))
  have len7 := accepted_length (tableFrame 6) (Q 6) (Q 7) (by decide) (hE 6 (by decide))
  have len8 := accepted_length (tableFrame 7) (Q 7) (Q 8) (by decide) (hE 7 (by decide))
  have len9 := accepted_length (tableFrame 8) (Q 8) (Q 9) (by decide) (hE 8 (by decide))
  have len10 := accepted_length (tableFrame 9) (Q 9) (Q 10) (by decide) (hE 9 (by decide))
  have len11 := accepted_length (tableFrame 10) (Q 10) (Q 11) (by decide) (hE 10 (by decide))
  have len12 := accepted_length (tableFrame 11) (Q 11) (Q 12) (by decide) (hE 11 (by decide))
  have len13 := accepted_length (tableFrame 12) (Q 12) (Q 13) (by decide) (hE 12 (by decide))
  have len14 := accepted_length (tableFrame 13) (Q 13) (Q 14) (by decide) (hE 13 (by decide))
  have len15 := accepted_length (tableFrame 14) (Q 14) (Q 15) (by decide) (hE 14 (by decide))
  have hw7 : 4≤(Q 7).length := by omega
  have hw15 : 4≤(Q 15).length := by omega
  have h1 := step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := step1 (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (hE 4 (by decide)) h4
  have h6 := step5 (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := step6 (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := step7 (Q 7) (Q 8) (hE 7 (by decide)) h7 hw7
  have h9 := step8 (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := step9 (Q 9) (Q 10) (hE 9 (by decide)) h9
  have h11 := step10 (Q 10) (Q 11) (hE 10 (by decide)) h10
  have h12 := step11 (Q 11) (Q 12) (hE 11 (by decide)) h11
  have h13 := step12 (Q 12) (Q 13) (hE 12 (by decide)) h12
  have h14 := step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := step15 (Q 15) (Q 16) (hE 15 (by decide)) h15 hw15
  have h17 := step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  have h22 := step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨P,hP,_,_⟩ := h23
  exact List.not_mem_nil hP

/-- Width is required only at this explicit intermediate interface. -/
theorem first228_no_prefix818_width_four (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hw : 4≤(Q (76*k.val)).length) : Q (76*k.val)≠[8,18]++T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_twenty_three (fun i => Q (76*k.val+i)) T
    (by simpa only [Nat.add_zero] using hroot)
    (by simpa only [Nat.add_zero] using hw)
  intro i hi
  have ht : 76*k.val+i<228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms no_literal_twenty_three
#print axioms first228_no_prefix818_width_four
end N228RootPrefix818
