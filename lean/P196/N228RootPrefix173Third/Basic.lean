import P196.N228RootPrefix173Third.Phase00
import P196.N228RootPrefix173Third.Phase01
import P196.N228RootPrefix173Third.Phase02
import P196.N228RootPrefix173Third.Phase03
import P196.N228RootPrefix173Third.Phase04
import P196.N228RootPrefix173Third.Phase05
import P196.N228RootPrefix173Third.Phase06
import P196.N228RootPrefix173Third.Phase07
import P196.N228RootPrefix173Third.Phase08
import P196.N228RootPrefix173Third.Phase09
import P196.N228RootPrefix173Third.Phase10
import P196.N228RootPrefix173Third.Phase11
import P196.N228RootPrefix173Third.Phase12
import P196.N228RootPrefix173Third.Phase13
import P196.N228RootPrefix173Third.Phase14
import P196.N228RootPrefix173Third.Phase15
import P196.N228RootPrefix173Third.Phase16
import P196.N228RootPrefix173Third.Phase17
import P196.N228RootPrefix173Third.Phase18
import P196.N228RootPrefix173Third.Phase19
import P196.N228RootPrefix173Third.Phase20
import P196.N228RootPrefix17307.Phase20
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/--293 rejected nonzero-third quartets, with an arbitrary remaining tail. -/
theorem no_literal_rejected_quartet (Q : Nat → List Nat) (c d : Nat) (T : List Nat)
    (hc : (c,d) ∈ rejectedPairs) (hroot : Q 0 = [17,3,c,d] ++ T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) :=
    ⟨[17,3,c,d],rejected_initial_member c d hc,T,hroot⟩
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
  have h17 := step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  rw [prefixes21_eq_old] at h21
  have h22 := N228RootPrefix17307.step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := N228RootPrefix17307.step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨P,hP,_,_⟩ := h23
  exact List.not_mem_nil hP

/--The uncompiled190-seed plan is retained as an unchanged-scope corollary. -/
theorem no_literal_twenty_three (Q : Nat → List Nat) (c d : Nat) (T : List Nat)
    (hc : c ∈ rejectedThirds) (hroot : Q 0 = [17,3,c,d] ++ T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have he := hE 0 (by decide)
  have hcb : c ≤ 18 := he.1 c (by simp [hroot])
  have hdb : d ≤ 18 := he.1 d (by simp [hroot])
  exact no_literal_rejected_quartet Q c d T
    (third_pair_checked ⟨c,by omega⟩ ⟨d,by omega⟩ hc) hroot hE

theorem first228_no_rejected_quartet (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (c d : Nat) (T : List Nat)
    (hc : (c,d) ∈ rejectedPairs) : Q (76*k.val) ≠ [17,3,c,d] ++ T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_rejected_quartet (fun i => Q (76*k.val+i)) c d T hc
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

theorem first228_no_rejected_third (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (c d : Nat) (T : List Nat)
    (hc : c ∈ rejectedThirds) : Q (76*k.val) ≠ [17,3,c,d] ++ T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_twenty_three (fun i => Q (76*k.val+i)) c d T hc
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he


/--Necessary pair support for c≠0; the c=0 family remains in the separate1730 proof. -/
theorem first228_pair173_allowed (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (c d : Nat) (T : List Nat)
    (hc : c ≠ 0) (hroot : Q (76*k.val) = [17,3,c,d] ++ T) :
    (c,d) ∈ allowedPairs := by
  by_cases hp : (c,d) ∈ allowedPairs
  · exact hp
  · have hl := (literal_first228_iff_original Q).mpr h
    have ht : 76*k.val < 228 := by omega
    have hm : (76*k.val)%76=0 := by omega
    have he := hl (76*k.val) ht
    rw [hm,Nat.mod_eq_of_lt ht,hroot] at he
    have hcb : c ≤ 18 := he.1 c (by simp)
    have hdb : d ≤ 18 := he.1 d (by simp)
    have hbad := pair_partition_checked ⟨c,by omega⟩ ⟨d,by omega⟩ hc hp
    exact False.elim (first228_no_rejected_quartet Q h k c d T hbad hroot)

#print axioms no_literal_rejected_quartet
#print axioms first228_no_rejected_quartet
#print axioms first228_no_rejected_third
#print axioms first228_pair173_allowed
end N228RootPrefix173Third
