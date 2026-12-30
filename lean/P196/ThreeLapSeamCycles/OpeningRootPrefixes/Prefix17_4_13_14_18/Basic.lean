import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_5_9.Basic

namespace N228RootPrefix174131418
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def prefixes0 : List (List Nat) := [[17,4,13,14,18]]

def indices0 : List (Nat × Nat) := [(0,0)]

/-- Both actual suffix-carry choices enter the first already checked phase1 family. -/
theorem indexed0 : N228IndexedPrefixCertificate.check
    (tableFrame 0) N228RootPrefix1741359.prefixes1 prefixes0 indices0 = true := by
  decide +kernel

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix N228RootPrefix1741359.prefixes1 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 0)
    prefixes0 N228RootPrefix1741359.prefixes1 indices0 Q Z
    (by decide) (by decide) (by decide) indexed0 hp hE

theorem no_literal_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,14,18] ++ T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) := ⟨[17,4,13,14,18],by decide,T,hroot⟩
  have h1 := step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := N228RootPrefix1741359.step1 (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := N228RootPrefix1741359.step2 (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := N228RootPrefix1741359.step3 (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := N228RootPrefix1741359.step4 (Q 4) (Q 5) (hE 4 (by decide)) h4
  have h6 := N228RootPrefix1741359.step5 (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := N228RootPrefix1741359.step6 (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := N228RootPrefix1741359.step7 (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := N228RootPrefix1741359.step8 (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := N228RootPrefix1741359.step9 (Q 9) (Q 10) (hE 9 (by decide)) h9
  have h11 := N228RootPrefix1741359.step10 (Q 10) (Q 11) (hE 10 (by decide)) h10
  have h12 := N228RootPrefix1741359.step11 (Q 11) (Q 12) (hE 11 (by decide)) h11
  have h13 := N228RootPrefix1741359.step12 (Q 12) (Q 13) (hE 12 (by decide)) h12
  have h14 := N228RootPrefix1741359.step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := N228RootPrefix1741359.step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := N228RootPrefix1741359.step15 (Q 15) (Q 16) (hE 15 (by decide)) h15
  have h17 := N228RootPrefix1741359.step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := N228RootPrefix1741359.step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := N228RootPrefix1741359.step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := N228RootPrefix1741359.step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := N228RootPrefix174132.step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  have h22 := N228RootPrefix174132.step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := N228RootPrefix174132.step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS

theorem no_original_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,14,18] ++ T)
    (hE : ∀ t, t < 23 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  apply no_literal_twenty_three Q T hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

/-- Roots0,76,152 are independently indexed; their words need not coincide. -/
theorem first228_no_prefix174131418 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,14,18] ++ T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_twenty_three (fun i => Q (76*k.val+i)) T
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms indexed0
#print axioms no_literal_twenty_three
#print axioms no_original_twenty_three
#print axioms first228_no_prefix174131418
end N228RootPrefix174131418
