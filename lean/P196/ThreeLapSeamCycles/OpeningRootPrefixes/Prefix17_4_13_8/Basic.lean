import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_17.Basic

namespace N228RootPrefix174138
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def prefixes0 : List (List Nat) := [[17,4,13,8]]

/-- The actual phase0 transfer reaches the checked phase1 family. -/
theorem checked0 : stepCheck (tableFrame 0) prefixes0
    N228RootPrefix1741317.prefixes1 = true := by
  decide +kernel

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix N228RootPrefix1741317.prefixes1 Z :=
  transfer (tableFrame 0) prefixes0 N228RootPrefix1741317.prefixes1 Q Z
    (by decide) (by decide) (by decide) checked0 hp hE

/-- Ten actual original opening edges exclude this four-cell prefix,
with arbitrary remaining physical tail and no width, mass, or entry premise. -/
theorem no_literal_ten (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,8] ++ T)
    (hE : ∀ t, t < 10 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) := ⟨[17,4,13,8],by decide,T,hroot⟩
  have h1 := step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := N228RootPrefix1741317.step1 (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := N228RootPrefix1741317.step2 (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := N228RootPrefix1741317.step3 (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := N228RootPrefix1741317.step4 (Q 4) (Q 5) (hE 4 (by decide)) h4
  have h6 := N228RootPrefix1741317.step5 (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := N228RootPrefix1741317.step6 (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := N228RootPrefix1741317.step7 (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := N228RootPrefix1741317.step8 (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := N228RootPrefix1741317.step9 (Q 9) (Q 10) (hE 9 (by decide)) h9
  obtain ⟨S,hS,_,_⟩ := h10
  exact List.not_mem_nil hS

theorem no_original_ten (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,8] ++ T)
    (hE : ∀ t, t < 10 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  apply no_literal_ten Q T hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

/-- Roots0,76,152 are independently indexed; their words need not coincide. -/
theorem first228_no_prefix174138 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,8] ++ T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_ten (fun i => Q (76*k.val+i)) T
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms checked0
#print axioms no_literal_ten
#print axioms no_original_ten
#print axioms first228_no_prefix174138
end N228RootPrefix174138
