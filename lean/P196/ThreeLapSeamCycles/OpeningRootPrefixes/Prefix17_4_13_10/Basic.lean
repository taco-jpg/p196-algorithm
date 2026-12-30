import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_1.Basic

namespace N228RootPrefix1741310
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000


def prefixes0 : List (List Nat) := [[17,4,13,10]]

theorem checked0 : stepCheck (tableFrame 0) prefixes0 N228RootPrefix174131.extra1 = true := by
  decide +kernel

theorem no_literal_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,10] ++ T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) := ⟨[17,4,13,10],by decide,T,hroot⟩
  have h1 : HasPrefix N228RootPrefix174131.extra1 (Q 1) :=
    transfer (tableFrame 0) prefixes0 N228RootPrefix174131.extra1 (Q 0) (Q 1)
      (by decide) (by decide) (by decide) checked0 h0 (hE 0 (by decide))
  exact N228RootPrefix174131.no_literal_from_phase1 Q hE
    (N228RootPrefix174131.prefix_union_right N228RootPrefix174139.prefixes1
      N228RootPrefix174131.extra1 (Q 1) h1)

theorem no_original_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,10] ++ T)
    (hE : ∀ t, t < 23 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  apply no_literal_twenty_three Q T hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

/-- Roots0,76,152 are independently indexed; their words need not coincide. -/
theorem first228_no_prefix1741310 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,10] ++ T := by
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


#print axioms checked0
#print axioms no_literal_twenty_three
#print axioms no_original_twenty_three
#print axioms first228_no_prefix1741310
end N228RootPrefix1741310
