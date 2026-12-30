import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase00
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase04
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Moving
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix18_17.Phase08
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter
import P196.SeamPeriod76.ArbitraryWidthCharge.Width

namespace N228RootPrefix1817
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

open MovingWall N76CycleLift

theorem initial_mem : ∀ a : Fin 19, [18,17,a.val] ∈ prefixes0 := by
  decide +kernel

/-- The same actual fourth coefficient is refreshed before the moving phase7.
Every source word has width at least4 and every intermediate word is shared. -/
theorem no_literal_ten (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [18,17] ++ T) (hwidth : 4 ≤ (Q 0).length)
    (hE : ∀ t, t < 10 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) := by
    cases T with
    | nil => simp [hroot] at hwidth
    | cons a T =>
      have ha : a ≤ 18 := (hE 0 (by decide)).1 a (by rw [hroot]; simp)
      refine ⟨[18,17,a], initial_mem ⟨a,by omega⟩, T, ?_⟩
      simpa using hroot
  have h1 := step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := step1 (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (hE 4 (by decide)) h4
  have h6 := step5 (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := step6 (Q 6) (Q 7) (hE 6 (by decide)) h6
  have l1 := accepted_length (tableFrame 0) (Q 0) (Q 1) (by decide) (hE 0 (by decide))
  have l2 := accepted_length (tableFrame 1) (Q 1) (Q 2) (by decide) (hE 1 (by decide))
  have l3 := accepted_length (tableFrame 2) (Q 2) (Q 3) (by decide) (hE 2 (by decide))
  have l4 := accepted_length (tableFrame 3) (Q 3) (Q 4) (by decide) (hE 3 (by decide))
  have l5 := accepted_length (tableFrame 4) (Q 4) (Q 5) (by decide) (hE 4 (by decide))
  have l6 := accepted_length (tableFrame 5) (Q 5) (Q 6) (by decide) (hE 5 (by decide))
  have l7 := accepted_length (tableFrame 6) (Q 6) (Q 7) (by decide) (hE 6 (by decide))
  have hw7 : 4 ≤ (Q 7).length := by omega
  have h8 := step7 (Q 7) (Q 8) (hE 7 (by decide)) h7 hw7
  have h9 := step8 (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := step9 (Q 9) (Q 10) (hE 9 (by decide)) h9
  obtain ⟨P,hP,_,_⟩ := h10
  exact List.not_mem_nil hP

theorem no_original_ten (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [18,17] ++ T) (hwidth : 4 ≤ (Q 0).length)
    (hE : ∀ t, t < 10 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) :
    False := by
  apply no_literal_ten Q T hroot hwidth
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

/-- The common original width transports to each independent lap root. -/
theorem first228_no_prefix1817 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (hwidth : 4 ≤ (Q 0).length)
    (k : Fin 3) (T : List Nat) : Q (76*k.val) ≠ [18,17] ++ T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  have hw := AlternatingCharge.first228_width Q h (76*k.val) (by omega)
  apply no_literal_ten (fun i => Q (76*k.val+i)) T
    (by simpa only [Nat.add_zero] using hroot)
    (by simpa only [Nat.add_zero,hw] using hwidth)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms no_original_ten
#print axioms first228_no_prefix1817
end N228RootPrefix1817
