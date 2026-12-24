import P196.N228RootPrefix17414.Phase18
import P196.N228RootPrefix174132.Basic

namespace N228RootPrefix17414
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem initial_mem (a : Fin 19) : [17,4,14,a.val] ∈ prefixes0 := by
  revert a
  decide +kernel

/-- This includes the actual right border, which a prefix relaxation omits. -/
theorem short_window_checked :
    frameWindow (tableFrame 0) [17,4,14] = [12,12,9,6] := by
  decide +kernel

theorem no_exact_three (Z : List Nat)
    (h : Accept (tableFrame 0) [17,4,14] Z) : False := by
  have hw := h.2.2.1
  rw [short_window_checked] at hw
  change [12,12,9,6] = Z ++ [5] at hw
  have hr := congrArg List.reverse hw
  rw [List.reverse_append] at hr
  have hh := congrArg (fun L : List Nat => L.headD 0) hr
  change (6 : Nat) = 5 at hh
  omega

theorem phase21_cover :
    prefixes21.all (fun P => decide (P ∈ N228RootPrefix174132.prefixes21)) = true := by
  decide +kernel

/-- The same actual phase21 word enters the already checked last two edges. -/
theorem no_literal_prefixes (Q : Nat → List Nat)
    (h0 : HasPrefix prefixes0 (Q 0))
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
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
  have old21 : HasPrefix N228RootPrefix174132.prefixes21 (Q 21) := by
    obtain ⟨P,hP,T,hQ⟩ := h21
    exact ⟨P,of_decide_eq_true ((List.all_eq_true.mp phase21_cover) P hP),T,hQ⟩
  have h22 := N228RootPrefix174132.step21 (Q 21) (Q 22) (hE 21 (by decide)) old21
  have h23 := N228RootPrefix174132.step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨P,hP,_,_⟩ := h23
  exact List.not_mem_nil hP

/-- Every finite suffix is covered; the exact three-cell word uses its full
outgoing border and a longer word uses its own bounded fourth coefficient. -/
theorem no_literal_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,14] ++ T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  cases T with
  | nil =>
      have h0 := hE 0 (by decide)
      rw [hroot] at h0
      exact no_exact_three (Q 1) h0
  | cons a T =>
      have ha : a ≤ 18 := (hE 0 (by decide)).1 a (by rw [hroot]; simp)
      have hp : HasPrefix prefixes0 (Q 0) :=
        ⟨[17,4,14,a],initial_mem ⟨a,by omega⟩,T,hroot⟩
      exact no_literal_prefixes Q hp hE

theorem no_original_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,14] ++ T)
    (hE : ∀ t, t < 23 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  apply no_literal_twenty_three Q T hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

/-- The independent original roots0,76,152 need not have equal words. -/
theorem first228_no_prefix17414 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,14] ++ T := by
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

#print axioms initial_mem
#print axioms short_window_checked
#print axioms no_exact_three
#print axioms phase21_cover
#print axioms no_literal_prefixes
#print axioms no_literal_twenty_three
#print axioms no_original_twenty_three
#print axioms first228_no_prefix17414
end N228RootPrefix17414
