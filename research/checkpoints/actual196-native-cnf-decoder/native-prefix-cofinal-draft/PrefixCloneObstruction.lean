import CofinalRankExact
import ActualPrefixSupply
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem run_stays_nonexceptional (a : Fin 223) (xs : List Nat)
    (ha : ¬ exceptional a) (hx : ∀ q ∈ xs, q<19) :
    ¬ exceptional (compact.run a xs) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons q qs ih =>
    have hq := hx q (by simp)
    have h0 : a≠0 := fun h => ha (Or.inl h)
    have h1 : a≠1 := fun h => ha (Or.inr (Or.inl h))
    rw [DFA.run_cons]
    exact ih _ ((step_cert a ⟨q,hq⟩).1 ⟨h0,h1⟩) (fun t ht => hx t (by simp [ht]))

theorem valid_long_run_nonexceptional (x : Nat) (xs : List Nat) (hx : 0<x)
    (hL : 1<(x::xs).length) (h : ∀ q ∈ x::xs, q<19) :
    ¬ exceptional (compact.run compact.start (x::xs)) := by
  cases xs with
  | nil => simp at hL
  | cons y ys =>
    have hx' := h x (by simp)
    have hy := h y (by simp)
    have hfirst := (step_cert 0 ⟨x,hx'⟩).2 ⟨rfl,hx⟩
    have hsecond := (step_cert (compact.step 0 x) ⟨y,hy⟩).1 hfirst
    rw [DFA.run_cons,DFA.run_cons]
    exact run_stays_nonexceptional _ ys hsecond (fun q hq => h q (by simp [hq]))

/-- Any finite exact-prefix exceptions to this selected transition skeleton,
    of any size, cannot rescue an original passing repair. In fact the
    terminal language need only depend on the base state beyond a finite
    prefix length; permanent richer observers are not ruled out. -/
theorem no_finite_prefix_language_repair {K : Nat} (M : DFA K) (B : Nat)
    (hobs : TailLanguageRefines compact M B) : checkSparseRepair M = false := by
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hsub : Includes M compact :=
      fun w hw => (compact_language w).2 ((learner_maximal M).1 h.2.2 w hw)
    obtain ⟨t,ht⟩ := actual_long_pairs (max B 1)
    let w := actualWord t
    have hw : (max B 1)<w.pairs.length := ht
    have hB : B≤w.pairs.length := Nat.le_trans (Nat.le_max_left B 1) (Nat.le_of_lt hw)
    have hL : 1<w.pairs.length := Nat.lt_of_le_of_lt (Nat.le_max_right B 1) hw
    have hc : CenterValid w.center :=
      fold_center_valid _ _ (actual_admissible t)
    have hcoeff : ∀ q∈w.pairs, q<19 := fold_pairs_lt _ _ (actual_admissible t)
    obtain ⟨x,xs,hxs,hx⟩ := fold_head_positive _ _ (actual_admissible t) (show 0<w.pairs.length from Nat.lt_trans (by decide : 0<1) hL)
    have hxs' : w.pairs=x::xs := hxs
    have hex : ¬ exceptional (compact.run compact.start w.pairs) := by
      rw [hxs']
      apply valid_long_run_nonexceptional _ _ hx
      · rw [←hxs']; exact hL
      · rw [←hxs']; exact hcoeff
    let c := cellOf compact w hc
    have hC : rankCell c<rankLimit := cover_cert c.1 c.2 hex
    have hacc : LongAccepted compact M B c := by
      refine ⟨w,hB,rfl,?_,actual_accepts_every M h.1 h.2.1 t⟩
      exact (slot_code w.center hc).symm
    exact False.elim (cofinal_rank_blocks compact M B rankCell rankLimit h.1 h.2.1
      hsub hobs exact_rank_condition c hC hacc)

theorem no_finite_prefix_repair {K : Nat} (M : DFA K) (B : Nat)
    (hobs : TailRefines compact M B) : checkSparseRepair M = false :=
  no_finite_prefix_language_repair M B (tail_state_language compact M B hobs)

theorem no_finite_clone_overlay {K : Nat} (M : DFA K) (B : Nat) (f : Fin 223 → Fin K)
    (h : ∀ xs : List Nat, B≤xs.length → M.run M.start xs = f (compact.run compact.start xs)) :
    checkSparseRepair M = false :=
  no_finite_prefix_repair M B (eventual_state_refines compact M B f h)

/-- Arbitrary finite language edits to any terminal relabeling of this
    skeleton do not help, even if the implementing DFA keeps extra
    permanent internal states. -/
theorem no_finite_terminal_overlay_exceptions {K : Nat} (M : DFA K) (B : Nat)
    (F : Fin 223 → Option Nat → Bool)
    (h : ∀ w : Word, B≤w.pairs.length →
      (M.accepts w ↔ F (compact.run compact.start w.pairs) w.center = true)) :
    checkSparseRepair M = false := by
  apply no_finite_prefix_language_repair M B
  intro u v hu hv he hc
  rw [h u hu,h v hv,he,hc]
#print axioms no_finite_terminal_overlay_exceptions
#print axioms run_stays_nonexceptional
#print axioms valid_long_run_nonexceptional
#print axioms no_finite_prefix_language_repair
#print axioms no_finite_prefix_repair
#print axioms no_finite_clone_overlay
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
