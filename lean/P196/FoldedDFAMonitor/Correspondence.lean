import P196.Drafts.Misc.Agent104DFABadMonitor

/-! Exact semantics of the existing four-state safety monitor.
Original monitor, transducer, alphabet, and DFA definitions are unchanged.
No DFA witness or P196 conclusion is supplied. -/
namespace Agent104.DFASafety
open FoldedDecimal Agent107.FoldedTransducer
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace MonitorProof

def centerHolds (P : Nat → Prop) : Option Nat → Prop
  | none => True
  | some v => P v

theorem all_cons_iff (P : Nat → Prop) (x : Nat) (xs : List Nat) :
    (∀ a ∈ x :: xs, P a) ↔ P x ∧ ∀ a ∈ xs, P a := by
  constructor
  · intro h
    exact ⟨h x (List.mem_cons.mpr (Or.inl rfl)),
      fun a ha => h a (List.mem_cons.mpr (Or.inr ha))⟩
  · rintro ⟨hx, ht⟩ a ha
    rcases List.mem_cons.mp ha with he | he
    · cases he
      exact hx
    · exact ht a he

theorem run_m1_cases (xs : List Nat) :
    runMonitorFrom .m1 xs = .m1 ∨ runMonitorFrom .m1 xs = .m3 := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons q qs ih =>
      change runMonitorFrom (monitorStep .m1 q) qs = .m1 ∨
        runMonitorFrom (monitorStep .m1 q) qs = .m3
      by_cases hq : q ≤ 9
      · simpa only [monitorStep, if_pos hq] using ih
      · right
        simp only [monitorStep, if_neg hq, runMonitorFrom_m3]

theorem run_m2_cases (xs : List Nat) :
    runMonitorFrom .m2 xs = .m2 ∨ runMonitorFrom .m2 xs = .m3 := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons q qs ih =>
      change runMonitorFrom (monitorStep .m2 q) qs = .m2 ∨
        runMonitorFrom (monitorStep .m2 q) qs = .m3
      by_cases hq : q = 0 ∨ q = 11
      · simpa only [monitorStep, if_pos hq] using ih
      · right
        simp only [monitorStep, if_neg hq, runMonitorFrom_m3]

theorem run_cons_low (x : Nat) (xs : List Nat) :
    runMonitor (x :: xs) = .m1 ↔ x ≤ 9 ∧ allLow xs = true := by
  change runMonitorFrom (monitorStep .m0 x) xs = .m1 ↔ _
  by_cases hx : x ≤ 9
  · simp only [monitorStep, if_pos hx, runMonitorFrom_m1_iff_allLow,
      hx, true_and]
  · by_cases he : x = 11
    · rcases run_m2_cases xs with hm | hm <;>
        simp [monitorStep, hx, he, hm]
    · simp [monitorStep, hx, he]

theorem run_cons_exceptional (x : Nat) (xs : List Nat) :
    runMonitor (x :: xs) = .m2 ↔ x = 11 ∧ allExceptional xs = true := by
  change runMonitorFrom (monitorStep .m0 x) xs = .m2 ↔ _
  by_cases hx : x ≤ 9
  · have he : x ≠ 11 := by omega
    rcases run_m1_cases xs with hm | hm <;>
      simp [monitorStep, hx, he, hm]
  · by_cases he : x = 11
    · simp only [monitorStep, if_neg hx, if_pos he,
        runMonitorFrom_m2_iff_allExceptional, he, true_and]
    · simp [monitorStep, hx, he]

theorem run_cons_ne_initial (x : Nat) (xs : List Nat) :
    runMonitor (x :: xs) ≠ .m0 := by
  change runMonitorFrom (monitorStep .m0 x) xs ≠ .m0
  by_cases hx : x ≤ 9
  · rcases run_m1_cases xs with hm | hm <;>
      simp [monitorStep, hx, hm]
  · by_cases he : x = 11
    · rcases run_m2_cases xs with hm | hm <;>
        simp [monitorStep, hx, he, hm]
    · simp [monitorStep, hx, he]

theorem badTerminal_noninitial_iff (m : MonitorState) (c : Option Nat)
    (hm : m ≠ .m0) :
    badTerminal m c = true ↔
      (m = .m1 ∧ centerHolds (fun v => v ≤ 9) c) ∨
      (m = .m2 ∧ centerHolds (fun v => v = 0) c) := by
  cases m <;> cases c <;>
    simp_all [badTerminal, terminalApplicable, centerHolds]

theorem badTerminal_cons_iff (x : Nat) (xs : List Nat) (c : Option Nat) :
    badTerminal (runMonitor (x :: xs)) c = true ↔
      (x ≤ 9 ∧ (∀ a ∈ xs, a ≤ 9) ∧ centerHolds (fun v => v ≤ 9) c) ∨
      (x = 11 ∧ (∀ a ∈ xs, a = 0 ∨ a = 11) ∧
        centerHolds (fun v => v = 0) c) := by
  rw [badTerminal_noninitial_iff _ _ (run_cons_ne_initial x xs),
    run_cons_low, run_cons_exceptional]
  simp only [allLow, allExceptional, List.all_eq_true, decide_eq_true_eq,
    and_assoc]

theorem terminalApplicable_initial_some (v : Nat) (hv : 0 < v) :
    terminalApplicable .m0 (some v) = true := by
  cases v with
  | zero => omega
  | succ v => rfl

/-- Symmetry transfers a property of the folded half and actual center
to every coefficient of the complete admissible finite word. -/
theorem admissible_forall_fold (P : Nat → Prop) (L : Nat) (q : Nat → Nat)
    (hAd : Admissible L q) :
    (∀ i, i < L → P (q i)) ↔
      (∀ a ∈ List.ofFn (fun i : Fin (L / 2) => q i.val), P a) ∧
      centerHolds P (inputCenter L q) := by
  constructor
  · intro h
    constructor
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact h i.val (by have := i.isLt; omega)
    · unfold inputCenter
      split
      · trivial
      · exact h (L / 2) (by have := hAd.1; omega)
  · rintro ⟨hp, hc⟩ i hi
    by_cases hlow : i < L / 2
    · exact hp (q i) (List.mem_ofFn.mpr ⟨⟨i, hlow⟩, rfl⟩)
    · by_cases hmiddle : 2 * i + 1 = L
      · have hodd : ¬ L % 2 = 0 := by omega
        have hidx : i = L / 2 := by omega
        subst i
        simpa only [inputCenter, if_neg hodd, centerHolds] using hc
      · have href : L - 1 - i < L / 2 := by omega
        rw [hAd.2.2.2.1 i hi]
        exact hp (q (L - 1 - i))
          (List.mem_ofFn.mpr ⟨⟨L - 1 - i, href⟩, rfl⟩)

theorem admissible_inputCenter_valid (L : Nat) (q : Nat → Nat)
    (hAd : Admissible L q) :
    Agent107.FoldedDFA.Encoding.CenterValid (inputCenter L q) := by
  unfold inputCenter
  split
  · trivial
  · change q (L / 2) < 19 ∧ q (L / 2) % 2 = 0
    have hi : L / 2 < L := by have := hAd.1; omega
    exact ⟨by have := hAd.2.2.1 (L / 2) hi; omega,
      hAd.2.2.2.2 (L / 2) hi (by omega)⟩

theorem center_exceptional_iff (c : Option Nat)
    (hc : Agent107.FoldedDFA.Encoding.CenterValid c) :
    centerHolds (fun v => v = 0 ∨ v = 11) c ↔
      centerHolds (fun v => v = 0) c := by
  cases c with
  | none => rfl
  | some v =>
      change (v = 0 ∨ v = 11) ↔ v = 0
      have he : v % 2 = 0 := hc.2
      constructor
      · intro h
        rcases h with h | h
        · exact h
        · omega
      · exact Or.inl

theorem runMonitor_ofFn_succ (q : Nat → Nat) (k : Nat) :
    runMonitor (List.ofFn (fun i : Fin (k + 1) => q i.val)) =
      monitorStep (runMonitor (List.ofFn (fun i : Fin k => q i.val))) (q k) := by
  unfold runMonitor
  rw [ofFn_append_last q k, runMonitorFrom_append]
  rfl

end MonitorProof
open MonitorProof

/-- The original monitor recognizes exactly the original two forbidden
full-word patterns, including one-digit and optional-center boundaries. -/
theorem monitor_badWord_correspondence : monitorBadWordCorrespondence := by
  intro L q hAd
  cases hk : L / 2 with
  | zero =>
      have hL : L = 1 := by have := hAd.1; omega
      subst L
      change badTerminal .m0 (some (q 0)) = true ↔ BadWord 1 q
      have heven : q 0 % 2 = 0 :=
        hAd.2.2.2.2 0 (by decide) (by decide)
      have hnot11 : q 0 ≠ 11 := by omega
      have hlow : (∀ i, i < 1 → q i ≤ 9) ↔ q 0 ≤ 9 := by
        constructor
        · intro h
          exact h 0 (by decide)
        · intro h i hi
          have he : i = 0 := by omega
          simpa only [he] using h
      have hbad : BadWord 1 q ↔ q 0 ≤ 9 := by
        unfold BadWord
        rw [hlow]
        simp only [hnot11, false_and, or_false]
      rw [hbad]
      simp [badTerminal, terminalApplicable_initial_some (q 0) hAd.2.1]
  | succ k =>
      let xs : List Nat := List.ofFn (fun i : Fin k => q (i.val + 1))
      let c := inputCenter L q
      have hfold : List.ofFn (fun i : Fin (L / 2) => q i.val) = q 0 :: xs := by
        rw [hk, List.ofFn_succ]
        rfl
      have hlow :
          (∀ i, i < L → q i ≤ 9) ↔
          (q 0 ≤ 9 ∧ ∀ a ∈ xs, a ≤ 9) ∧
            centerHolds (fun v => v ≤ 9) c := by
        simpa only [hfold, all_cons_iff] using
          (admissible_forall_fold (fun v => v ≤ 9) L q hAd)
      have hexc :
          (∀ i, i < L → q i = 0 ∨ q i = 11) ↔
          ((q 0 = 0 ∨ q 0 = 11) ∧ ∀ a ∈ xs, a = 0 ∨ a = 11) ∧
            centerHolds (fun v => v = 0) c := by
        simpa only [hfold, all_cons_iff,
          center_exceptional_iff _ (admissible_inputCenter_valid L q hAd)] using
          (admissible_forall_fold (fun v => v = 0 ∨ v = 11) L q hAd)
      change badTerminal (runMonitor _) c = true ↔ BadWord L q
      simp only [hk] at hfold
      rw [hfold, badTerminal_cons_iff]
      unfold BadWord
      rw [hlow, hexc]
      constructor
      · rintro (h | h)
        · exact Or.inl ⟨⟨h.1, h.2.1⟩, h.2.2⟩
        · exact Or.inr ⟨h.1, ⟨⟨Or.inr h.1, h.2.1⟩, h.2.2⟩⟩
      · rintro (h | h)
        · exact Or.inl ⟨h.1.1, h.1.2, h.2⟩
        · exact Or.inr ⟨h.1, h.2.1.2, h.2.2⟩

#print axioms monitor_badWord_correspondence
end Agent104.DFASafety

