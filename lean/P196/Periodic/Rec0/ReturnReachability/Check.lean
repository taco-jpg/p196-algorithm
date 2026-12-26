import P196.Periodic.Rec0.ReturnReachability.Numerical

/-! Executable finite certificates for one actual protected rec0 trajectory.
Each successful traversal computes one physical wordStep per transition.
Every row, including both endpoints, is checked as a complete template.
Numerical/literal equivalence and all-time safety are imported unchanged.
No concrete accepted certificate is supplied here. -/
namespace P8ReturnReachability.TraceCheck
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def extractCentre (P : List Nat) : List Nat :=
  (P.drop 59).take (P.length - 118)

def guardB (t : Fin 8) (P : List Nat) : Bool :=
  let D := extractCentre P
  D.all (fun v => decide (v ≤ 18)) && decide (P = template t 1 D)

theorem guardB_sound (t : Fin 8) (P : List Nat)
    (h : guardB t P = true) :
    ∃ D : List Nat, (∀ v ∈ D, v ≤ 18) ∧ P = template t 1 D := by
  unfold guardB at h
  dsimp only at h
  obtain ⟨hb, he⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨extractCentre P, ?_, of_decide_eq_true he⟩
  intro v hv
  exact of_decide_eq_true (List.all_eq_true.mp hb v hv)

/-- Check this row, then advance once. A successful length-n run checks
n+1 rows and returns the actual endpoint; failure stops immediately. -/
def run : Nat → Fin 8 → List Nat → Option (List Nat)
  | 0, t, P => if guardB t P = true then some P else none
  | n + 1, t, P =>
      if guardB t P = true then run n (nextPhase t) (wordStep P) else none

private theorem wordIter_step_start (P : List Nat) (n : Nat) :
    wordIter n (wordStep P) = wordIter (n + 1) P := by
  simpa only [Nat.add_comm 1 n, wordIter] using (wordIter_add P 1 n).symm

private theorem phaseIter_step_start (t : Fin 8) (n : Nat) :
    phaseIter (nextPhase t) n = phaseIter t (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change nextPhase (phaseIter (nextPhase t) n) =
        nextPhase (phaseIter t (n + 1))
      exact congrArg nextPhase ih

theorem run_sound (n : Nat) (t : Fin 8) (P Q : List Nat)
    (h : run n t P = some Q) :
    Q = wordIter n P ∧
      ∀ i : Nat, i ≤ n → guardB (phaseIter t i) (wordIter i P) = true := by
  induction n generalizing t P Q with
  | zero =>
      simp only [run] at h
      split at h
      next hguard =>
        have hPQ : P = Q := Option.some.inj h
        subst Q
        refine ⟨rfl, ?_⟩
        intro i hi
        have hi0 : i = 0 := by omega
        subst i
        simpa only [phaseIter, wordIter] using hguard
      next hguard => cases h
  | succ n ih =>
      simp only [run] at h
      split at h
      next hguard =>
        obtain ⟨hQ, hguards⟩ := ih (nextPhase t) (wordStep P) Q h
        refine ⟨hQ.trans (wordIter_step_start P n), ?_⟩
        intro i hi
        cases i with
        | zero => simpa only [phaseIter, wordIter] using hguard
        | succ i =>
            have hg := hguards i (by omega)
            simpa only [phaseIter_step_start, wordIter_step_start] using hg
      next hguard => cases h

theorem traceShield_of_run (q T : Nat) (C Q : List Nat)
    (h : run T 0 (template 0 q C) = some Q) :
    TraceShield q T C := by
  have hg := (run_sound T 0 (template 0 q C) Q h).2
  intro n hn
  exact guardB_sound
    (phaseIter 0 n) (wordIter n (template 0 q C)) (hg n hn)

def checkB (q T e : Nat) (C : List Nat) : Bool :=
  decide (0 < T ∧ 0 < q + e ∧ C.reverse = C) &&
    (C.all (fun v => decide (v ≤ 18)) &&
      (match run T 0 (template 0 q C) with
       | none => false
       | some Q => decide (val 10 Q = val 10 (template 0 (q + e) C))))

theorem checked_certificate (q T e : Nat) (C : List Nat)
    (hchecked : checkB q T e C = true) :
    TraceShield q T C ∧
      wordIter T (template 0 q C) = template 0 (q + e) C ∧
      (8 ∣ T ∧ T = 80 * e) ∧
      0 < val 10 (template 0 q C) ∧ Lychrel 10 (val 10 (template 0 q C)) := by
  unfold checkB at hchecked
  obtain ⟨hp, hrest⟩ := Bool.and_eq_true_iff.mp hchecked
  have hparams : 0 < T ∧ 0 < q + e ∧ C.reverse = C :=
    of_decide_eq_true hp
  obtain ⟨hb, hclose⟩ := Bool.and_eq_true_iff.mp hrest
  have hC : ∀ v ∈ C, v ≤ 18 := by
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp hb v hv)
  cases hrun : run T 0 (template 0 q C) with
  | none => simp [hrun] at hclose
  | some Q =>
      have hvalue : val 10 Q = val 10 (template 0 (q + e) C) :=
        of_decide_eq_true (by simpa only [hrun] using hclose)
      have hfinish := (run_sound T 0 (template 0 q C) Q hrun).1
      have htrace := traceShield_of_run q T C Q hrun
      have hnum : orbit 10 (val 10 (template 0 q C)) T =
          val 10 (template 0 (q + e) C) := by
        rw [P8UniversalPump.orbit_wordIter, ← hfinish]
        exact hvalue
      have hraw :=
        (protected_numeric_return_iff_raw_return T q e C hC hparams.2.2
          (htrace T (Nat.le_refl T)) hparams.2.1).mp hnum
      have hcert :=
        trace_numeric_return_certificate q T e C hC
          hparams.2.2 htrace hparams.2.1 hparams.1 hnum
      exact ⟨htrace, hraw, hcert⟩

/-- Removing the complete one-tile frame recovers the centre exactly.
This includes the empty-centre case. -/
theorem extractCentre_template (t : Fin 8) (D : List Nat) :
    extractCentre (template t 1 D) = D := by
  let p := cap t ++ rp (tile t) 1
  let r := rp (tile t).reverse 1 ++ (cap t).reverse
  have hp : p.length = 59 := by
    dsimp only [p]
    simp only [List.length_append, length_rp,
      (phase_bounds t).1, (phase_bounds t).2.1] <;> omega
  have hr : r.length = 59 := by
    dsimp only [r]
    simp only [List.length_append, length_rp, List.length_reverse,
      (phase_bounds t).1, (phase_bounds t).2.1] <;> omega
  have hframe : template t 1 D = p ++ D ++ r := by
    simp only [template, p, r, List.append_assoc]
  have hlength : (p ++ D ++ r).length - 118 = D.length := by
    simp only [List.length_append, hp, hr] <;> omega
  simp only [extractCentre, hframe, hlength]
  rw [← hp]
  simp only [List.append_assoc, List.drop_left, List.take_left]

/-- Every bounded one-tile template passes its phase guard. -/
theorem guardB_complete (t : Fin 8) (D : List Nat)
    (hD : ∀ v ∈ D, v ≤ 18) :
    guardB t (template t 1 D) = true := by
  unfold guardB
  simp only [extractCentre_template]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro v hv
    simpa only [decide_eq_true_eq] using hD v hv
  · simp

/-- If every actual state through time n passes its guard, the runner
returns exactly the actual time-n word. Both endpoint guards are included. -/
theorem run_complete (n : Nat) (t : Fin 8) (P : List Nat)
    (hguards : ∀ i : Nat, i ≤ n →
      guardB (phaseIter t i) (wordIter i P) = true) :
    run n t P = some (wordIter n P) := by
  induction n generalizing t P with
  | zero =>
      have hzero : guardB t P = true := by
        simpa only [phaseIter, wordIter] using
          hguards 0 (Nat.le_refl 0)
      simp only [run, if_pos hzero, wordIter]
  | succ n ih =>
      have hzero : guardB t P = true := by
        simpa only [phaseIter, wordIter] using
          hguards 0 (Nat.zero_le (n + 1))
      have hrest : ∀ i : Nat, i ≤ n →
          guardB (phaseIter (nextPhase t) i)
            (wordIter i (wordStep P)) = true := by
        intro i hi
        rw [phaseIter_step_start, wordIter_step_start]
        exact hguards (i + 1) (by omega)
      rw [run, if_pos hzero]
      simpa only [wordIter_step_start] using
        ih (nextPhase t) (wordStep P) hrest

/-- The executable runner accepts every actual finite TraceShield,
without requiring a universal RawShield or positive displayed reserve. -/
theorem run_of_traceShield (q T : Nat) (C : List Nat)
    (htrace : TraceShield q T C) :
    run T 0 (template 0 q C) =
      some (wordIter T (template 0 q C)) := by
  apply run_complete
  intro n hn
  obtain ⟨D, hD, heq⟩ := htrace n hn
  rw [heq]
  exact guardB_complete (phaseIter 0 n) D hD

/-- Every protected complete return satisfying the explicit certificate
parameters is accepted by the unchanged executable checker. -/
theorem checkB_complete (q T e : Nat) (C : List Nat)
    (hT : 0 < T) (htarget : 0 < q + e)
    (hC : ∀ v ∈ C, v ≤ 18) (hsym : C.reverse = C)
    (htrace : TraceShield q T C)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C) :
    checkB q T e C = true := by
  have hb : C.all (fun v => decide (v ≤ 18)) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    simpa only [decide_eq_true_eq] using hC v hv
  have hrun := run_of_traceShield q T C htrace
  simp [checkB, hT, htarget, hsym, hb, hrun, hret]

/-- Exact acceptance criterion. Numerical endpoint comparison introduces
no false positives or false negatives within this protected-return class. -/
theorem checkB_iff (q T e : Nat) (C : List Nat) :
    checkB q T e C = true ↔
      0 < T ∧ 0 < q + e ∧ (∀ v ∈ C, v ≤ 18) ∧
        C.reverse = C ∧ TraceShield q T C ∧
        wordIter T (template 0 q C) = template 0 (q + e) C := by
  constructor
  · intro h
    have hcert := checked_certificate q T e C h
    unfold checkB at h
    obtain ⟨hp, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hparams : 0 < T ∧ 0 < q + e ∧ C.reverse = C :=
      of_decide_eq_true hp
    have hb := (Bool.and_eq_true_iff.mp hrest).1
    have hC : ∀ v ∈ C, v ≤ 18 := by
      intro v hv
      exact of_decide_eq_true (List.all_eq_true.mp hb v hv)
    exact ⟨hparams.1, hparams.2.1, hC, hparams.2.2,
      hcert.1, hcert.2.1⟩
  · rintro ⟨hT, htarget, hC, hsym, htrace, hret⟩
    exact checkB_complete q T e C
      hT htarget hC hsym htrace hret

#print axioms guardB_sound
#print axioms run_sound
#print axioms traceShield_of_run
#print axioms checked_certificate
#print axioms extractCentre_template
#print axioms guardB_complete
#print axioms run_complete
#print axioms run_of_traceShield
#print axioms checkB_complete
#print axioms checkB_iff
end P8ReturnReachability.TraceCheck

