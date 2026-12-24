import P196.P8ReturnReachability.Numerical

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
  obtain ⟨hb, he⟩ := Bool.and_eq_true.mp h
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
  obtain ⟨hp, hrest⟩ := Bool.and_eq_true.mp hchecked
  have hparams : 0 < T ∧ 0 < q + e ∧ C.reverse = C :=
    of_decide_eq_true hp
  obtain ⟨hb, hclose⟩ := Bool.and_eq_true.mp hrest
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

#print axioms guardB_sound
#print axioms run_sound
#print axioms traceShield_of_run
#print axioms checked_certificate
end P8ReturnReachability.TraceCheck
