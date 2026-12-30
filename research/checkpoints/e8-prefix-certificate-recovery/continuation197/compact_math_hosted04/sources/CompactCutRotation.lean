import CompactCheck

/-!
All-cut rotation of the original flagged compact computation.
The finite donor identity below is an unexecuted kernel-decision obligation.
This source supplies no witness and has not been compiled.
-/
namespace Rec0Rotation.CompactCutRotation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def cutShift (u : Fin 20) : Nat := (44 * u.val) % 80

def flaggedRun (u n : Nat) (x : List Nat × Bool) : List Nat × Bool :=
  let r := compactRun u x.1 n
  (r.1, x.2 && r.2)

def forward (u : Fin 20) : List Nat × Bool → List Nat × Bool :=
  flaggedRun 0 (cutShift u)

def backward (u : Fin 20) : List Nat × Bool → List Nat × Bool :=
  flaggedRun u.val (80 - cutShift u)

private theorem donorPort_rotation_cut00 :
    ∀ t : Fin 80,
      donorPort (0 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (0 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut01 :
    ∀ t : Fin 80,
      donorPort (1 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (1 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut02 :
    ∀ t : Fin 80,
      donorPort (2 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (2 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut03 :
    ∀ t : Fin 80,
      donorPort (3 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (3 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut04 :
    ∀ t : Fin 80,
      donorPort (4 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (4 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut05 :
    ∀ t : Fin 80,
      donorPort (5 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (5 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut06 :
    ∀ t : Fin 80,
      donorPort (6 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (6 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut07 :
    ∀ t : Fin 80,
      donorPort (7 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (7 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut08 :
    ∀ t : Fin 80,
      donorPort (8 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (8 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut09 :
    ∀ t : Fin 80,
      donorPort (9 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (9 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut10 :
    ∀ t : Fin 80,
      donorPort (10 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (10 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut11 :
    ∀ t : Fin 80,
      donorPort (11 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (11 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut12 :
    ∀ t : Fin 80,
      donorPort (12 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (12 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut13 :
    ∀ t : Fin 80,
      donorPort (13 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (13 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut14 :
    ∀ t : Fin 80,
      donorPort (14 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (14 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut15 :
    ∀ t : Fin 80,
      donorPort (15 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (15 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut16 :
    ∀ t : Fin 80,
      donorPort (16 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (16 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut17 :
    ∀ t : Fin 80,
      donorPort (17 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (17 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut18 :
    ∀ t : Fin 80,
      donorPort (18 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (18 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation_cut19 :
    ∀ t : Fin 80,
      donorPort (19 : Fin 20).val t.val =
        donorPort 0 ((t.val + cutShift (19 : Fin 20)) % 80) := by
  decide +kernel

private theorem donorPort_rotation :
    ∀ u : Fin 20, ∀ t : Fin 80,
      donorPort u.val t.val = donorPort 0 ((t.val + cutShift u) % 80) := by
  intro u0
  refine Fin.cases donorPort_rotation_cut00 ?_ u0
  intro u1
  refine Fin.cases donorPort_rotation_cut01 ?_ u1
  intro u2
  refine Fin.cases donorPort_rotation_cut02 ?_ u2
  intro u3
  refine Fin.cases donorPort_rotation_cut03 ?_ u3
  intro u4
  refine Fin.cases donorPort_rotation_cut04 ?_ u4
  intro u5
  refine Fin.cases donorPort_rotation_cut05 ?_ u5
  intro u6
  refine Fin.cases donorPort_rotation_cut06 ?_ u6
  intro u7
  refine Fin.cases donorPort_rotation_cut07 ?_ u7
  intro u8
  refine Fin.cases donorPort_rotation_cut08 ?_ u8
  intro u9
  refine Fin.cases donorPort_rotation_cut09 ?_ u9
  intro u10
  refine Fin.cases donorPort_rotation_cut10 ?_ u10
  intro u11
  refine Fin.cases donorPort_rotation_cut11 ?_ u11
  intro u12
  refine Fin.cases donorPort_rotation_cut12 ?_ u12
  intro u13
  refine Fin.cases donorPort_rotation_cut13 ?_ u13
  intro u14
  refine Fin.cases donorPort_rotation_cut14 ?_ u14
  intro u15
  refine Fin.cases donorPort_rotation_cut15 ?_ u15
  intro u16
  refine Fin.cases donorPort_rotation_cut16 ?_ u16
  intro u17
  refine Fin.cases donorPort_rotation_cut17 ?_ u17
  intro u18
  refine Fin.cases donorPort_rotation_cut18 ?_ u18
  intro u19
  refine Fin.cases donorPort_rotation_cut19 ?_ u19
  intro u20
  exact Fin.elim0 u20

private theorem cutShift_lt (u : Fin 20) : cutShift u < 80 :=
  Nat.mod_lt _ (by decide)

private theorem cutShift_phase (u : Fin 20) : cutShift u % 4 = 0 := by
  dsimp [cutShift]
  omega

private theorem compactStep_shift (s : Nat) (hs : s % 4 = 0)
    (t : Nat) (p : W20Spatial.Port) (C : List Nat) :
    compactStep (s+t) p C = compactStep t p C := by
  simp only [compactStep,
    show (s+t)%4 = t%4 by omega,
    show (s+t)%2 = t%2 by omega]

private theorem compactOK_shift (s : Nat) (hs : s % 4 = 0)
    (t : Nat) (p : W20Spatial.Port) (C : List Nat) :
    compactOK (s+t) p C = compactOK t p C := by
  simp only [compactOK, show (s+t)%4 = t%4 by omega]

private theorem compactRun_shift (u v s n : Nat) (hs : s % 4 = 0)
    (hp : ∀ t, t < n → donorPort u (s+t) = donorPort v t)
    (C : List Nat) (k : Nat) (hk : k ≤ n) :
    compactRun u C (s+k) =
      let a := compactRun u C s
      let b := compactRun v a.1 k
      (b.1, a.2 && b.2) := by
  let a := compactRun u C s
  change compactRun u C (s+k) =
    ((compactRun v a.1 k).1, a.2 && (compactRun v a.1 k).2)
  revert hk
  induction k with
  | zero =>
    intro _
    change a = (a.1, a.2 && true)
    apply Prod.ext
    · rfl
    · change a.2 = (a.2 && true)
      cases a.2 <;> rfl
  | succ k ih =>
    intro hk
    have hprior := ih (by omega)
    have hport := hp k (by omega)
    let b := compactRun v a.1 k
    change
      (compactStep (s+k) (donorPort u (s+k))
          (compactRun u C (s+k)).1,
        (compactRun u C (s+k)).2 &&
          compactOK (s+k) (donorPort u (s+k))
            (compactRun u C (s+k)).1) =
      (compactStep k (donorPort v k) b.1,
        a.2 && (b.2 && compactOK k (donorPort v k) b.1))
    simp only [hprior]
    change
      (compactStep (s+k) (donorPort u (s+k)) b.1,
        (a.2 && b.2) && compactOK (s+k) (donorPort u (s+k)) b.1) =
      (compactStep k (donorPort v k) b.1,
        a.2 && (b.2 && compactOK k (donorPort v k) b.1))
    simp only [hport, compactStep_shift s hs, compactOK_shift s hs]
    apply Prod.ext
    · rfl
    · change
        ((a.2 && b.2) && compactOK k (donorPort v k) b.1) =
        (a.2 && (b.2 && compactOK k (donorPort v k) b.1))
      cases a.2 <;> cases b.2 <;> rfl

private theorem forward_ports (u : Fin 20) (t : Nat)
    (ht : t < 80 - cutShift u) :
    donorPort 0 (cutShift u+t) = donorPort u.val t := by
  have hs := cutShift_lt u
  have h := donorPort_rotation u ⟨t, by omega⟩
  change donorPort u.val t = donorPort 0 ((t+cutShift u)%80) at h
  have he : (t+cutShift u)%80 = cutShift u+t := by omega
  simpa only [he] using h.symm

private theorem backward_ports (u : Fin 20) (t : Nat)
    (ht : t < cutShift u) :
    donorPort u.val (80-cutShift u+t) = donorPort 0 t := by
  have hs := cutShift_lt u
  have h := donorPort_rotation u ⟨80-cutShift u+t, by omega⟩
  change donorPort u.val (80-cutShift u+t) =
    donorPort 0 (((80-cutShift u+t)+cutShift u)%80) at h
  have he : ((80-cutShift u+t)+cutShift u)%80 = t := by omega
  simpa only [he] using h

private theorem run_zero_split (u : Fin 20) (C : List Nat) :
    compactRun 0 C 80 =
      let a := compactRun 0 C (cutShift u)
      let b := compactRun u.val a.1 (80-cutShift u)
      (b.1, a.2 && b.2) := by
  have hs := cutShift_lt u
  have h := compactRun_shift 0 u.val (cutShift u) (80-cutShift u)
    (cutShift_phase u) (forward_ports u) C (80-cutShift u) (Nat.le_refl _)
  simpa only [show cutShift u+(80-cutShift u)=80 by omega] using h

private theorem run_cut_split (u : Fin 20) (C : List Nat) :
    compactRun u.val C 80 =
      let b := compactRun u.val C (80-cutShift u)
      let a := compactRun 0 b.1 (cutShift u)
      (a.1, b.2 && a.2) := by
  have hs := cutShift_lt u
  have hp := cutShift_phase u
  have h := compactRun_shift u.val 0 (80-cutShift u) (cutShift u)
    (by omega) (backward_ports u) C (cutShift u) (Nat.le_refl _)
  simpa only [show (80-cutShift u)+cutShift u=80 by omega] using h

/-- Exact factorization F0 = B_u composed with A_u, including the input flag. -/
theorem flagged_zero_factorization (u : Fin 20) (x : List Nat × Bool) :
    flaggedRun 0 80 x = backward u (forward u x) := by
  rcases x with ⟨C, b⟩
  cases b <;>
    simp only [flaggedRun, forward, backward, run_zero_split u,
      Bool.false_and, Bool.true_and]

/-- Exact factorization Fu = A_u composed with B_u. At u=0, B_u has length80. -/
theorem flagged_cut_factorization (u : Fin 20) (x : List Nat × Bool) :
    flaggedRun u.val 80 x = forward u (backward u x) := by
  rcases x with ⟨C, b⟩
  cases b <;>
    simp only [flaggedRun, forward, backward, run_cut_split u,
      Bool.false_and, Bool.true_and]

/-- The actual prefix map intertwines the full flagged laps. -/
theorem forward_intertwines (u : Fin 20) (x : List Nat × Bool) :
    flaggedRun u.val 80 (forward u x) = forward u (flaggedRun 0 80 x) := by
  calc
    flaggedRun u.val 80 (forward u x) =
        forward u (backward u (forward u x)) :=
      flagged_cut_factorization u (forward u x)
    _ = forward u (flaggedRun 0 80 x) :=
      congrArg (forward u) (flagged_zero_factorization u x).symm

/-- The complementary original prefix gives the reverse intertwining. -/
theorem backward_intertwines (u : Fin 20) (x : List Nat × Bool) :
    flaggedRun 0 80 (backward u x) = backward u (flaggedRun u.val 80 x) := by
  calc
    flaggedRun 0 80 (backward u x) =
        backward u (forward u (backward u x)) :=
      flagged_zero_factorization u (backward u x)
    _ = backward u (flaggedRun u.val 80 x) :=
      congrArg (backward u) (flagged_cut_factorization u x).symm

private theorem check_iff_fixed (u : Nat) (C : List Nat) :
    compactCheck u C = true ↔ flaggedRun u 80 (C, true) = (C, true) := by
  let r := compactRun u C 80
  change (r.2 && decide (r.1=C)) = true ↔
    (r.1, true && r.2) = (C, true)
  simp only [Bool.true_and, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩

private theorem prefix_flag_true (u n : Nat) (C : List Nat) (hn : n ≤ 80)
    (h : compactCheck u C = true) : (compactRun u C n).2 = true := by
  have h80 : (compactRun u C 80).2 = true := by
    have hh := h
    simp only [compactCheck, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1
  exact (compactRun_snd u C n).mpr
    (fun j hj => (compactRun_snd u C 80).mp h80 j (by omega))

private theorem transfer_of_intertwining (u v n : Nat) (hn : n ≤ 80)
    (he : ∀ x : List Nat × Bool,
      flaggedRun v 80 (flaggedRun u n x) =
        flaggedRun u n (flaggedRun u 80 x))
    (C : List Nat) (h : compactCheck u C = true) :
    compactCheck v (compactRun u C n).1 = true := by
  let D := (compactRun u C n).1
  have hf := prefix_flag_true u n C hn h
  have hp : flaggedRun u n (C, true) = (D, true) := by
    simp only [flaggedRun, Bool.true_and, hf, D]
  have hc := (check_iff_fixed u C).mp h
  apply (check_iff_fixed v D).mpr
  calc
    flaggedRun v 80 (D, true) =
        flaggedRun v 80 (flaggedRun u n (C, true)) := by rw [hp]
    _ = flaggedRun u n (flaggedRun u 80 (C, true)) := he (C, true)
    _ = flaggedRun u n (C, true) := congrArg (flaggedRun u n) hc
    _ = (D, true) := hp

/-- A zero-cut fixed certificate transfers at its actual s(u)-step core.
The prefix flag follows from the original successful certificate. -/
theorem compactCheck_zero_to_cut (u : Fin 20) (C : List Nat)
    (h : compactCheck 0 C = true) :
    compactCheck u.val (compactRun 0 C (cutShift u)).1 = true := by
  exact transfer_of_intertwining 0 u.val (cutShift u)
    (Nat.le_of_lt (cutShift_lt u)) (forward_intertwines u) C h

/-- The converse uses 80-s(u) original steps at cut u, not s(u). -/
theorem compactCheck_cut_to_zero (u : Fin 20) (C : List Nat)
    (h : compactCheck u.val C = true) :
    compactCheck 0 (compactRun u.val C (80-cutShift u)).1 = true := by
  exact transfer_of_intertwining u.val 0 (80-cutShift u)
    (Nat.sub_le _ _) (backward_intertwines u) C h

/-- Fixed-certificate existence is equivalent at every original donor cut.
This is an existence equivalence and supplies no positive witness. -/
theorem compactCheck_zero_exists_iff_cut (u : Fin 20) :
    (∃ C : List Nat, compactCheck 0 C = true) ↔
      ∃ D : List Nat, compactCheck u.val D = true := by
  constructor
  · rintro ⟨C, h⟩
    exact ⟨(compactRun 0 C (cutShift u)).1, compactCheck_zero_to_cut u C h⟩
  · rintro ⟨C, h⟩
    exact ⟨(compactRun u.val C (80-cutShift u)).1, compactCheck_cut_to_zero u C h⟩

end Rec0Rotation.CompactCutRotation
