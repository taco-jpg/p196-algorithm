import P196.Periodic.Rec0.UniversalPump.Actual

/-! A raw pairword return at one sufficiently large reference width supplies
an all-width return and an ordinary decimal Lychrel certificate. The reference
hypothesis is an equality of lists, not merely equality of their values. No
returned centre or concrete certificate is asserted by this reduction. -/
namespace P8UniversalPump
open Agent120.Neutral LatticeBand

def wordStep (P : List Nat) : List Nat := pairs (digits 10 (val 10 P))

def wordIter : Nat → List Nat → List Nat
  | 0, P => P
  | n + 1, P => wordStep (wordIter n P)

def phaseIter (t : Fin 8) : Nat → Fin 8
  | 0 => t
  | n + 1 => nextPhase (phaseIter t n)

def coreIter (t : Fin 8) (C : List Nat) : Nat → List Nat
  | 0 => C
  | n + 1 => nextCore (phaseIter t n) (coreIter t C n)

theorem phaseIter_val (t : Fin 8) (n : Nat) :
    (phaseIter t n).val = (t.val + n) % 8 := by
  induction n with
  | zero => simp only [phaseIter, Nat.add_zero, Nat.mod_eq_of_lt t.isLt]
  | succ n ih =>
      change ((phaseIter t n).val + 1) % 8 = (t.val + (n + 1)) % 8
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]

theorem phaseIter_period (t : Fin 8) (T : Nat) (hT : 8 ∣ T) :
    phaseIter t T = t := by
  apply Fin.ext
  rw [phaseIter_val, Nat.add_mod, Nat.mod_eq_zero_of_dvd hT]
  simp only [Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt t.isLt]

theorem coreIter_bounded (t : Fin 8) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (n : Nat) :
    ∀ v ∈ coreIter t C n, v ≤ 18 := by
  induction n with
  | zero => exact hC
  | succ n ih => exact nextCore_bounded (phaseIter t n) (coreIter t C n) ih

theorem wordIter_add (P : List Nat) (m n : Nat) :
    wordIter (m + n) P = wordIter n (wordIter m P) := by
  induction n with
  | zero => simp only [Nat.add_zero, wordIter]
  | succ n ih =>
      rw [show m + (n + 1) = (m + n) + 1 by omega, wordIter, ih]
      rfl

/-- Each actual step consumes one exterior tile and puts its exact contribution
into the finite centre. The centre is independent of the remaining width. -/
theorem wordIter_template (t : Fin 8) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (n q : Nat) :
    wordIter n (template t (n + q) C) =
      template (phaseIter t n) q (coreIter t C n) := by
  induction n generalizing q with
  | zero => simp only [Nat.zero_add, wordIter, phaseIter, coreIter]
  | succ n ih =>
      rw [show n + 1 + q = n + (q + 1) by omega, wordIter, ih (q + 1)]
      exact actual_pair_step (phaseIter t n) q (coreIter t C n)
        (coreIter_bounded t C hC n)

theorem template_add_core (t : Fin 8) (q k : Nat) (C : List Nat) :
    template t (q + k) C =
      template t q (rp (tile t) k ++ C ++ rp (tile t).reverse k) := by
  have hlow := MovingWall.rp_add (tile t) q k
  have hhigh : rp (tile t).reverse (q + k) =
      rp (tile t).reverse k ++ rp (tile t).reverse q := by
    rw [Nat.add_comm q k, MovingWall.rp_add]
  simp only [template, hlow, hhigh, List.append_assoc]

/-- Cancellation is performed on the raw coefficient words. Numeric evaluation
of such words is not used as an injective operation. -/
theorem template_injective_core (t : Fin 8) (q : Nat) {C D : List Nat}
    (h : template t q C = template t q D) : C = D := by
  have h' :
      ((cap t ++ rp (tile t) q) ++ C) ++
          (rp (tile t).reverse q ++ (cap t).reverse) =
      ((cap t ++ rp (tile t) q) ++ D) ++
          (rp (tile t).reverse q ++ (cap t).reverse) := by
    simpa only [template, List.append_assoc] using h
  have hprefix := List.append_inj_left' h' rfl
  exact List.append_inj_right hprefix rfl

/-- The single reference return determines the exact enlarged centre. -/
theorem reference_core_return (t : Fin 8) (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hphase : phaseIter t T = t)
    (hq0 : T ≤ q0)
    (hret : wordIter T (template t q0 C) = template t (q0 + e) C) :
    coreIter t C T = rp (tile t) (T + e) ++ C ++ rp (tile t).reverse (T + e) := by
  have hdec := wordIter_template t C hC T (q0 - T)
  have hwidth : T + (q0 - T) = q0 := by omega
  rw [hwidth, hphase] at hdec
  have hsame : template t (q0 - T) (coreIter t C T) =
      template t (q0 + e) C := hdec.symm.trans hret
  have hsize : q0 + e = (q0 - T) + (T + e) := by omega
  rw [hsize, template_add_core t (q0 - T) (T + e) C] at hsame
  exact template_injective_core t (q0 - T) hsame

theorem core_return_all_widths (t : Fin 8) (T e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hphase : phaseIter t T = t)
    (hcore : coreIter t C T =
      rp (tile t) (T + e) ++ C ++ rp (tile t).reverse (T + e))
    (q : Nat) (hq : T ≤ q) :
    wordIter T (template t q C) = template t (q + e) C := by
  have hdec := wordIter_template t C hC T (q - T)
  have hwidth : T + (q - T) = q := by omega
  rw [hwidth, hphase, hcore,
    ← template_add_core t (q - T) (T + e) C] at hdec
  have hsize : q - T + (T + e) = q + e := by omega
  simpa only [hsize] using hdec

/-- One reference return lifts to every larger width. No separate finite-width
replay is needed for any of those widths. -/
theorem reference_return_all_widths (t : Fin 8) (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hphase : phaseIter t T = t)
    (hq0 : T ≤ q0)
    (hret : wordIter T (template t q0 C) = template t (q0 + e) C)
    (q : Nat) (hq : q0 ≤ q) :
    wordIter T (template t q C) = template t (q + e) C := by
  exact core_return_all_widths t T e C hC hphase
    (reference_core_return t T q0 e C hC hphase hq0 hret)
    q (Nat.le_trans hq0 hq)

theorem wordIter_reference_blocks (t : Fin 8) (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hphase : phaseIter t T = t)
    (hq0 : T ≤ q0)
    (hret : wordIter T (template t q0 C) = template t (q0 + e) C)
    (k : Nat) :
    wordIter (k * T) (template t q0 C) = template t (q0 + k * e) C := by
  induction k with
  | zero => simp only [Nat.zero_mul, Nat.add_zero, wordIter]
  | succ k ih =>
      rw [Nat.succ_mul, wordIter_add, ih]
      have hq : q0 ≤ q0 + k * e := by omega
      have h := reference_return_all_widths t T q0 e C hC hphase hq0 hret
        (q0 + k * e) hq
      simpa only [Nat.succ_mul, Nat.add_assoc] using h

theorem orbit_wordIter (P : List Nat) (n : Nat) :
    orbit 10 (val 10 P) n = val 10 (wordIter n P) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [orbit_succ, ih]
      exact step_eq_val_pairs 10 (by decide) (val 10 (wordIter n P))

/-- Safety includes every intermediate ordinary step, not only the returned
phases. A reserve of `T` tiles supplies the protected exterior throughout
each block, and the nonnegative gain keeps that reserve forever. -/
theorem reference_return_safe (t : Fin 8) (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hT : 0 < T)
    (hphase : phaseIter t T = t) (hq0 : T ≤ q0)
    (hret : wordIter T (template t q0 C) = template t (q0 + e) C)
    (n : Nat) :
    ¬ IsPal 10 (val 10 (wordIter n (template t q0 C))) := by
  let k := n / T
  let r := n % T
  have hr : r < T := Nat.mod_lt n hT
  have hnr : n = k * T + r := by
    dsimp [k, r]
    simpa only [Nat.mul_comm] using (Nat.div_add_mod n T).symm
  have hq0T : T ≤ q0 := by omega
  have hblocks := wordIter_reference_blocks t T q0 e C hC hphase hq0T hret k
  have hwidth : r + (q0 + k * e - r) = q0 + k * e := by omega
  have htail := wordIter_template t C hC r (q0 + k * e - r)
  rw [hwidth] at htail
  have hpositive : 0 < q0 + k * e - r := by omega
  rw [hnr, wordIter_add, hblocks, htail]
  have hsafe := template_safe (phaseIter t r) (q0 + k * e - r - 1)
    (coreIter t C r) (coreIter_bounded t C hC r)
  have hremain : q0 + k * e - r - 1 + 1 = q0 + k * e - r := by omega
  simpa only [hremain] using hsafe

/-- A checked raw return gives a positive ordinary decimal seed whose complete
reverse-and-add orbit is nonpalindromic. The gain may be any natural number. -/
theorem reference_return_lychrel (t : Fin 8) (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hT : 0 < T)
    (hphase : phaseIter t T = t) (hq0 : T ≤ q0)
    (hret : wordIter T (template t q0 C) = template t (q0 + e) C) :
    0 < val 10 (template t q0 C) ∧ Lychrel 10 (val 10 (template t q0 C)) := by
  constructor
  · exact template_positive t q0 C hC
  · intro n
    rw [orbit_wordIter]
    exact reference_return_safe t T q0 e C hC hT hphase hq0 hret n

theorem reference_return_lychrel_of_dvd (t : Fin 8) (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hT : 0 < T) (hperiod : 8 ∣ T)
    (hq0 : T ≤ q0)
    (hret : wordIter T (template t q0 C) = template t (q0 + e) C) :
    0 < val 10 (template t q0 C) ∧ Lychrel 10 (val 10 (template t q0 C)) := by
  exact reference_return_lychrel t T q0 e C hC hT
    (phaseIter_period t T hperiod) hq0 hret

theorem reference_return_exists_lychrel (t : Fin 8) (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hT : 0 < T) (hperiod : 8 ∣ T)
    (hq0 : T ≤ q0)
    (hret : wordIter T (template t q0 C) = template t (q0 + e) C) :
    ∃ N, 0 < N ∧ Lychrel 10 N := by
  exact ⟨val 10 (template t q0 C),
    reference_return_lychrel_of_dvd t T q0 e C hC hT hperiod hq0 hret⟩

end P8UniversalPump
