import P196.Periodic.Rec0.UniversalPump.Iteration

/-! A finite protected-template shield makes raw returns equivalent at all
larger reserves. The proof uses cancellation of coefficient lists and the
actual ordinary-decimal word step; it does not identify equal numeric values
with equal coefficient words. Concrete shields are supplied separately. -/
namespace P8SharpShield
open Agent120.Neutral LatticeBand P8UniversalPump

/-- Every intermediate word retains one complete exterior tile on each side.
The residual centre may depend on the original centre, reserve, and time. -/
def RawShield (qmin T : Nat) : Prop :=
  ∀ C : List Nat, (∀ v ∈ C, v ≤ 18) →
    ∀ q : Nat, qmin ≤ q → ∀ n : Nat, n ≤ T →
      ∃ D : List Nat, (∀ v ∈ D, v ≤ 18) ∧
        wordIter n (template 0 q C) = template (phaseIter 0 n) 1 D

private theorem same_width_iff (t : Fin 8) (q : Nat) (A B : List Nat) :
    template t q A = template t q B ↔ A = B := by
  constructor
  · exact template_injective_core t q
  · exact congrArg (template t q)

/-- Adding the same tile reserve on both sides preserves and reflects raw
template equality, including when the original reserves differ. -/
theorem template_add_iff (t : Fin 8) (a b k : Nat) (A B : List Nat) :
    template t (a + k) A = template t (b + k) B ↔
      template t a A = template t b B := by
  have hka : template t (a + k) A =
      template t k (rp (tile t) a ++ A ++ rp (tile t).reverse a) := by
    rw [Nat.add_comm a k, template_add_core]
  have hkb : template t (b + k) B =
      template t k (rp (tile t) b ++ B ++ rp (tile t).reverse b) := by
    rw [Nat.add_comm b k, template_add_core]
  have ha : template t a A =
      template t 0 (rp (tile t) a ++ A ++ rp (tile t).reverse a) := by
    simpa only [Nat.zero_add] using template_add_core t 0 a A
  have hb : template t b B =
      template t 0 (rp (tile t) b ++ B ++ rp (tile t).reverse b) := by
    simpa only [Nat.zero_add] using template_add_core t 0 b B
  rw [hka, hkb, ha, hb, same_width_iff, same_width_iff]

/-- The shielded reference trajectory determines the complete raw trajectory
at every larger reserve. This is stronger than a safety-only comparison. -/
theorem finite_lift (qmin T : Nat) (hshield : RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q : Nat) (hq : qmin ≤ q) (n : Nat) (hn : n ≤ T) :
    ∃ D : List Nat, (∀ v ∈ D, v ≤ 18) ∧
      wordIter n (template 0 q C) = template (phaseIter 0 n) 1 D ∧
      ∀ k : Nat, wordIter n (template 0 (q + k) C) =
        template (phaseIter 0 n) (k + 1) D := by
  induction n with
  | zero =>
      obtain ⟨D, hD, hbase⟩ := hshield C hC q hq 0 hn
      refine ⟨D, hD, hbase, ?_⟩
      intro k
      have h := (template_add_iff 0 q 1 k C D).mpr hbase
      simpa only [wordIter, phaseIter, Nat.add_comm 1 k] using h
  | succ n ih =>
      obtain ⟨D, hD, hbase, hall⟩ := ih (by omega)
      obtain ⟨E, hE, hnext⟩ := hshield C hC q hq (n + 1) hn
      have hbridge :
          template (phaseIter 0 (n + 1)) 0 (nextCore (phaseIter 0 n) D) =
            template (phaseIter 0 (n + 1)) 1 E := by
        have hstep : wordStep (template (phaseIter 0 n) 1 D) =
            template (nextPhase (phaseIter 0 n)) 0
              (nextCore (phaseIter 0 n) D) :=
          actual_pair_step (phaseIter 0 n) 0 D hD
        rw [wordIter, hbase, hstep] at hnext
        exact hnext
      refine ⟨E, hE, hnext, ?_⟩
      intro k
      rw [wordIter, hall k]
      have hstep : wordStep (template (phaseIter 0 n) (k + 1) D) =
          template (nextPhase (phaseIter 0 n)) k
            (nextCore (phaseIter 0 n) D) :=
        actual_pair_step (phaseIter 0 n) k D hD
      rw [hstep]
      have h := (template_add_iff (phaseIter 0 (n + 1)) 0 1 k
        (nextCore (phaseIter 0 n) D) E).mpr hbridge
      simpa only [Nat.zero_add, Nat.add_comm 1 k] using h

/-- A raw return at a shielded reserve is equivalent to the same return at
any larger reserve. In particular a small reference loses no candidates. -/
theorem reference_return_iff_add (qmin T : Nat) (hshield : RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q : Nat) (hq : qmin ≤ q) (e k : Nat)
    (hphase : phaseIter 0 T = 0) :
    (wordIter T (template 0 (q + k) C) = template 0 (q + k + e) C) ↔
      (wordIter T (template 0 q C) = template 0 (q + e) C) := by
  obtain ⟨D, _, hbase, hall⟩ := finite_lift qmin T hshield C hC q hq T (by omega)
  rw [hphase] at hbase hall
  rw [hall k, hbase]
  have h := template_add_iff 0 1 (q + e) k D C
  have harith : q + e + k = q + k + e := by omega
  simpa only [Nat.add_comm 1 k, harith] using h

theorem reference_return_iff_le (qmin T : Nat) (hshield : RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q0 q e : Nat) (hq0 : qmin ≤ q0) (hq : q0 ≤ q)
    (hphase : phaseIter 0 T = 0) :
    (wordIter T (template 0 q C) = template 0 (q + e) C) ↔
      (wordIter T (template 0 q0 C) = template 0 (q0 + e) C) := by
  have h := reference_return_iff_add qmin T hshield C hC q0 hq0 e (q - q0) hphase
  simpa only [Nat.add_sub_of_le hq] using h

theorem reference_return_all_widths (qmin T : Nat) (hshield : RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q0 e : Nat) (hq0 : qmin ≤ q0) (hphase : phaseIter 0 T = 0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C)
    (q : Nat) (hq : q0 ≤ q) :
    wordIter T (template 0 q C) = template 0 (q + e) C := by
  exact (reference_return_iff_le qmin T hshield C hC q0 q e hq0 hq hphase).mpr hret

theorem reference_return_blocks (qmin T : Nat) (hshield : RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q0 e : Nat) (hq0 : qmin ≤ q0) (hphase : phaseIter 0 T = 0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C)
    (k : Nat) :
    wordIter (k * T) (template 0 q0 C) = template 0 (q0 + k * e) C := by
  induction k with
  | zero => simp only [Nat.zero_mul, Nat.add_zero, wordIter]
  | succ k ih =>
      rw [Nat.succ_mul, wordIter_add, ih]
      have h := reference_return_all_widths qmin T hshield C hC q0 e hq0
        hphase hret (q0 + k * e) (by omega)
      simpa only [Nat.succ_mul, Nat.add_assoc] using h

/-- Safety covers every intermediate ordinary reverse-and-add step. The
finite shield is reused after each returned block, with nondecreasing reserve. -/
theorem reference_return_safe (qmin T : Nat) (hshield : RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q0 e : Nat) (hq0 : qmin ≤ q0) (hT : 0 < T)
    (hphase : phaseIter 0 T = 0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C)
    (n : Nat) :
    ¬ IsPal 10 (val 10 (wordIter n (template 0 q0 C))) := by
  let k := n / T
  let r := n % T
  have hr : r < T := Nat.mod_lt n hT
  have hnr : n = k * T + r := by
    dsimp [k, r]
    simpa only [Nat.mul_comm] using (Nat.div_add_mod n T).symm
  have hblocks := reference_return_blocks qmin T hshield C hC q0 e hq0
    hphase hret k
  obtain ⟨D, hD, htail⟩ := hshield C hC (q0 + k * e) (by omega) r (by omega)
  rw [hnr, wordIter_add, hblocks, htail]
  exact template_safe (phaseIter 0 r) 0 D hD

/-- A raw return above the proved shield threshold gives a positive ordinary
decimal Lychrel seed. The reference reserve need not be at least the period. -/
theorem reference_return_lychrel (qmin T : Nat) (hshield : RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q0 e : Nat) (hq0 : qmin ≤ q0) (hT : 0 < T)
    (hphase : phaseIter 0 T = 0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C) :
    0 < val 10 (template 0 q0 C) ∧ Lychrel 10 (val 10 (template 0 q0 C)) := by
  constructor
  · exact template_positive 0 q0 C hC
  · intro n
    rw [orbit_wordIter]
    exact reference_return_safe qmin T hshield C hC q0 e hq0 hT hphase hret n

theorem reference_return_lychrel_of_dvd (qmin T : Nat) (hshield : RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q0 e : Nat) (hq0 : qmin ≤ q0) (hT : 0 < T) (hperiod : 8 ∣ T)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C) :
    0 < val 10 (template 0 q0 C) ∧ Lychrel 10 (val 10 (template 0 q0 C)) := by
  exact reference_return_lychrel qmin T hshield C hC q0 e hq0 hT
    (phaseIter_period 0 T hperiod) hret

end P8SharpShield
