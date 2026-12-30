import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base

/-!
# Exact two-cell cyclic bulk collapse, in every radix

Formalizes the all-time bulk theorem in
`reports/obstructions/band-renewal/two-cell-overflow-bulk-collapse.md`, and the overlapping period-two
obstruction in REPORT_204 and REPORT_214. Coefficients and carries below are
the actual schoolbook quantities, not an abstract assumed collapse map.

The lower carries obey c1 = (a+c0)/b, c0 = (d+c1)/b. The opposing upper
carries obey h0 = (a+h1)/b, h1 = (d+h0)/b. The overflow bit selects either
the aligned or the one-place shifted mirrored digit. All choices of the
independent carries of the neutral row are included.

Scope: stationary cyclic two-cell interiors. No assertion is made that a
finite integer realizes any chosen carry data, nor about a moving junction
which continually replaces the bulk. No decimal Lychrel seed is asserted.
-/

namespace PaperTwoCell

abbrev Row := Nat × Nat
abbrev Carries := Nat × Nat

def Admissible (b : Nat) (w : Row) : Prop :=
  2 ≤ b ∧ w.1 ≤ 2 * (b - 1) ∧ w.2 ≤ 2 * (b - 1)

def Uniform (w : Row) : Prop := w.1 = w.2

/-- Actual lower schoolbook carries, closed around the two-cell period. -/
structure Low (b : Nat) (w : Row) (c : Carries) : Prop where
  bit0 : c.1 ≤ 1
  bit1 : c.2 ≤ 1
  at0 : c.2 = (w.1 + c.1) / b
  at1 : c.1 = (w.2 + c.2) / b

/-- Actual descending upper carries, with the opposite spatial orientation. -/
structure High (b : Nat) (w : Row) (h : Carries) : Prop where
  bit0 : h.1 ≤ 1
  bit1 : h.2 ≤ 1
  at0 : h.1 = (w.1 + h.2) / b
  at1 : h.2 = (w.2 + h.1) / b

theorem High.toLow {b : Nat} {w : Row} {h : Carries} (hh : High b w h) :
    Low b w (h.2, h.1) :=
  ⟨hh.bit1, hh.bit0, hh.at0, hh.at1⟩

/-- The exact overflow-shifted sum of the two normalized digit streams. -/
def next (b : Nat) (g : Bool) (w : Row) (c h : Carries) : Row :=
  ((w.1 + c.1) % b + (if g then (w.2 + h.1) % b else (w.1 + h.2) % b),
   (w.2 + c.2) % b + (if g then (w.1 + h.2) % b else (w.2 + h.1) % b))

/-- A stationary cyclic bulk edge, allowing every compatible carry choice. -/
def Step (b : Nat) (g : Bool) (w v : Row) : Prop :=
  Admissible b w ∧ ∃ c h, Low b w c ∧ High b w h ∧ v = next b g w c h

private theorem carry_formula (b x e : Nat) (hb : 2 ≤ b)
    (hx : x ≤ 2 * (b - 1)) (he : e ≤ 1) :
    (x + e) / b = if x < b - 1 then 0 else if x = b - 1 then e else 1 := by
  by_cases hl : x < b - 1
  · simp only [hl, if_true]
    exact Nat.div_eq_of_lt (by omega)
  · simp only [hl, if_false]
    by_cases hm : x = b - 1
    · simp only [hm, if_true]
      rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
      · exact Nat.div_eq_of_lt (by omega)
      · apply Nat.div_eq_of_lt_le <;> omega
    · simp only [hm, if_false]
      apply Nat.div_eq_of_lt_le <;> omega

theorem carry_reset (b x e f : Nat) (hb : 2 ≤ b)
    (hx : x ≤ 2 * (b - 1)) (he : e ≤ 1) (hf : f ≤ 1)
    (hn : x ≠ b - 1) : (x + e) / b = (x + f) / b := by
  rw [carry_formula b x e hb hx he, carry_formula b x f hb hx hf]
  simp [hn]

theorem neutral_carry (b e : Nat) (hb : 2 ≤ b) (he : e ≤ 1) :
    (b - 1 + e) / b = e := by
  rw [carry_formula b (b - 1) e hb (by omega) he]
  simp

theorem carry_bit (b x e : Nat) (hb : 2 ≤ b)
    (hx : x ≤ 2 * (b - 1)) (he : e ≤ 1) : (x + e) / b ≤ 1 := by
  rw [carry_formula b x e hb hx he]
  split
  · omega
  · split <;> omega

/-- Compatible cyclic carries exist for every admissible row. -/
theorem low_exists {b : Nat} {w : Row} (hw : Admissible b w) :
    ∃ c, Low b w c := by
  rcases hw with ⟨hb, ha, hd⟩
  by_cases hn : w.2 = b - 1
  · by_cases hm : w.1 = b - 1
    · refine ⟨(0, 0), by decide, by decide, ?_, ?_⟩
      · simpa [hm] using (neutral_carry b 0 hb (by decide)).symm
      · simpa [hn] using (neutral_carry b 0 hb (by decide)).symm
    · let k := (w.1 + 0) / b
      have hk : k ≤ 1 := carry_bit b w.1 0 hb ha (by decide)
      refine ⟨(k, k), hk, hk, ?_, ?_⟩
      · exact carry_reset b w.1 0 k hb ha (by decide) hk hm
      · simpa [hn] using (neutral_carry b k hb hk).symm
  · let k := (w.2 + 0) / b
    let l := (w.1 + k) / b
    have hk : k ≤ 1 := carry_bit b w.2 0 hb hd (by decide)
    have hl : l ≤ 1 := carry_bit b w.1 k hb ha hk
    refine ⟨(k, l), hk, hl, rfl, ?_⟩
    exact carry_reset b w.2 0 l hb hd (by decide) hl hn

theorem low_unique_of_nonneutral {b : Nat} {w : Row} {c e : Carries}
    (hw : Admissible b w) (hc : Low b w c) (he : Low b w e)
    (hn : w.1 ≠ b - 1 ∨ w.2 ≠ b - 1) : c = e := by
  rcases hw with ⟨hb, ha, hd⟩
  apply Prod.ext
  · rcases hn with hn | hn
    · have h : c.2 = e.2 := by
        rw [hc.at0, he.at0]
        exact carry_reset b w.1 c.1 e.1 hb ha hc.bit0 he.bit0 hn
      rw [hc.at1, he.at1, h]
    · rw [hc.at1, he.at1]
      exact carry_reset b w.2 c.2 e.2 hb hd hc.bit1 he.bit1 hn
  · rcases hn with hn | hn
    · rw [hc.at0, he.at0]
      exact carry_reset b w.1 c.1 e.1 hb ha hc.bit0 he.bit0 hn
    · have h : c.1 = e.1 := by
        rw [hc.at1, he.at1]
        exact carry_reset b w.2 c.2 e.2 hb hd hc.bit1 he.bit1 hn
      rw [hc.at0, he.at0, h]

theorem low_uniform {b : Nat} {w : Row} {c : Carries}
    (hw : Admissible b w) (hc : Low b w c) (hu : Uniform w) : c.1 = c.2 := by
  rcases hw with ⟨hb, ha, hd⟩
  change w.1 = w.2 at hu
  by_cases hn : w.1 = b - 1
  · have h := hc.at0
    rw [hn, neutral_carry b c.1 hb hc.bit0] at h
    exact h.symm
  · calc
      c.1 = (w.2 + c.2) / b := hc.at1
      _ = (w.1 + c.2) / b := by rw [hu]
      _ = (w.1 + c.1) / b := carry_reset b w.1 c.2 c.1 hb ha hc.bit1 hc.bit0 hn
      _ = c.2 := hc.at0.symm

/-- The neutral row has exactly the constant-zero and constant-one carry choices. -/
theorem neutral_low_iff (b : Nat) (hb : 2 ≤ b) (c : Carries) :
    Low b (b - 1, b - 1) c ↔ (c = (0, 0) ∨ c = (1, 1)) := by
  constructor
  · intro hc
    have he := low_uniform (show Admissible b (b - 1, b - 1) from
      ⟨hb, by omega, by omega⟩) hc rfl
    rcases (by have := hc.bit0; omega : c.1 = 0 ∨ c.1 = 1) with h | h
    · left; apply Prod.ext <;> simp_all
    · right; apply Prod.ext <;> simp_all
  · rintro (rfl | rfl)
    all_goals
      refine ⟨by decide, by decide, ?_, ?_⟩
      all_goals exact (neutral_carry b _ hb (by decide)).symm

/-- The matched directional digits give the no-overflow formula of REPORT_214. -/
theorem nonoverflow_formula {b : Nat} {w : Row} {c h : Carries}
    (hw : Admissible b w) (hc : Low b w c) (hh : High b w h)
    (hn : w.1 ≠ b - 1 ∨ w.2 ≠ b - 1) :
    next b false w c h =
      (2 * ((w.1 + c.1) % b), 2 * ((w.2 + c.2) % b)) := by
  have he := low_unique_of_nonneutral hw hc hh.toLow hn
  have h0 : c.1 = h.2 := congrArg Prod.fst he
  have h1 : c.2 = h.1 := congrArg Prod.snd he
  apply Prod.ext <;> simp [next, ← h0, ← h1, Nat.two_mul]

/-- Exact sum of the two emitted digits, including the carry subtraction. -/
theorem normalized_sum {b : Nat} {w : Row} {c : Carries}
    (hw : Admissible b w) (hc : Low b w c) :
    (w.1 + c.1) % b + (w.2 + c.2) % b =
      w.1 + w.2 - (b - 1) * (c.1 + c.2) := by
  have h0 := Nat.mod_add_div (w.1 + c.1) b
  have h1 := Nat.mod_add_div (w.2 + c.2) b
  rw [← hc.at0] at h0
  rw [← hc.at1] at h1
  have hb := hw.1
  rcases (by have := hc.bit0; omega : c.1 = 0 ∨ c.1 = 1) with he0 | he0 <;>
  rcases (by have := hc.bit1; omega : c.2 = 0 ∨ c.2 = 1) with he1 | he1
  all_goals simp only [he0, he1, Nat.mul_zero, Nat.mul_one, Nat.zero_add,
    Nat.add_zero, Nat.one_add, Nat.mul_succ] at h0 h1 ⊢
  all_goals omega

/-- Any uniform input stays uniform, for either overflow bit and all carries. -/
theorem next_uniform {b : Nat} {w : Row} {c h : Carries} (g : Bool)
    (hw : Admissible b w) (hc : Low b w c) (hh : High b w h)
    (hu : Uniform w) : Uniform (next b g w c h) := by
  have hl := low_uniform hw hc hu
  have hr := low_uniform hw hh.toLow hu
  change h.2 = h.1 at hr
  change w.1 = w.2 at hu
  cases g <;> simp [Uniform, next, hu, hl, hr]

/-- One overflow collapses every two-cell row, including the neutral case. -/
theorem overflow_collapse {b : Nat} {w : Row} {c h : Carries}
    (hw : Admissible b w) (hc : Low b w c) (hh : High b w h) :
    Uniform (next b true w c h) := by
  by_cases hn : w.1 ≠ b - 1 ∨ w.2 ≠ b - 1
  · have he := low_unique_of_nonneutral hw hc hh.toLow hn
    have h0 : c.1 = h.2 := congrArg Prod.fst he
    have h1 : c.2 = h.1 := congrArg Prod.snd he
    simp [Uniform, next, h0, h1, Nat.add_comm]
  · have hu : Uniform w := by unfold Uniform; omega
    exact next_uniform true hw hc hh hu

/-- The explicit overflowing successor from the paper, with no neutral ambiguity. -/
theorem overflow_formula {b : Nat} {w : Row} {c h : Carries}
    (hw : Admissible b w) (hc : Low b w c) (hh : High b w h)
    (hn : w.1 ≠ b - 1 ∨ w.2 ≠ b - 1) :
    next b true w c h =
      (w.1 + w.2 - (b - 1) * (c.1 + c.2),
       w.1 + w.2 - (b - 1) * (c.1 + c.2)) := by
  have he := low_unique_of_nonneutral hw hc hh.toLow hn
  have h0 : c.1 = h.2 := congrArg Prod.fst he
  have h1 : c.2 = h.1 := congrArg Prod.snd he
  apply Prod.ext
  · simpa only [next, Bool.true_eq, if_true, ← h1] using normalized_sum hw hc
  · simpa only [next, Bool.true_eq, if_true, ← h0, Nat.add_comm] using normalized_sum hw hc

theorem next_admissible {b : Nat} {w : Row} {c h : Carries} (g : Bool)
    (hb : 2 ≤ b) : Admissible b (next b g w c h) := by
  have hu0 := Nat.mod_lt (w.1 + c.1) (show 0 < b by omega)
  have hu1 := Nat.mod_lt (w.2 + c.2) (show 0 < b by omega)
  have hv0 := Nat.mod_lt (w.1 + h.2) (show 0 < b by omega)
  have hv1 := Nat.mod_lt (w.2 + h.1) (show 0 < b by omega)
  cases g <;> simp only [Admissible, next, Bool.false_eq_true, if_false, if_true]
  all_goals exact ⟨hb, by omega, by omega⟩

theorem step_uniform {b : Nat} {g : Bool} {w v : Row}
    (hs : Step b g w v) (hu : Uniform w) : Uniform v := by
  rcases hs with ⟨hw, c, h, hc, hh, rfl⟩
  exact next_uniform g hw hc hh hu

theorem overflow_step_uniform {b : Nat} {w v : Row}
    (hs : Step b true w v) : Uniform v := by
  rcases hs with ⟨hw, c, h, hc, hh, rfl⟩
  exact overflow_collapse hw hc hh

theorem step_target_admissible {b : Nat} {g : Bool} {w v : Row}
    (hs : Step b g w v) : Admissible b v := by
  rcases hs with ⟨hw, c, h, hc, hh, rfl⟩
  exact next_admissible g hw.1

/-- Outside the neutral row the exact bulk relation is deterministic. -/
theorem step_unique_of_nonneutral {b : Nat} {g : Bool} {w v z : Row}
    (hv : Step b g w v) (hz : Step b g w z)
    (hn : w.1 ≠ b - 1 ∨ w.2 ≠ b - 1) : v = z := by
  rcases hv with ⟨hw, c, h, hc, hh, rfl⟩
  rcases hz with ⟨_, d, k, hd, hk, rfl⟩
  have hec := low_unique_of_nonneutral hw hc hd hn
  have heh := low_unique_of_nonneutral hw hh.toLow hk.toLow hn
  have hek : h = k := Prod.ext (congrArg Prod.snd heh) (congrArg Prod.fst heh)
  rw [hec, hek]

/-- Finite trajectories of actual cyclic carry edges, with their overflow word. -/
inductive Path (b : Nat) : List Bool → Row → Row → Prop where
  | nil (w : Row) : Path b [] w w
  | cons {g : Bool} {gs : List Bool} {w v z : Row} :
      Step b g w v → Path b gs v z → Path b (g :: gs) w z

theorem path_uniform {b : Nat} {gs : List Bool} {w v : Row}
    (hp : Path b gs w v) (hu : Uniform w) : Uniform v := by
  induction hp with
  | nil => exact hu
  | cons hs hp ih => exact ih (step_uniform hs hu)

theorem path_with_overflow_uniform {b : Nat} {gs : List Bool} {w v : Row}
    (hp : Path b gs w v) (hg : true ∈ gs) : Uniform v := by
  induction hp with
  | nil => simp at hg
  | @cons g gs w z v hs hp ih =>
    simp only [List.mem_cons] at hg
    rcases hg with he | hg
    · subst g
      exact path_uniform hp (overflow_step_uniform hs)
    · exact ih hg

/-- No cycle containing an overflow returns a primitive two-cell bulk. -/
theorem no_primitive_growing_cycle {b : Nat} {gs : List Bool} {w : Row}
    (hp : Path b gs w w) (hg : true ∈ gs) : Uniform w :=
  path_with_overflow_uniform hp hg

/-- After the first (or any) overflow, uniformity persists for all later times. -/
theorem uniform_forever_after_overflow (b : Nat) (w : Nat → Row) (g : Nat → Bool)
    (hs : ∀ t, Step b (g t) (w t) (w (t + 1))) (t : Nat) (hg : g t = true) :
    ∀ n, Uniform (w (t + 1 + n)) := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    apply overflow_step_uniform
    simpa [hg] using hs t
  | succ n ih =>
    exact step_uniform (hs (t + 1 + n)) ih

/-- The lower cyclic equations are linked to the repository's normalizer. -/
theorem lower_normalization {b : Nat} {w : Row} {c : Carries} (hc : Low b w c) :
    Agent120.Neutral.norm b [w.1, w.2] c.1 =
      ([(w.1 + c.1) % b, (w.2 + c.2) % b], c.1) := by
  simp only [Agent120.Neutral.norm, ← hc.at0, ← hc.at1]

/-- The upper word is normalized in the descending spatial direction. -/
theorem upper_normalization {b : Nat} {w : Row} {h : Carries} (hh : High b w h) :
    Agent120.Neutral.norm b [w.2, w.1] h.1 =
      ([(w.2 + h.1) % b, (w.1 + h.2) % b], h.1) := by
  simp only [Agent120.Neutral.norm, ← hh.at1, ← hh.at0]

end PaperTwoCell

#print axioms PaperTwoCell.overflow_collapse
#print axioms PaperTwoCell.next_uniform
#print axioms PaperTwoCell.no_primitive_growing_cycle
#print axioms PaperTwoCell.uniform_forever_after_overflow
#print axioms PaperTwoCell.lower_normalization
#print axioms PaperTwoCell.upper_normalization
