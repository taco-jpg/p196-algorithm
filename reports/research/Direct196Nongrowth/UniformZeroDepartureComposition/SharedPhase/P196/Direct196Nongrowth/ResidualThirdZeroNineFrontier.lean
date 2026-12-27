import P196.Direct196Nongrowth.ResidualThirdColumnSeven

/-!
SOURCE_ONLY_UNCOMPILED. The retained M6=0 case yields an alternating
nine corridor with three possible exit frames. Finite actual width forces
an exit before the SAME X boundary; this is not a contradiction or a whole
branch exclusion. No new inverse graph, forward M-to-K-to-J port, or
external carry assumption is used.
-/
namespace P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


private def Phase (x w v s : Nat → Nat) (P Q i a : Nat) : Prop :=
  x (i-1) = a + 9 * backCarry x P (i-1) ∧
  carry x i = backCarry x P (i-1) ∧
  carry w i = 0 ∧ carry v i = 0 ∧ carry s i = 1 ∧
  backCarry w Q i = 1 ∧ backCarry v Q i = 1 ∧ backCarry s Q i = 1

def NineStep (x w v s m : Nat → Nat) (P Q i a : Nat) : Prop :=
  w i = 9 ∧ v i = 9 ∧ s i = 9 ∧ m i = 0 ∧
  x i = a + 9 * backCarry x P i ∧
  carry x (i+1) = backCarry x P i ∧
  carry w (i+1) = 0 ∧ carry v (i+1) = 0 ∧ carry s (i+1) = 1 ∧
  backCarry w Q (i+1) = 1 ∧ backCarry v Q (i+1) = 1 ∧
  backCarry s Q (i+1) = 1

def NinePair (x w v s m : Nat → Nat) (P Q i : Nat) : Prop :=
  NineStep x w v s m P Q i 2 ∧
  NineStep x w v s m P Q (i+1) 7

def ExitRows (x w v s m : Nat → Nat) (P Q i : Nat) : Prop :=
  (w i = 14 ∧ v i = 9 ∧ s i = 9 ∧ m i = 0 ∧
    x i = 7 + 9 * backCarry x P i ∧
    carry x (i+1) = backCarry x P i ∧
    carry w (i+1) = 1 ∧ carry v (i+1) = 0 ∧ carry s (i+1) = 1 ∧
    backCarry w Q (i+1) = 1 ∧ backCarry v Q (i+1) = 1 ∧
    backCarry s Q (i+1) = 1) ∨
  (w i = 17 ∧ x i = 9 ∧ backCarry x P (i-1) = 0 ∧
    backCarry x P i = 1 ∧ backCarry x P (i+1) = 1 ∧ carry x (i+1) = 0 ∧
    carry w (i+1) = 1 ∧ carry v (i+1) = 1 ∧ carry s (i+1) = 1 ∧
    ((v i = 14 ∧ s i = 9 ∧ m i = 0 ∧ backCarry w Q (i+1) = 0 ∧
       backCarry v Q (i+1) = 1 ∧ backCarry s Q (i+1) = 1) ∨
     (v i = 15 ∧ s i = 10 + backCarry v Q (i+1) ∧
       m i = 1 + 2 * backCarry v Q (i+1) + backCarry s Q (i+1) ∧
       backCarry w Q (i+1) = 1 ∧ 1 ≤ m i ∧ m i ≤ 4)))

def CyclePair (x w v s m : Nat → Nat) (P Q i a : Nat) : Prop :=
  NineStep x w v s m P Q i (9-a) ∧
  NineStep x w v s m P Q (i+1) a

def CycleExitRows (x w v s m : Nat → Nat) (P Q i a : Nat) : Prop :=
  (w i = 14 ∧ v i = 9 ∧ s i = 9 ∧ m i = 0 ∧
    x i = 14-a + 9 * backCarry x P i ∧
    carry x (i+1) = backCarry x P i ∧
    carry w (i+1) = 1 ∧ carry v (i+1) = 0 ∧ carry s (i+1) = 1 ∧
    backCarry w Q (i+1) = 1 ∧ backCarry v Q (i+1) = 1 ∧
    backCarry s Q (i+1) = 1) ∨
  (a = 7 ∧ (w i = 17 ∧ x i = 9 ∧ backCarry x P (i-1) = 0 ∧
    backCarry x P i = 1 ∧ backCarry x P (i+1) = 1 ∧ carry x (i+1) = 0 ∧
    carry w (i+1) = 1 ∧ carry v (i+1) = 1 ∧ carry s (i+1) = 1 ∧
    ((v i = 14 ∧ s i = 9 ∧ m i = 0 ∧ backCarry w Q (i+1) = 0 ∧
       backCarry v Q (i+1) = 1 ∧ backCarry s Q (i+1) = 1) ∨
     (v i = 15 ∧ s i = 10 + backCarry v Q (i+1) ∧
       m i = 1 + 2 * backCarry v Q (i+1) + backCarry s Q (i+1) ∧
       backCarry w Q (i+1) = 1 ∧ 1 ≤ m i ∧ m i ≤ 4))))

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (hng : carry q L = 0) :
    nextColumns q L i = output q i + backOutput q L i := by
  simp only [nextColumns, hng, if_true, columnSum, reflected, backOutput]

private theorem low_bounds (q : Nat → Nat) (i : Nat) :
    10 * carry q (i+1) ≤ q i + carry q i ∧
    q i + carry q i ≤ 10 * carry q (i+1) + 9 := by
  have he := column_equation q i
  have ho := output_bounded q i
  omega

private theorem back_bounds (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    10 * backCarry q L i ≤ q i + backCarry q L (i+1) ∧
    q i + backCarry q L (i+1) ≤ 10 * backCarry q L i + 9 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have ho := output_bounded q (L-1-i)
  change backOutput q L i ≤ 9 at ho
  omega

private theorem ng_relation (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hng : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i+1) := by
  have ef := column_equation q i
  have eb := back_column_equation q L i ha.2.2.2.1 hi
  have ee := ng_emission q L i hng
  omega


private theorem growing_emission_at (q : Nat → Nat) (L i : Nat)
    (hi0 : 0 < i) (hi : i < L) (hg : carry q L = 1) :
    nextColumns q L i = output q i + backOutput q L (i-1) := by
  have he := folded_emission_overflow q L i hi hg
  have hr : L-i < L := by omega
  simp only [extended, if_pos hr] at he
  change nextColumns q L i = output q i + output q (L-i) at he
  have hind : L-i = L-1-(i-1) := by omega
  simpa only [hind, backOutput] using he

private theorem nine_step_phase (x w v s m : Nat → Nat) (P Q i a : Nat)
    (h : NineStep x w v s m P Q i a) :
    Phase x w v s P Q (i+1) a := by
  rcases h with ⟨_hw, _hv, _hs, _hm, hx, hcx, hcw, hcv, hcs, hbw, hbv, hbs⟩
  have hind : i+1-1 = i := by omega
  unfold Phase
  rw [hind]
  exact ⟨hx, hcx, hcw, hcv, hcs, hbw, hbv, hbs⟩

private theorem following_room (w : Nat → Nat) (P Q i : Nat)
    (hwidth : Q = P+1) (hLow : carry w 1 = 0) (hi : i < P)
    (hBack : backCarry w Q (i+1) = 1) : i+1 < P := by
  by_cases hn : i+1 < P
  · exact hn
  have heq : i+1 = P := by omega
  have hind : Q-P = 1 := by omega
  have hz : backCarry w Q P = 0 := by
    unfold backCarry
    rw [hind, hLow]
  rw [heq] at hBack
  omega

private theorem phase_high
    (x w v s m : Nat → Nat) (P Q i a : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hwidth : Q = P+1) (hi0 : 0 < i) (hi : i < P)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ j, j < P → nextColumns x P j = w j)
    (hwv : ∀ j, j < Q → nextColumns w Q j = v j)
    (hvs : ∀ j, j < Q → nextColumns v Q j = s j)
    (hsm : ∀ j, j < Q → nextColumns s Q j = m j)
    (ha : a = 6 ∨ a = 7) (hPhase : Phase x w v s P Q i a) :
    NineStep x w v s m P Q i (9-a) ∨ CycleExitRows x w v s m P Q i a := by
  have hiQ : i < Q := by omega
  rcases hPhase with ⟨hprev, hcx, hwl, hvl, hsl, hwb, hvb, hsb⟩
  have eprev := back_column_equation x P (i-1) hx.2.2.2.1 (by omega)
  have hind : i-1+1 = i := by omega
  rw [hind] at eprev
  have ex := column_equation x i
  have ox := output_bounded x i
  have bx := back_bounds x P i hx hi
  have xbound := hx.2.2.1 i hi
  have cXn := carry_bounded x P hx.2.2.1 (i+1) (by omega)
  have bXp := backCarry_bounded x P (i-1) hx.2.2.1
  have bXi := backCarry_bounded x P i hx.2.2.1
  have bXn := backCarry_bounded x P (i+1) hx.2.2.1
  have egrow := growing_emission_at x P i hi0 hi hxg
  rw [hxw i hi] at egrow
  simp only [hprev] at eprev
  simp only [hcx] at ex
  have lw := low_bounds w i
  have bw := back_bounds w Q i hw hiQ
  have ew := ng_relation w Q i hw hiQ hwng
  rw [hwv i hiQ] at ew
  have qw := hw.2.2.1 i hiQ
  have cw := carry_bounded w Q hw.2.2.1 (i+1) (by omega)
  have dw := backCarry_bounded w Q (i+1) hw.2.2.1
  simp only [hwl, hwb] at lw bw ew
  have lv := low_bounds v i
  have bv := back_bounds v Q i hv hiQ
  have ev := ng_relation v Q i hv hiQ hvng
  rw [hvs i hiQ] at ev
  have qv := hv.2.2.1 i hiQ
  have cv := carry_bounded v Q hv.2.2.1 (i+1) (by omega)
  have dv := backCarry_bounded v Q (i+1) hv.2.2.1
  simp only [hvl, hvb] at lv bv ev
  have ls := low_bounds s i
  have bs := back_bounds s Q i hs hiQ
  have es := ng_relation s Q i hs hiQ hsng
  rw [hsm i hiQ] at es
  have qs := hs.2.2.1 i hiQ
  have cs := carry_bounded s Q hs.2.2.1 (i+1) (by omega)
  have ds := backCarry_bounded s Q (i+1) hs.2.2.1
  simp only [hsl, hsb] at ls bs es
  have hUpper : w i ≤ 17 := by omega
  have hCases : w i = 9 ∨ w i = 14 ∨ w i = 17 := by omega
  rcases hCases with h9 | h14 | h17
  · refine Or.inl ?_
    unfold NineStep
    refine ⟨h9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine Or.inr ?_
    unfold CycleExitRows
    refine Or.inl ⟨h14, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have ha7 : a = 7 := by omega
    have hx9 : x i = 9 := by omega
    have hxp0 : backCarry x P (i-1) = 0 := by omega
    have hxi1 : backCarry x P i = 1 := by omega
    have hxn1 : backCarry x P (i+1) = 1 := by omega
    have hcx0 : carry x (i+1) = 0 := by omega
    have hcw1 : carry w (i+1) = 1 := by omega
    have hcv1 : carry v (i+1) = 1 := by omega
    have hcs1 : carry s (i+1) = 1 := by omega
    have hvCases : v i = 14 ∨ v i = 15 := by omega
    refine Or.inr ?_
    unfold CycleExitRows
    refine Or.inr ⟨ha7, h17, hx9, hxp0, hxi1, hxn1, hcx0, hcw1, hcv1, hcs1, ?_⟩
    rcases hvCases with hv14 | hv15
    · refine Or.inl ⟨hv14, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · refine Or.inr ⟨hv15, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem phase_low
    (x w v s m : Nat → Nat) (P Q i a : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hwidth : Q = P+1) (hi0 : 0 < i) (hi : i < P)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ j, j < P → nextColumns x P j = w j)
    (hwv : ∀ j, j < Q → nextColumns w Q j = v j)
    (hvs : ∀ j, j < Q → nextColumns v Q j = s j)
    (hsm : ∀ j, j < Q → nextColumns s Q j = m j)
    (ha : a = 2 ∨ a = 3) (hPhase : Phase x w v s P Q i a) :
    NineStep x w v s m P Q i (9-a) := by
  have hiQ : i < Q := by omega
  rcases hPhase with ⟨hprev, hcx, hwl, hvl, hsl, hwb, hvb, hsb⟩
  have eprev := back_column_equation x P (i-1) hx.2.2.2.1 (by omega)
  have hind : i-1+1 = i := by omega
  rw [hind] at eprev
  have ex := column_equation x i
  have ox := output_bounded x i
  have bx := back_bounds x P i hx hi
  have xbound := hx.2.2.1 i hi
  have cXn := carry_bounded x P hx.2.2.1 (i+1) (by omega)
  have bXp := backCarry_bounded x P (i-1) hx.2.2.1
  have bXi := backCarry_bounded x P i hx.2.2.1
  have bXn := backCarry_bounded x P (i+1) hx.2.2.1
  have egrow := growing_emission_at x P i hi0 hi hxg
  rw [hxw i hi] at egrow
  simp only [hprev] at eprev
  simp only [hcx] at ex
  have lw := low_bounds w i
  have bw := back_bounds w Q i hw hiQ
  have ew := ng_relation w Q i hw hiQ hwng
  rw [hwv i hiQ] at ew
  have qw := hw.2.2.1 i hiQ
  have cw := carry_bounded w Q hw.2.2.1 (i+1) (by omega)
  have dw := backCarry_bounded w Q (i+1) hw.2.2.1
  simp only [hwl, hwb] at lw bw ew
  have lv := low_bounds v i
  have bv := back_bounds v Q i hv hiQ
  have ev := ng_relation v Q i hv hiQ hvng
  rw [hvs i hiQ] at ev
  have qv := hv.2.2.1 i hiQ
  have cv := carry_bounded v Q hv.2.2.1 (i+1) (by omega)
  have dv := backCarry_bounded v Q (i+1) hv.2.2.1
  simp only [hvl, hvb] at lv bv ev
  have ls := low_bounds s i
  have bs := back_bounds s Q i hs hiQ
  have es := ng_relation s Q i hs hiQ hsng
  rw [hsm i hiQ] at es
  have qs := hs.2.2.1 i hiQ
  have cs := carry_bounded s Q hs.2.2.1 (i+1) (by omega)
  have ds := backCarry_bounded s Q (i+1) hs.2.2.1
  simp only [hsl, hsb] at ls bs es
  have hUpper : w i ≤ 13 := by omega
  have hw9 : w i = 9 := by omega
  unfold NineStep
  refine ⟨hw9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem cycle_exit_seven (x w v s m : Nat → Nat) (P Q i : Nat)
    (h : CycleExitRows x w v s m P Q i 7) : ExitRows x w v s m P Q i := by
  rcases h with h14 | h17
  · exact Or.inl h14
  · exact Or.inr h17.2

private theorem phase_seven
    (x w v s m : Nat → Nat) (P Q i : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hwidth : Q = P+1) (hi0 : 0 < i) (hi : i < P)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ j, j < P → nextColumns x P j = w j)
    (hwv : ∀ j, j < Q → nextColumns w Q j = v j)
    (hvs : ∀ j, j < Q → nextColumns v Q j = s j)
    (hsm : ∀ j, j < Q → nextColumns s Q j = m j)
    (hPhase : Phase x w v s P Q i 7) :
    NineStep x w v s m P Q i 2 ∨ ExitRows x w v s m P Q i := by
  have h := phase_high x w v s m P Q i 7 hx hw hv hs hwidth hi0 hi
    hxg hwng hvng hsng hxw hwv hvs hsm (Or.inr rfl) hPhase
  rcases h with hNine | hExit
  · exact Or.inl hNine
  · exact Or.inr (cycle_exit_seven x w v s m P Q i hExit)

private theorem phase_two
    (x w v s m : Nat → Nat) (P Q i : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hwidth : Q = P+1) (hi0 : 0 < i) (hi : i < P)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ j, j < P → nextColumns x P j = w j)
    (hwv : ∀ j, j < Q → nextColumns w Q j = v j)
    (hvs : ∀ j, j < Q → nextColumns v Q j = s j)
    (hsm : ∀ j, j < Q → nextColumns s Q j = m j)
    (hPhase : Phase x w v s P Q i 2) :
    NineStep x w v s m P Q i 7 := by
  exact phase_low x w v s m P Q i 2 hx hw hv hs hwidth hi0 hi
    hxg hwng hvng hsng hxw hwv hvs hsm (Or.inl rfl) hPhase


private theorem finite_cycle
    (x w v s m : Nat → Nat) (P Q i a : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hwidth : Q = P+1) (hi0 : 0 < i) (hi : i < P)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ j, j < P → nextColumns x P j = w j)
    (hwv : ∀ j, j < Q → nextColumns w Q j = v j)
    (hvs : ∀ j, j < Q → nextColumns v Q j = s j)
    (hsm : ∀ j, j < Q → nextColumns s Q j = m j)
    (ha : a = 6 ∨ a = 7)
    (hLow : carry w 1 = 0) (hPhase : Phase x w v s P Q i a) :
    ∃ n : Nat, i+2*n < P ∧ CycleExitRows x w v s m P Q (i+2*n) a ∧
      ∀ k : Nat, k < n → CyclePair x w v s m P Q (i+2*k) a := by
  have main : ∀ d : Nat, ∀ j : Nat, P-j = d → 0 < j → j < P →
      Phase x w v s P Q j a →
      ∃ n : Nat, j+2*n < P ∧ CycleExitRows x w v s m P Q (j+2*n) a ∧
        ∀ k : Nat, k < n → CyclePair x w v s m P Q (j+2*k) a := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j hDistance hj0 hj hFrame
      have hStep := phase_high x w v s m P Q j a hx hw hv hs hwidth hj0 hj
        hxg hwng hvng hsng hxw hwv hvs hsm ha hFrame
      rcases hStep with hNine | hExit
      · have hPhaseTwo := nine_step_phase x w v s m P Q j (9-a) hNine
        have hj1 : j+1 < P :=
          following_room w P Q j hwidth hLow hj hPhaseTwo.2.2.2.2.2.1
        have hSecond := phase_low x w v s m P Q (j+1) (9-a) hx hw hv hs hwidth
          (by omega) hj1 hxg hwng hvng hsng hxw hwv hvs hsm (by omega) hPhaseTwo
        have hBaseReturn : 9-(9-a) = a := by omega
        rw [hBaseReturn] at hSecond
        have hPhaseSeven := nine_step_phase x w v s m P Q (j+1) a hSecond
        have hj2raw : (j+1)+1 < P :=
          following_room w P Q (j+1) hwidth hLow hj1 hPhaseSeven.2.2.2.2.2.1
        have hIndex : (j+1)+1 = j+2 := by omega
        rw [hIndex] at hPhaseSeven hj2raw
        have hDecrease : P-(j+2) < d := by omega
        obtain ⟨n, hn, he, hPast⟩ :=
          ih (P-(j+2)) hDecrease (j+2) rfl (by omega) hj2raw hPhaseSeven
        have hEnd : j+2*(n+1) = (j+2)+2*n := by omega
        refine ⟨n+1, ?_, ?_, ?_⟩
        · simpa only [hEnd] using hn
        · simpa only [hEnd] using he
        · intro k hk
          by_cases hk0 : k = 0
          · subst k
            change CyclePair x w v s m P Q j a
            exact ⟨hNine, hSecond⟩
          · have hEarlier : k-1 < n := by omega
            have hShift : j+2*k = (j+2)+2*(k-1) := by omega
            rw [hShift]
            exact hPast (k-1) hEarlier
      · refine ⟨0, ?_, ?_, ?_⟩
        · simpa only [Nat.mul_zero, Nat.add_zero] using hj
        · simpa only [Nat.mul_zero, Nat.add_zero] using hExit
        · intro k hk
          omega
  exact main (P-i) i rfl hi0 hi hPhase

private theorem finite_frontier
    (x w v s m : Nat → Nat) (P Q i : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hwidth : Q = P+1) (hi0 : 0 < i) (hi : i < P)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ j, j < P → nextColumns x P j = w j)
    (hwv : ∀ j, j < Q → nextColumns w Q j = v j)
    (hvs : ∀ j, j < Q → nextColumns v Q j = s j)
    (hsm : ∀ j, j < Q → nextColumns s Q j = m j)
    (hLow : carry w 1 = 0) (hPhase : Phase x w v s P Q i 7) :
    ∃ n : Nat, i+2*n < P ∧ ExitRows x w v s m P Q (i+2*n) ∧
      ∀ k : Nat, k < n → NinePair x w v s m P Q (i+2*k) := by
  obtain ⟨n, hn, he, hPast⟩ :=
    finite_cycle x w v s m P Q i 7 hx hw hv hs hwidth hi0 hi
      hxg hwng hvng hsng hxw hwv hvs hsm (Or.inr rfl) hLow hPhase
  refine ⟨n, hn, cycle_exit_seven x w v s m P Q (i+2*n) he, ?_⟩
  intro k hk
  exact hPast k hk

theorem residual_third_zero_nine_frontier
    (x w v s m : Nat → Nat) (P Q : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hroom : 7 < P) (hwidth : Q = P + 1)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ i, i < P → nextColumns x P i = w i)
    (hwv : ∀ i, i < Q → nextColumns w Q i = v i)
    (hvs : ∀ i, i < Q → nextColumns v Q i = s i)
    (hsm : ∀ i, i < Q → nextColumns s Q i = m i)
    (hwp : [w 0,w 1,w 2,w 3,w 4,w 5] = [1,6,8,5,6,14])
    (hvp : [v 0,v 1,v 2,v 3,v 4,v 5] = [2,12,16,10,13,8])
    (hsp : [s 0,s 1,s 2,s 3,s 4,s 5] = [5,5,14,2,7,17])
    (hm5 : m 5 = 15) (hxlast : x 4 = 4 ∧ x 5 = 9) :
    ((x 6 = 9 ∨ x 6 = 11 ∨ x 6 = 12 ∨ x 6 = 13 ∨ x 6 = 14) ∧
    (w 6 = 1 ∨ w 6 = 2 ∨ w 6 = 3 ∨ w 6 = 4 ∨ w 6 = 9) ∧
    m 6 ≠ 9 ∧
    (m 6 = 0 →
      x 6 = 11 ∧ w 6 = 1 ∧ v 6 = 4 ∧ s 6 = 9 ∧
      w 7 = 9 ∧ v 7 = 9 ∧ s 7 = 9 ∧ m 7 = 0 ∧
      x 7 = 7 + 9 * backCarry x P 7 ∧
      carry x 8 = backCarry x P 7 ∧
      carry w 8 = 0 ∧ carry v 8 = 0 ∧ carry s 8 = 1 ∧
      backCarry w Q 8 = 1 ∧ backCarry v Q 8 = 1 ∧ backCarry s Q 8 = 1) ∧
    (x 6 = 14 →
      m 6 = 18 ∧ x 7 = 9 ∧ w 7 = 4 ∧
      backCarry x P 7 = 0 ∧ backCarry x P 8 = 0 ∧
      carry x 8 = 1 ∧ carry w 8 = 0 ∧ carry v 8 = 0 ∧ carry s 8 = 1 ∧
      v 7 = 8 + backCarry w Q 8 ∧
      s 7 = 16 + 2 * backCarry w Q 8 + backCarry v Q 8 ∧
      m 7 = 13 + 4 * backCarry w Q 8 + 2 * backCarry v Q 8 + backCarry s Q 8 ∧
      backCarry w Q 8 + backCarry v Q 8 ≤ 1 ∧ 13 ≤ m 7 ∧ m 7 ≤ 18)) ∧
    (m 6 = 0 → m 8 ≤ 4 ∧
      ∃ n : Nat, 8+2*n < P ∧ ExitRows x w v s m P Q (8+2*n) ∧
        ∀ k : Nat, k < n → NinePair x w v s m P Q (8+2*k)) := by
  have hOld :=
    ResidualThirdColumnSeven.residual_third_column_seven
      x w v s m P Q hx hw hv hs hroom hwidth hxg hwng hvng hsng
      hxw hwv hvs hsm hwp hvp hsp hm5 hxlast
  refine ⟨hOld, ?_⟩
  intro hZero
  obtain ⟨_hx6, _hw6, _hv6, _hs6, _hw7, _hv7, _hs7, _hm7,
    hx7, hcx8, hcw8, hcv8, hcs8, hbw8, hbv8, hbs8⟩ := hOld.2.2.2.1 hZero
  have hFrame : Phase x w v s P Q 8 7 := by
    unfold Phase
    change x 7 = 7 + 9 * backCarry x P 7 ∧
      carry x 8 = backCarry x P 7 ∧
      carry w 8 = 0 ∧ carry v 8 = 0 ∧ carry s 8 = 1 ∧
      backCarry w Q 8 = 1 ∧ backCarry v Q 8 = 1 ∧ backCarry s Q 8 = 1
    exact ⟨hx7, hcx8, hcw8, hcv8, hcs8, hbw8, hbv8, hbs8⟩
  have hw0 : w 0 = 1 := (List.cons.inj hwp).1
  have hLow : carry w 1 = 0 := by simp [carry, hw0]
  have hInterior : 8 < P := by
    simpa only [Nat.reduceAdd] using following_room w P Q 7 hwidth hLow hroom hbw8
  have hStep := phase_seven x w v s m P Q 8 hx hw hv hs hwidth
    (by decide) hInterior hxg hwng hvng hsng hxw hwv hvs hsm hFrame
  have hBound : m 8 ≤ 4 := by
    rcases hStep with hNine | hExit
    · have hm0 : m 8 = 0 := hNine.2.2.2.1
      omega
    · rcases hExit with h14 | h17
      · have hm0 : m 8 = 0 := h14.2.2.2.1
        omega
      · rcases h17 with ⟨_hw, _hx, _hprev, _hback, _hbackNext,
          _hlowX, _hlowW, _hlowV, _hlowS, hValues⟩
        rcases hValues with h14 | h15
        · have hm0 : m 8 = 0 := h14.2.2.1
          omega
        · exact h15.2.2.2.2.2
  refine ⟨hBound, ?_⟩
  exact finite_frontier x w v s m P Q 8 hx hw hv hs hwidth
    (by decide) hInterior hxg hwng hvng hsng hxw hwv hvs hsm hLow hFrame

theorem residual_third_six_seven_nine_frontier
    (x w v s m : Nat → Nat) (P Q i a : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hwidth : Q = P+1) (hi0 : 0 < i) (hBefore : i-1 < P)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ j, j < P → nextColumns x P j = w j)
    (hwv : ∀ j, j < Q → nextColumns w Q j = v j)
    (hvs : ∀ j, j < Q → nextColumns v Q j = s j)
    (hsm : ∀ j, j < Q → nextColumns s Q j = m j)
    (hW0 : w 0 = 1) (ha : a = 6 ∨ a = 7)
    (hFrame : x (i-1) = a + 9 * backCarry x P (i-1) ∧
  carry x i = backCarry x P (i-1) ∧
  carry w i = 0 ∧ carry v i = 0 ∧ carry s i = 1 ∧
  backCarry w Q i = 1 ∧ backCarry v Q i = 1 ∧ backCarry s Q i = 1) :
    m i ≤ 4 ∧ ∃ n : Nat, i+2*n < P ∧ CycleExitRows x w v s m P Q (i+2*n) a ∧
      ∀ k : Nat, k < n → CyclePair x w v s m P Q (i+2*k) a := by
  have hPhase : Phase x w v s P Q i a := hFrame
  have hLow : carry w 1 = 0 := by simp [carry, hW0]
  have hIndex : i-1+1 = i := by omega
  have hBack : backCarry w Q (i-1+1) = 1 := by
    simpa only [hIndex] using hFrame.2.2.2.2.2.1
  have hi : i < P := by
    have hRoom := following_room w P Q (i-1) hwidth hLow hBefore hBack
    simpa only [hIndex] using hRoom
  have hStep := phase_high x w v s m P Q i a hx hw hv hs hwidth hi0 hi
    hxg hwng hvng hsng hxw hwv hvs hsm ha hPhase
  have hBound : m i ≤ 4 := by
    rcases hStep with hNine | hExit
    · have hm0 : m i = 0 := hNine.2.2.2.1
      omega
    · rcases hExit with h14 | h17
      · have hm0 : m i = 0 := h14.2.2.2.1
        omega
      · rcases h17.2 with ⟨_hw, _hx, _hprev, _hback, _hbackNext,
          _hlowX, _hlowW, _hlowV, _hlowS, hValues⟩
        rcases hValues with h14 | h15
        · have hm0 : m i = 0 := h14.2.2.1
          omega
        · exact h15.2.2.2.2.2
  exact ⟨hBound, finite_cycle x w v s m P Q i a hx hw hv hs hwidth hi0 hi
    hxg hwng hvng hsng hxw hwv hvs hsm ha hLow hPhase⟩

#print axioms residual_third_zero_nine_frontier
#print axioms residual_third_six_seven_nine_frontier
end P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier
