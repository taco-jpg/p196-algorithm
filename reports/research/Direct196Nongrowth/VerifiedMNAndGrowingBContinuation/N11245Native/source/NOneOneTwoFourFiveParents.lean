import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED at construction.
SAME-predecessor classification of the supplied canonical [1,1,2,4,5] row.
Existing no_overflow_outer_ge_two excludes the nongrowing phase. Literal old outer-one
cells give the leading coefficient10. All growing binary phases and the inner reflected
bit remain explicit; no inverse/rank enumeration or additional caller premise is used.
-/
namespace P196.Direct196Nongrowth.NOneOneTwoFourFiveParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

private theorem fringe_carry_equations (q : Nat→Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) :
    carry q (i+1)=(q i+carry q i)/10 ∧
      backCarry q N i=(q i+backCarry q N (i+1))/10 := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    folded_carry_transition q N i hi hq.2.2.2.1

private theorem canonical_next_map
    (n s : Nat) (b d : Nat → Nat) (K L : Nat)
    (hb : Canonical (orbit n s) b K)
    (hd : Canonical (orbit n (s + 1)) d L) :
    nextWidth (columnSum b K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum b K) K i = columnSum d L i := by
  let q : Nat → Nat := columnSum b K
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n s) b q K hb
    (fun _ _ => rfl)
  have hdStep : Canonical (step (orbit n s)) d L := hd
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n s)) f d (nextWidth q K) L hf hdStep
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by rw [hw]; exact hi)).symm.trans
    (hcols i (by rw [hw]; exact hi))

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) :
    b = 1 := by omega

private theorem one_step_clock (t : Nat) (ht : 1 ≤ t) :
    (t - 1) + 1 = t := by
  omega

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem scalar_growing_four_after_thirteen (x c b z : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1) (_hz : z ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : b = (x + z) / 10)
    (_he : 10 * c = x + b) :
    x = 9 * c ∧ b = c := by
  omega

private theorem scalar_growing_small_offset (s x c b z h : Nat)
    (_hs0 : 1 ≤ s) (_hs8 : s ≤ 8)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1)
    (_hz : z ≤ 1) (_hh : h ≤ 1)
    (_hc : c = (x + h) / 10) (_hr : b = (x + z) / 10)
    (_he : s + 10 * c = x + b) :
    x = s + 9 * c ∧ b = c := by
  omega

private theorem scalar_phase_order (a b : Nat)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_he : a = (9 * a + b) / 10) :
    a ≤ b := by
  omega

private theorem cancel_zero_phase (s x c h b : Nat)
    (he : s + 10 * (c + h) = x + 9 * h + h + b) :
    s + 10 * c = x + b := by
  omega

private def OuterCell (out x u b : Nat) : Prop :=
  x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧
  u = x/10 ∧ 1 = (x+b)/10 ∧ out + 10*u = x+1

private theorem actual_outer_cell (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1) :
    OuterCell (nextColumns q L 0) (q 0) (carry q 1) (carry q (L-1)) := by
  have hh := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hh
  exact ⟨ha.2.2.1 0 ha.1,
    carry_bounded q L ha.2.2.1 1 (Nat.succ_le_of_lt ha.1),
    carry_bounded q L ha.2.2.1 (L-1) (Nat.sub_le L 1),
    rfl, hg.symm.trans hh, next_column_overflow_outer q L ha.1 hg⟩

private theorem outer1 (x u b : Nat) (h : OuterCell 1 x u b) :
    x = 10 ∧ u = 1 := by
  rcases h with ⟨hx, hu, hb, huq, hbq, he⟩
  by_cases hu0 : u = 0
  · omega
  · have hu1 : u = 1 := by omega
    exact ⟨by omega, hu1⟩


private theorem cancel_outer_ten (x c b : Nat)
    (he : 1 + 10 * (c + 1) = x + 10 + 1 + b) :
    10 * c = x + b := by
  omega

private theorem cancel_base_two (s x c h b : Nat)
    (he : (s + 2) + 10 * (c + h) = x + (2 + 9 * h) + h + b) :
    s + 10 * c = x + b := by
  omega

private theorem output_width (q : Nat → Nat) (M : Nat)
    (hq : Admissible M q) (hM : 5 ≤ M)
    (h0 : q 0 = 1) (h1 : q 1 = 1) (h2 : q 2 = 2)
    (h3 : q 3 = 4) (h4 : q 4 = 5) : 9 ≤ M := by
  have hCases : M = 5 ∨ M = 6 ∨ M = 7 ∨ M = 8 ∨ 9 ≤ M := by omega
  have hs := hq.2.2.2.1 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hM)
  rcases hCases with rfl | rfl | rfl | rfl | hNine
  · have hMirror : q 4 = q 0 := hs
    omega
  · have hMirror : q 4 = q 1 := hs
    omega
  · have hMirror : q 4 = q 2 := hs
    omega
  · have hMirror : q 4 = q 3 := hs
    omega
  · exact hNine

private theorem growing_ports (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hGrow : carry q N = 1)
    (h0 : nextColumns q N 0 = 1) (h1 : nextColumns q N 1 = 1)
    (h2 : nextColumns q N 2 = 2) (h3 : nextColumns q N 3 = 4)
    (h4 : nextColumns q N 4 = 5) :
    q 0 = 10 ∧ q 1 = 9 * carry q 2 ∧
      q 2 = 2 + 9 * carry q 3 ∧ q 3 = 2 + 9 * carry q 4 ∧
      q 4 = 3 + 9 * carry q 5 ∧ carry q 1 = 1 ∧
      backCarry q N 1 = carry q 2 ∧ backCarry q N 2 = carry q 3 ∧
      backCarry q N 3 = carry q 4 ∧ backCarry q N 4 = carry q 5 ∧
      carry q 2 ≤ carry q 3 ∧ carry q 2 ≤ 1 ∧ carry q 3 ≤ 1 ∧
      carry q 4 ≤ 1 ∧ carry q 5 ≤ 1 ∧ backCarry q N 5 ≤ 1 := by
  have hIndex (a : Nat) (ha : a < 5) : a < N :=
    Nat.lt_of_lt_of_le ha hN
  have hBound (a : Nat) (ha : a < 5) : q a ≤ 18 :=
    hq.2.2.1 a (hIndex a ha)
  have hLowBit (a : Nat) (ha : a ≤ 5) : carry q a ≤ 1 :=
    carry_bounded q N hq.2.2.1 a (Nat.le_trans ha hN)
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N-a) (Nat.sub_le N a)
  have hBack0 : backCarry q N 0 = 1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  obtain ⟨hQ0,hLow1⟩ := outer1 (q 0) (carry q 1) (carry q (N-1))
    (by simpa only [h0] using actual_outer_cell q N hq hGrow)
  have hDiv1 : carry q 2 = (q 1 + 1) / 10 := by
    rw [carry,hLow1]
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  have hEq1 := growing_balance q N 1 hq (by decide) (hIndex 1 (by decide)) hGrow
  rw [h1,hQ0,hLow1,hBack0] at hEq1
  have hEq1' : 10 * carry q 2 = q 1 + backCarry q N 1 :=
    cancel_outer_ten (q 1) (carry q 2) (backCarry q N 1) hEq1
  have hForm1 := scalar_growing_four_after_thirteen
    (q 1) (carry q 2) (backCarry q N 1) (backCarry q N 2)
    (hBound 1 (by decide)) (hLowBit 2 (by decide)) (hBit 1) (hBit 2)
    hDiv1 hStep1 hEq1'
  have hDiv2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).1
  have hStep2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).2
  have hEq2 := growing_balance q N 2 hq (by decide) (hIndex 2 (by decide)) hGrow
  rw [h2,hForm1.1,hForm1.2] at hEq2
  have hEq2' : 2 + 10 * carry q 3 = q 2 + backCarry q N 2 :=
    cancel_zero_phase 2 (q 2) (carry q 3) (carry q 2) (backCarry q N 2) hEq2
  have hForm2 := scalar_growing_small_offset
    2 (q 2) (carry q 3) (backCarry q N 2) (backCarry q N 3) (carry q 2)
    (by decide) (by decide) (hBound 2 (by decide)) (hLowBit 3 (by decide))
    (hBit 2) (hBit 3) (hLowBit 2 (by decide)) hDiv2 hStep2 hEq2'
  have hDiv3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).1
  have hStep3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).2
  have hEq3 := growing_balance q N 3 hq (by decide) (hIndex 3 (by decide)) hGrow
  rw [h3,hForm2.1,hForm2.2] at hEq3
  have hEq3' : 2 + 10 * carry q 4 = q 3 + backCarry q N 3 :=
    cancel_base_two 2 (q 3) (carry q 4) (carry q 3) (backCarry q N 3) hEq3
  have hForm3 := scalar_growing_small_offset
    2 (q 3) (carry q 4) (backCarry q N 3) (backCarry q N 4) (carry q 3)
    (by decide) (by decide) (hBound 3 (by decide)) (hLowBit 4 (by decide))
    (hBit 3) (hBit 4) (hLowBit 3 (by decide)) hDiv3 hStep3 hEq3'
  have hDiv4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).1
  have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
  have hEq4 := growing_balance q N 4 hq (by decide) (hIndex 4 (by decide)) hGrow
  rw [h4,hForm3.1,hForm3.2] at hEq4
  have hEq4' : 3 + 10 * carry q 5 = q 4 + backCarry q N 4 :=
    cancel_base_two 3 (q 4) (carry q 5) (carry q 4) (backCarry q N 4) hEq4
  have hForm4 := scalar_growing_small_offset
    3 (q 4) (carry q 5) (backCarry q N 4) (backCarry q N 5) (carry q 4)
    (by decide) (by decide) (hBound 4 (by decide)) (hLowBit 5 (by decide))
    (hBit 4) (hBit 5) (hLowBit 4 (by decide)) hDiv4 hStep4 hEq4'
  have hOrder : carry q 2 ≤ carry q 3 := by
    have hTransition := hStep1
    rw [hForm1.1,hForm1.2,hForm2.2] at hTransition
    exact scalar_phase_order (carry q 2) (carry q 3)
      (hLowBit 2 (by decide)) (hLowBit 3 (by decide)) hTransition
  exact ⟨hQ0,hForm1.1,hForm2.1,hForm3.1,hForm4.1,hLow1,
    hForm1.2,hForm2.2,hForm3.2,hForm4.2,hOrder,
    hLowBit 2 (by decide),hLowBit 3 (by decide),hLowBit 4 (by decide),
    hLowBit 5 (by decide),hBit 5⟩

theorem n_11245_predecessor_profiles (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N)
    (h0 : nextColumns q N 0 = 1) (h1 : nextColumns q N 1 = 1)
    (h2 : nextColumns q N 2 = 2) (h3 : nextColumns q N 3 = 4)
    (h4 : nextColumns q N 4 = 5) :
    carry q N = 1 ∧ q 0 = 10 ∧ q 1 = 9 * carry q 2 ∧
      q 2 = 2 + 9 * carry q 3 ∧ q 3 = 2 + 9 * carry q 4 ∧
      q 4 = 3 + 9 * carry q 5 ∧ carry q 1 = 1 ∧
      backCarry q N 1 = carry q 2 ∧ backCarry q N 2 = carry q 3 ∧
      backCarry q N 3 = carry q 4 ∧ backCarry q N 4 = carry q 5 ∧
      carry q 2 ≤ carry q 3 ∧ carry q 2 ≤ 1 ∧ carry q 3 ≤ 1 ∧
      carry q 4 ≤ 1 ∧ carry q 5 ≤ 1 ∧ backCarry q N 5 ≤ 1 := by
  have hGrow : carry q N = 1 := by
    apply bit_one (carry q N) (carry_bounded q N hq.2.2.1 N (Nat.le_refl N))
    intro hZero
    have hLower := DecimalPrefixObstruction.no_overflow_outer_ge_two q N hq hZero
    rw [h0] at hLower
    omega
  exact ⟨hGrow,growing_ports q N hq hN hGrow h0 h1 h2 h3 h4⟩

theorem n_11245_same_predecessor
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (p m : Nat → Nat) (P M : Nat)
    (hp : Canonical (orbit n (t - 1)) p P)
    (hm : Canonical (orbit n t) m M) (hM : 5 ≤ M)
    (hWord : columnSum m M 0 = 1 ∧ columnSum m M 1 = 1 ∧
      columnSum m M 2 = 2 ∧ columnSum m M 3 = 4 ∧ columnSum m M 4 = 5) :
    9 ≤ M ∧ 8 ≤ P ∧ carry (columnSum p P) P = 1 ∧ P + 1 = M ∧
      nextWidth (columnSum p P) P = M ∧
      (∀ i, i < M → nextColumns (columnSum p P) P i = columnSum m M i) ∧
      (columnSum p P) 0 = 10 ∧ (columnSum p P) 1 = 9 * carry (columnSum p P) 2 ∧
      (columnSum p P) 2 = 2 + 9 * carry (columnSum p P) 3 ∧ (columnSum p P) 3 = 2 + 9 * carry (columnSum p P) 4 ∧
      (columnSum p P) 4 = 3 + 9 * carry (columnSum p P) 5 ∧ carry (columnSum p P) 1 = 1 ∧
      backCarry (columnSum p P) P 1 = carry (columnSum p P) 2 ∧ backCarry (columnSum p P) P 2 = carry (columnSum p P) 3 ∧
      backCarry (columnSum p P) P 3 = carry (columnSum p P) 4 ∧ backCarry (columnSum p P) P 4 = carry (columnSum p P) 5 ∧
      carry (columnSum p P) 2 ≤ carry (columnSum p P) 3 ∧ carry (columnSum p P) 2 ≤ 1 ∧ carry (columnSum p P) 3 ≤ 1 ∧
      carry (columnSum p P) 4 ≤ 1 ∧ carry (columnSum p P) 5 ≤ 1 ∧ backCarry (columnSum p P) P 5 ≤ 1 := by
  have _positiveSeed : 0 < n := hn
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  have hmNext : Canonical (orbit n ((t - 1) + 1)) m M := by
    rw [one_step_clock t ht]
    exact hm
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) p m P M hp hmNext
  have hpA : Admissible P (columnSum p P) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) p P hp
  have hmA : Admissible M (columnSum m M) :=
    NormalizationBridge.canonical_admissible (orbit n t) m M hm
  have hM9 := output_width (columnSum m M) M hmA hM h0 h1 h2 h3 h4
  have hP8 : 8 ≤ P := by
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hP5 : 5 ≤ P := Nat.le_trans (by decide : 5 ≤ 8) hP8
  have hOut0 := (hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hM)).trans h0
  have hOut1 := (hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hM)).trans h1
  have hOut2 := (hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 5) hM)).trans h2
  have hOut3 := (hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hM)).trans h3
  have hOut4 := (hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hM)).trans h4
  have hPorts := n_11245_predecessor_profiles (columnSum p P) P hpA hP5
    hOut0 hOut1 hOut2 hOut3 hOut4
  have hLarger : P + 1 = M := by
    simpa only [nextWidth,hPorts.1,if_neg,Nat.one_ne_zero] using hWidth
  exact ⟨hM9,hP8,hPorts.1,hLarger,hWidth,hMap,hPorts.2⟩

#print axioms n_11245_predecessor_profiles
#print axioms n_11245_same_predecessor
end P196.Direct196Nongrowth.NOneOneTwoFourFiveParents
