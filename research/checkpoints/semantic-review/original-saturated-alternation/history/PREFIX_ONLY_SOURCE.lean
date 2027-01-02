import P196.SaturatedProfile.WholeWordBridge

/-! Source-only consequence of the existing saturation certificate.
No finite transition table is enlarged or recomputed. The clock fixes
the seven nonzero phases; the returned predecessor fixes phase zero.
The resulting overflow calendar alternates at every edge, including
the endpoint seam. This is a necessary projection, not a cap-cycle
existence or exclusion theorem. -/
namespace P196.OriginalMotifSaturatedAlternation
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent4.Saturation P196.Agent4.WholeWord

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Pointwise equality extracted from the existing telescope. -/
private theorem tight_each (u g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → 82 * g i + u (i + 1) ≤ 41 + u i)
    (ht : 82 * total g n + u n = 41 * n + u 0) :
    ∀ i, i < n → 82 * g i + u (i + 1) = 41 + u i := by
  induction n with
  | zero =>
    intro i hi
    omega
  | succ n ih =>
    have hp := budget_telescope u g n (fun i hi => h i (by omega))
    have hs := h n (by omega)
    have hpre : 82 * total g n + u n = 41 * n + u 0 := by
      simp only [total] at ht
      omega
    have hlast : 82 * g n + u (n + 1) = 41 + u n := by
      simp only [total] at ht
      omega
    intro i hi
    by_cases hin : i < n
    · exact ih (fun j hj => h j (by omega)) hpre i hin
    · have hni : i = n := by omega
      subst i
      exact hlast

/-- Every original certificate inequality is tight on a saturated
closed prefix path. Both the inequality and its clock consequence
come from the qualified prefix_certificate. -/
theorem saturated_closed_prefix_edge_tight
    (s : Nat → Prefix) (e : Nat → Nat) (p : Nat)
    (hv : ∀ i, i < p → Valid (s i))
    (he : ∀ i, i < p → e i ≤ 1)
    (hs : ∀ i, i < p → (advance (s i) (e i)).1 = s (i + 1))
    (hclose : s p = s 0)
    (hsaturated : 2 * total (fun i => (advance (s i) (e i)).2) p = p) :
    ∀ i, i < p →
      82 * (advance (s i) (e i)).2 + potential (s (i + 1)) =
        41 + potential (s i) ∧
      clock (s (i + 1)) = (clock (s i) + 1) % 8 := by
  let g := fun i => (advance (s i) (e i)).2
  have hc : ∀ i, i < p →
      82 * g i + potential (s (i + 1)) ≤ 41 + potential (s i) ∧
      (82 * g i + potential (s (i + 1)) = 41 + potential (s i) →
        clock (s (i + 1)) = (clock (s i) + 1) % 8) := by
    intro i hi
    have h := prefix_certificate (s i) (e i) (hv i hi) (he i hi)
    simpa only [hs i hi] using h
  have ht : 82 * total g p + potential (s p) =
      41 * p + potential (s 0) := by
    rw [hclose]
    change 2 * total g p = p at hsaturated
    omega
  have htight := tight_each (fun i => potential (s i)) g p
    (fun i hi => (hc i hi).1) ht
  intro i hi
  exact ⟨htight i hi, (hc i hi).2 (htight i hi)⟩

private theorem clock_lt_eight (s : Prefix) : clock s < 8 := by
  rcases s with ⟨a, b, c⟩
  unfold clock
  split <;> omega

private theorem clock_seven_state (s : Prefix) (h : clock s = 7) :
    s = ⟨17, 13, 14⟩ := by
  rcases s with ⟨a, b, c⟩
  simp only [clock] at h
  split at h <;> simp_all

private theorem nonzero_clock_overflow (s : Prefix) (e : Nat)
    (he : e ≤ 1) (hc : clock s ≠ 0) :
    (advance s e).2 = clock s % 2 := by
  have hbits : e = 0 ∨ e = 1 := by omega
  rcases hbits with rfl | rfl
  all_goals
    rcases s with ⟨a, b, c⟩
    simp only [clock] at hc
    split at hc <;> simp_all [clock, advance]

private theorem seventh_successor (e : Nat) (he : e ≤ 1) :
    (advance ⟨17, 13, 14⟩ e).1 = ⟨8, 12, 9⟩ := by
  have hbits : e = 0 ∨ e = 1 := by omega
  rcases hbits with rfl | rfl <;> rfl

private theorem zeroth_overflow (e : Nat) (he : e ≤ 1) :
    (advance ⟨8, 12, 9⟩ e).2 = 0 := by
  have hbits : e = 0 ∨ e = 1 := by omega
  rcases hbits with rfl | rfl <;> rfl

/-- Clock zero is not decoded by the clock definition alone.
The actual returned predecessor supplies the missing state identity. -/
private theorem closed_clock_overflow_parity
    (s : Nat → Prefix) (e : Nat → Nat) (p : Nat) (hp : 0 < p)
    (he : ∀ i, i < p → e i ≤ 1)
    (hs : ∀ i, i < p → (advance (s i) (e i)).1 = s (i + 1))
    (hclose : s p = s 0)
    (hc : ∀ i, i < p → clock (s (i + 1)) = (clock (s i) + 1) % 8) :
    ∀ i, i < p → (advance (s i) (e i)).2 = clock (s i) % 2 := by
  intro i hi
  by_cases hz : clock (s i) = 0
  · let j := if i = 0 then p - 1 else i - 1
    have hj : j < p := by
      dsimp only [j]
      split <;> omega
    have hsucc : s (j + 1) = s i := by
      by_cases hi0 : i = 0
      · have hjp : j + 1 = p := by
          dsimp only [j]
          rw [if_pos hi0]
          omega
        rw [hjp, hclose, hi0]
      · have hji : j + 1 = i := by
          dsimp only [j]
          rw [if_neg hi0]
          omega
        rw [hji]
    have hstep := hc j hj
    rw [hsucc, hz] at hstep
    have hbound := clock_lt_eight (s j)
    have hseven : clock (s j) = 7 := by omega
    have hstate := clock_seven_state (s j) hseven
    have hiState : s i = ⟨8, 12, 9⟩ := by
      calc
        s i = s (j + 1) := hsucc.symm
        _ = (advance (s j) (e j)).1 := (hs j hj).symm
        _ = ⟨8, 12, 9⟩ := by
          rw [hstate]
          exact seventh_successor (e j) (he j hj)
    rw [hiState]
    exact zeroth_overflow (e i) (he i hi)
  · exact nonzero_clock_overflow (s i) (e i) (he i hi) hz

/-- The exact finite clock itinerary forces alternating overflow,
including the last-to-first edge. No incoming-carry uniqueness is assumed. -/
theorem clocked_closed_prefix_alternates
    (s : Nat → Prefix) (e : Nat → Nat) (p : Nat) (hp : 0 < p)
    (he : ∀ i, i < p → e i ≤ 1)
    (hs : ∀ i, i < p → (advance (s i) (e i)).1 = s (i + 1))
    (hclose : s p = s 0)
    (hc : ∀ i, i < p → clock (s (i + 1)) = (clock (s i) + 1) % 8) :
    ∀ i, i < p →
      (advance (s i) (e i)).2 +
        (advance (s ((i + 1) % p)) (e ((i + 1) % p))).2 = 1 := by
  have hpar := closed_clock_overflow_parity s e p hp he hs hclose hc
  intro i hi
  have hn : (i + 1) % p < p := Nat.mod_lt (i + 1) hp
  have hphase : s ((i + 1) % p) = s (i + 1) := by
    by_cases hnext : i + 1 < p
    · rw [Nat.mod_eq_of_lt hnext]
    · have hlast : i + 1 = p := by omega
      rw [hlast, Nat.mod_self, hclose]
  have hnow := hpar i hi
  have hthen := hpar ((i + 1) % p) hn
  have hclockphase : clock (s ((i + 1) % p)) = clock (s (i + 1)) :=
    congrArg clock hphase
  rw [hclockphase] at hthen
  have hstep := hc i hi
  have hbound := clock_lt_eight (s i)
  omega

/-- Positive saturated closed paths in the original prefix relation
have an alternating growth calendar for every period. -/
theorem saturated_closed_prefix_alternates
    (s : Nat → Prefix) (e : Nat → Nat) (p : Nat) (hp : 0 < p)
    (hv : ∀ i, i < p → Valid (s i))
    (he : ∀ i, i < p → e i ≤ 1)
    (hs : ∀ i, i < p → (advance (s i) (e i)).1 = s (i + 1))
    (hclose : s p = s 0)
    (hsaturated : 2 * total (fun i => (advance (s i) (e i)).2) p = p) :
    ∀ i, i < p →
      (advance (s i) (e i)).2 +
        (advance (s ((i + 1) % p)) (e ((i + 1) % p))).2 = 1 := by
  have h := saturated_closed_prefix_edge_tight s e p hv he hs hclose hsaturated
  exact clocked_closed_prefix_alternates s e p hp he hs hclose
    (fun i hi => (h i hi).2)

/-- Actual whole-word specialization. The representation, incoming
carry, width gain, and endpoint prefix are the original qualified ones. -/
theorem actual_saturated_prefix_alternates
    (q : Nat → Nat) (L p : Nat) (hp : 0 < p)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hreturn : prefix3 (iterPairs q L p).2 = prefix3 q)
    (hwidth : 2 * (iterPairs q L p).1 = 2 * L + p) :
    ∀ i, i < p → overflowAt q L i + overflowAt q L ((i + 1) % p) = 1 := by
  let s := fun i => prefix3 (iterPairs q L i).2
  let e := fun i => carry (iterPairs q L i).2 ((iterPairs q L i).1 - 3)
  have hv : ∀ i, i < p → Valid (s i) := by
    intro i hi
    have had := CarryHistory.iterPairs_admissible q L i ha
    have hw := iterPairs_width_ge q L i
    exact ⟨had.2.1, had.2.2.1 0 (by omega),
      had.2.2.1 1 (by omega), had.2.2.1 2 (by omega)⟩
  have he : ∀ i, i < p → e i ≤ 1 := by
    intro i hi
    have had := CarryHistory.iterPairs_admissible q L i ha
    exact carry_bounded (iterPairs q L i).2 (iterPairs q L i).1
      had.2.2.1 ((iterPairs q L i).1 - 3) (by omega)
  have hs : ∀ i, i < p → (advance (s i) (e i)).1 = s (i + 1) := by
    intro i hi
    exact congrArg Prod.fst (iterPairs_prefix_evolution q L i ha hL)
  have hg : (fun i => (advance (s i) (e i)).2) = overflowAt q L := by
    funext i
    exact congrArg Prod.snd (iterPairs_prefix_evolution q L i ha hL)
  have hclose : s p = s 0 := by
    simpa only [s, iterPairs] using hreturn
  have hid := actual_width_overflow_identity q L p ha
  have hsat : 2 * total (fun i => (advance (s i) (e i)).2) p = p := by
    rw [hg]
    omega
  have halt := saturated_closed_prefix_alternates s e p hp hv he hs hclose hsat
  intro i hi
  have h := halt i hi
  have hnow := congrFun hg i
  have hnext := congrFun hg ((i + 1) % p)
  rw [hnow, hnext] at h
  exact h

/-- A precise limitation of the prefix projection: a tight edge need
not determine its incoming inner carry. This is not a legal-cap cycle. -/
theorem tight_prefix_inner_carry_ambiguous :
    advance ⟨17, 5, 0⟩ 0 = advance ⟨17, 5, 0⟩ 1 ∧
      82 * (advance ⟨17, 5, 0⟩ 0).2 +
          potential (advance ⟨17, 5, 0⟩ 0).1 =
        41 + potential ⟨17, 5, 0⟩ ∧
      (0 : Nat) ≠ 1 := by
  decide

#print axioms P196.OriginalMotifSaturatedAlternation.saturated_closed_prefix_edge_tight
#print axioms P196.OriginalMotifSaturatedAlternation.clocked_closed_prefix_alternates
#print axioms P196.OriginalMotifSaturatedAlternation.saturated_closed_prefix_alternates
#print axioms P196.OriginalMotifSaturatedAlternation.actual_saturated_prefix_alternates
#print axioms P196.OriginalMotifSaturatedAlternation.tight_prefix_inner_carry_ambiguous
end P196.OriginalMotifSaturatedAlternation
