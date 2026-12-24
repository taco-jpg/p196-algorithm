import P196.Actual196NongrowthAdjacency.PriorClockTen

/-!
Actual predecessors of the two surviving prior17 heads7,1 and7,6.
All carry bits belong to the supplied original row. The seven-six head
retains both possible width changes. No third coefficient is assumed.
Source-only: this module and pending PriorClockTen need their actual gates.
-/
namespace P196.Actual196NongrowthAdjacency.SevenHeadPredecessors

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
open PriorClockTen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The exact necessary source heads and shared carry cuts. -/
def SevenCases (q : Nat → Nat) (L y : Nat) : Prop :=
  (carry q L = 0 ∧ 3 ≤ L ∧ q 0 = 3 ∧
    carry q 1 = 0 ∧ carry q (L-1) = 1 ∧ carry q 2 = 1 ∧
    ((y = 1 ∧ q 1 = 10 ∧ carry q (L-1-1) = 1) ∨
     (y = 6 ∧ q 1 = 13 ∧ carry q (L-1-1) = 0))) ∨
  (carry q L = 1 ∧ 3 ≤ L ∧ q 0 = 16 ∧ q 1 = 9 ∧ y = 6 ∧
    carry q 1 = 1 ∧ carry q (L-1) = 0 ∧ carry q 2 = 1 ∧
    carry q (L-1-1) = 0)

private theorem nongrowth_second :
    ∀ a : Fin 19, ∀ c : Fin 2, 1 = (a.val+c.val)/10 →
      (1 = a.val%10+(a.val+c.val)%10 → a.val=10 ∧ c.val=1) ∧
      (6 = a.val%10+(a.val+c.val)%10 → a.val=13 ∧ c.val=0) := by
  decide

private theorem growth_second :
    ∀ a : Fin 19, ∀ b c : Fin 2, b.val = (a.val+c.val)/10 →
      (1 = (a.val+1)%10+(16+b.val)%10 → False) ∧
      (6 = (a.val+1)%10+(16+b.val)%10 →
        a.val=9 ∧ b.val=0 ∧ c.val=0) := by
  decide

/-- A seven-one target forces nongrowth source3,10. A seven-six target
allows nongrowth source3,13 or growth source16,9, with original carry cuts. -/
theorem seven_head_predecessor (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hW : 3 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 7)
    (h1 : nextColumns q L 1 = 1 ∨ nextColumns q L 1 = 6) :
    SevenCases q L (nextColumns q L 1) := by
  have hq0b := ha.2.2.1 0 ha.1
  have hcb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hlb := carry_bounded q L ha.2.2.1 1 (Nat.succ_le_of_lt ha.1)
  have hhb := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hl : carry q 1 = q 0 / 10 := by simp only [carry, Nat.add_zero]
  have htop := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at htop
  by_cases hz : carry q L = 0
  · have hL : 3 ≤ L := by simpa only [nextWidth, hz, if_true] using hW
    have he0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hz
    have hc0 : carry q 0 = 0 := rfl
    simp only [Nat.zero_add, Nat.sub_zero, hc0, hz, h0, Nat.add_zero] at he0
    rw [hz] at htop
    have ho : q 0 = 3 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by omega
    have ht := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
    have hhigh := ht.2
    rw [ho.2.2] at hhigh
    have he := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hz
    rw [ho.2.1] at he
    simp only [Nat.add_zero] at he
    have hq1b := ha.2.2.1 1 (by omega)
    have hinnerb := carry_bounded q L ha.2.2.1 (L-1-1) (by omega)
    have hfinite := nongrowth_second
      ⟨q 1, by omega⟩ ⟨carry q (L-1-1), by omega⟩ hhigh
    rcases h1 with hone | hsix
    · have hsource := hfinite.1 (hone.symm.trans he)
      have hl2 : carry q 2 = 1 := by
        have hq1 : q 1 = 10 := hsource.1
        simpa only [hq1, ho.2.1] using ht.1
      exact Or.inl ⟨hz, hL, ho.1, ho.2.1, ho.2.2, hl2,
        Or.inl ⟨hone, hsource.1, hsource.2⟩⟩
    · have hsource := hfinite.2 (hsix.symm.trans he)
      have hl2 : carry q 2 = 1 := by
        have hq1 : q 1 = 13 := hsource.1
        simpa only [hq1, ho.2.1] using ht.1
      exact Or.inl ⟨hz, hL, ho.1, ho.2.1, ho.2.2, hl2,
        Or.inr ⟨hsix, hsource.1, hsource.2⟩⟩
  · have hg : carry q L = 1 := by omega
    have hL2 : 2 ≤ L := by
      have hw : 3 ≤ L+1 := by
        simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using hW
      omega
    have he0 := next_column_overflow_outer q L ha.1 hg
    rw [h0] at he0
    rw [hg] at htop
    have ho : q 0 = 16 ∧ carry q 1 = 1 := by omega
    have ht := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
    have hd := folded_delay_update q L 0 ha.1 ha.2.2.2.1
    simp only [Nat.zero_add, Nat.sub_zero, ho.1] at hd
    have he := folded_emission_overflow q L 1 (by omega) hg
    rw [ho.2, hd] at he
    have hq1b := ha.2.2.1 1 (by omega)
    have hinnerb := carry_bounded q L ha.2.2.1 (L-1-1) (by omega)
    have hfinite := growth_second
      ⟨q 1, by omega⟩ ⟨carry q (L-1), by omega⟩
      ⟨carry q (L-1-1), by omega⟩ ht.2
    rcases h1 with hone | hsix
    · exact (hfinite.1 (hone.symm.trans he)).elim
    · have hsource := hfinite.2 (hsix.symm.trans he)
      have hL3 : 3 ≤ L := by
        by_cases hLtwo : L = 2
        · have hsym := ha.2.2.2.1 0 ha.1
          have heq : q 0 = q 1 := by simpa only [hLtwo] using hsym
          have hq1 := hsource.1
          omega
        · omega
      have hl2 : carry q 2 = 1 := by
        have hq1 : q 1 = 9 := hsource.1
        simpa only [hq1, ho.2] using ht.1
      exact Or.inr ⟨hg, hL3, ho.1, hsource.1, hsix, ho.2,
        hsource.2.1, hl2, hsource.2.2⟩

/-- The target and predecessor are canonical representations of the SAME
ordinary step. The source width remains independent until its carry is known. -/
theorem canonical_seven_head_predecessor
    (n : Nat) (d e : Nat → Nat) (L W : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e W)
    (hW : 3 ≤ W) (h0 : columnSum e W 0 = 7)
    (h1 : columnSum e W 1 = 1 ∨ columnSum e W 1 = 6) :
    nextWidth (columnSum d L) L = W ∧
      SevenCases (columnSum d L) L (columnSum e W 1) := by
  let q := columnSum d L
  obtain ⟨f, hf, hrep⟩ := representation_next n d q L hd (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := canonical_columns_agree (step n) f e
    (nextWidth q L) W hf he
  have hq0 : nextColumns q L 0 = 7 :=
    (hrep 0 (by omega)).symm.trans ((hcols 0 (by omega)).trans h0)
  have hq1 : nextColumns q L 1 = columnSum e W 1 :=
    (hrep 1 (by omega)).symm.trans (hcols 1 (by omega))
  have hqs : nextColumns q L 1 = 1 ∨ nextColumns q L 1 = 6 := by
    rw [hq1]
    exact h1
  have hraw := seven_head_predecessor q L
    (NormalizationBridge.canonical_admissible n d L hd) (by omega) hq0 hqs
  rw [hq1] at hraw
  exact ⟨hw, hraw⟩

/-- Preserve the complete original prior010 classification and classify
one further actual predecessor for its surviving Q-second17 branch. -/
theorem canonical_prior_seventeen_predecessor
    (n : Nat) (a p d e f : Nat → Nat) (K M L W V : Nat)
    (ha : Canonical n a K) (hp : Canonical (step n) p M)
    (hd : Canonical (step (step n)) d L)
    (he : Canonical (step (step (step n))) e W)
    (hf : Canonical (step (step (step (step n)))) f V)
    (hg : carry (columnSum d L) L = 1)
    (hz : carry (columnSum e W) W = 0)
    (hQ0 : columnSum f V 0 = 10) (hQ1 : columnSum f V 1 = 17) :
    carry (columnSum p M) M = 0 ∧ M = L ∧ W = L+1 ∧ V = L+1 ∧
      3 ≤ L ∧ Heads (columnSum d L) (columnSum e W) (columnSum f V) ∧
      columnSum p M 0 = 7 ∧ PreviousCases (columnSum p M) (columnSum d L) ∧
      (columnSum p M 1 = 1 ∨ columnSum p M 1 = 6) ∧
      nextWidth (columnSum a K) K = M ∧
      SevenCases (columnSum a K) K (columnSum p M 1) := by
  obtain ⟨hpzero, hML, hWL, hVL, hL, hheads, hp0, hprevious⟩ :=
    canonical_010_head (step n) p d e f M L W V hp hd he hf hg hz hQ0
      (Or.inr hQ1)
  have hp1 : columnSum p M 1 = 1 ∨ columnSum p M 1 = 6 := by
    rcases hheads.2.2.2 with h8 | h17
    · have hh := h8.1
      omega
    · rcases hprevious with h9 | h3 | h12
      · have hbad := h9.1
        rcases h17.2.2 with ht3 | ht12 <;> omega
      · exact Or.inl h3.2
      · exact Or.inr h12.2
  have hprior := canonical_seven_head_predecessor n a p K M ha hp
    (by omega) hp0 hp1
  exact ⟨hpzero, hML, hWL, hVL, hL, hheads, hp0, hprevious,
    hp1, hprior.1, hprior.2⟩

/-- Literal five actual196 rows, retaining both possible earlier widths. -/
theorem actual196_prior_seventeen_predecessor
    (t : Nat) (a p d e f : Nat → Nat) (K M L W V : Nat)
    (ha : Canonical (orbit 196 t) a K)
    (hp : Canonical (orbit 196 (t+1)) p M)
    (hd : Canonical (orbit 196 (t+2)) d L)
    (he : Canonical (orbit 196 (t+3)) e W)
    (hf : Canonical (orbit 196 (t+4)) f V)
    (hg : carry (columnSum d L) L = 1)
    (hz : carry (columnSum e W) W = 0)
    (hQ0 : columnSum f V 0 = 10) (hQ1 : columnSum f V 1 = 17) :
    carry (columnSum p M) M = 0 ∧ M = L ∧ W = L+1 ∧ V = L+1 ∧
      3 ≤ L ∧ Heads (columnSum d L) (columnSum e W) (columnSum f V) ∧
      columnSum p M 0 = 7 ∧ PreviousCases (columnSum p M) (columnSum d L) ∧
      (columnSum p M 1 = 1 ∨ columnSum p M 1 = 6) ∧
      nextWidth (columnSum a K) K = M ∧
      SevenCases (columnSum a K) K (columnSum p M 1) := by
  exact canonical_prior_seventeen_predecessor (orbit 196 t) a p d e f K M L W V ha
    (by simpa only [orbit] using hp)
    (by simpa only [orbit] using hd)
    (by simpa only [orbit] using he)
    (by simpa only [orbit] using hf) hg hz hQ0 hQ1

#print axioms seven_head_predecessor
#print axioms canonical_seven_head_predecessor
#print axioms canonical_prior_seventeen_predecessor
#print axioms actual196_prior_seventeen_predecessor

end P196.Actual196NongrowthAdjacency.SevenHeadPredecessors
