import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
The complementary actual prior clock10: T grows into R, and R does not
grow into Q, whose first two pair coefficients are10 and8 or17.
Q's third coefficient is unrestricted. A genuine predecessor P of T is
then forced to preserve width. All rows and widths belong to the same
ordinary history. This is separate from the frozen001000 exclusion gate.
Source-only: strict compilation, same-object replay and audits are pending.
-/
namespace P196.Actual196NongrowthAdjacency.PriorClockTen

open Lychrel196 DecimalDigits FoldedDecimal
open DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def afterGrowthThenZero (q : Nat → Nat) (L : Nat) : Nat → Nat :=
  nextColumns (nextColumns q L) (L+1)

def Heads (t r q : Nat → Nat) : Prop :=
  t 0 = 14 ∧ r 0 = 5 ∧ q 0 = 10 ∧
    ((q 1 = 8 ∧ r 1 = 4 ∧ t 1 = 9) ∨
     (q 1 = 17 ∧ r 1 = 8 ∧ (t 1 = 3 ∨ t 1 = 12)))

def PreviousCases (p t : Nat → Nat) : Prop :=
  (t 1 = 9 ∧ p 1 = 4) ∨
  (t 1 = 3 ∧ p 1 = 1) ∨
  (t 1 = 12 ∧ p 1 = 6)

/- These small fixed certificates only instantiate the original folded
equations below. They do not enumerate words, or infer realizability. -/
private theorem odd_zero_guard_inverse :
    ∀ a : Fin 19, ∀ b : Fin 2, 0 = (a.val+b.val)/10 →
      (17 = a.val%10+(a.val+b.val)%10 → a.val=8) ∧
      (9 = a.val%10+(a.val+b.val)%10 → a.val=4) ∧
      (3 = a.val%10+(a.val+b.val)%10 → a.val=1) := by
  decide

private theorem growing_second :
    ∀ a : Fin 19, ∀ b c : Fin 2, b.val = (a.val+c.val)/10 →
      (4 = (a.val+1)%10+(14+b.val)%10 → a.val=9) ∧
      (8 = (a.val+1)%10+(14+b.val)%10 → a.val=3 ∨ a.val=12) := by
  decide

/-- Complete first-two-column consequence for actual growth then nongrowth.
The input width is derived to be at least3; no third coefficient is assumed. -/
theorem growth_nongrowth_head (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hz : carry (nextColumns q L) (L+1) = 0)
    (hQ0 : afterGrowthThenZero q L 0 = 10)
    (hQ1 : afterGrowthThenZero q L 1 = 8 ∨
      afterGrowthThenZero q L 1 = 17) :
    3 ≤ L ∧ Heads q (nextColumns q L) (afterGrowthThenZero q L) := by
  let r := nextColumns q L
  let s := afterGrowthThenZero q L
  change carry r (L+1) = 0 at hz
  change s 0 = 10 at hQ0
  change s 1 = 8 ∨ s 1 = 17 at hQ1
  have hr : Admissible (L+1) r := by
    have h := NormalizationBridge.admissible_next q L ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hs : Admissible (L+1) s := by
    have h := NormalizationBridge.admissible_next r (L+1) hr
    simpa only [nextWidth, hz, if_true] using h
  have hL2 : 2 ≤ L := by
    by_cases hL1 : L = 1
    · have hh := hs.2.2.2.1 0 hs.1
      have heq : s 0 = s 1 := by simpa only [hL1] using hh
      rcases hQ1 with h8 | h17 <;> omega
    · have hpos := ha.1
      omega
  have hr0 := even_no_overflow_inverse r (L+1) 0 5 hr hr.1 hz rfl
    (by simpa only [Nat.sub_zero] using hz) hQ0
  have hrhigh : carry r ((L+1)-1) = 0 := by
    simpa only [Nat.sub_zero] using hr0.2.2
  have houter := next_column_overflow_outer q L ha.1 hg
  change r 0 + 10 * carry q 1 = q 0 + 1 at houter
  have hc1b := carry_bounded q L ha.2.2.1 1 (by omega)
  have hhb := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have ht0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at ht0
  rw [hg] at ht0
  have hq0 : q 0 = 14 := by
    have hR0 := hr0.1
    omega
  have hqc1 : carry q 1 = 1 := by
    have hR0 := hr0.1
    omega
  have hqb := ha.2.2.1 1 (by omega)
  have hcb := carry_bounded q L ha.2.2.1 (L-1-1) (by omega)
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero, hq0] at hd0
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  rw [hqc1, hd0] at he1
  have hfinite := growing_second
    ⟨q 1, by omega⟩ ⟨carry q (L-1), by omega⟩
    ⟨carry q (L-1-1), by omega⟩ ht1
  have hbranches :
      (s 1 = 8 ∧ r 1 = 4 ∧ q 1 = 9) ∨
      (s 1 = 17 ∧ r 1 = 8 ∧ (q 1 = 3 ∨ q 1 = 12)) := by
    rcases hQ1 with h8 | h17
    · have hr1 := even_no_overflow_inverse r (L+1) 1 4 hr (by omega)
        hz hr0.2.1 hrhigh h8
      exact Or.inl ⟨h8, hr1.1, hfinite.1 (hr1.1.symm.trans he1)⟩
    · have hrt := (folded_carry_transition r (L+1) 1 (by omega) hr.2.2.2.1).2
      rw [hrhigh] at hrt
      have hre := folded_emission_no_overflow r (L+1) 1 (by omega)
        hr.2.2.2.1 hz
      rw [hr0.2.1] at hre
      simp only [Nat.add_zero] at hre
      have hrb := hr.2.2.1 1 (by omega)
      have hrc := carry_bounded r (L+1) hr.2.2.1 ((L+1)-1-1) (by omega)
      have hi := odd_zero_guard_inverse
        ⟨r 1, by omega⟩ ⟨carry r ((L+1)-1-1), by omega⟩ hrt
      have hr1 : r 1 = 8 := hi.1 (h17.symm.trans hre)
      exact Or.inr ⟨h17, hr1, hfinite.2 (hr1.symm.trans he1)⟩
  have hL3 : 3 ≤ L := by
    by_cases htwo : L = 2
    · have hsym := ha.2.2.2.1 0 ha.1
      have heq : q 0 = q 1 := by simpa only [htwo] using hsym
      rcases hbranches with h8 | h17
      · have hh := h8.2.2
        omega
      · rcases h17.2.2 with h3 | h12 <;> omega
    · omega
  exact ⟨hL3, hq0, hr0.1, hQ0, hbranches⟩

/-- A genuine predecessor of the resulting outer14 row cannot grow.
The same original carry scan gives its complete allowed second coefficients. -/
theorem outer_fourteen_inverse (p : Nat → Nat) (W : Nat)
    (ha : Admissible W p) (hW : 3 ≤ nextWidth p W)
    (h0 : nextColumns p W 0 = 14)
    (h1 : nextColumns p W 1 = 9 ∨ nextColumns p W 1 = 3 ∨
      nextColumns p W 1 = 12) :
    carry p W = 0 ∧ 3 ≤ W ∧ p 0 = 7 ∧
      PreviousCases p (nextColumns p W) := by
  have hc : carry p W = 0 := by
    by_cases hz : carry p W = 0
    · exact hz
    · have hb := carry_bounded p W ha.2.2.1 W (Nat.le_refl W)
      have hg : carry p W = 1 := by omega
      have ho := next_column_overflow_outer p W ha.1 hg
      have hf : carry p 1 = p 0 / 10 := by simp only [carry, Nat.add_zero]
      have hm := Nat.mod_lt (p 0) (by decide : 0 < 10)
      have hd := Nat.mod_add_div (p 0) 10
      omega
  have hW3 : 3 ≤ W := by simpa only [nextWidth, hc, if_true] using hW
  have hp0 := even_no_overflow_inverse p W 0 7 ha ha.1 hc rfl
    (by simpa only [Nat.sub_zero] using hc) h0
  have hph : carry p (W-1) = 0 := by
    simpa only [Nat.sub_zero] using hp0.2.2
  have ht := (folded_carry_transition p W 1 (by omega) ha.2.2.2.1).2
  rw [hph] at ht
  have he := folded_emission_no_overflow p W 1 (by omega) ha.2.2.2.1 hc
  rw [hp0.2.1] at he
  simp only [Nat.add_zero] at he
  have hpb := ha.2.2.1 1 (by omega)
  have hcb := carry_bounded p W ha.2.2.1 (W-1-1) (by omega)
  have hi := odd_zero_guard_inverse
    ⟨p 1, by omega⟩ ⟨carry p (W-1-1), by omega⟩ ht
  refine ⟨hc, hW3, hp0.1, ?_⟩
  rcases h1 with h9 | h3 | h12
  · exact Or.inl ⟨h9, hi.2.1 (h9.symm.trans he)⟩
  · exact Or.inr (Or.inl ⟨h3, hi.2.2 (h3.symm.trans he)⟩)
  · have hp1 := even_no_overflow_inverse p W 1 6 ha (by omega)
      hc hp0.2.1 hph h12
    exact Or.inr (Or.inr ⟨h12, hp1.1⟩)

/- Only compose the accepted representation_next and canonical uniqueness.
No arbitrary off-width tails of the canonical digit functions are equated. -/
private theorem canonical_next_link (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hd : Canonical n d W) (he : Canonical (step n) e L) :
    nextWidth (columnSum d W) W = L ∧
      ∀ i, i < L → nextColumns (columnSum d W) W i = columnSum e L i := by
  obtain ⟨f, hf, hrep⟩ := representation_next n d (columnSum d W) W hd
    (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := canonical_columns_agree (step n) f e
    (nextWidth (columnSum d W) W) L hf he
  refine ⟨hw, ?_⟩
  intro i hi
  have hi' : i < nextWidth (columnSum d W) W := by omega
  exact (hrep i hi').symm.trans (hcols i hi')

/-- Canonical rows for the same two steps retain both actual widths. -/
theorem canonical_growth_nongrowth_head
    (n : Nat) (d e f : Nat → Nat) (L W V : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e W)
    (hf : Canonical (step (step n)) f V)
    (hg : carry (columnSum d L) L = 1)
    (hz : carry (columnSum e W) W = 0)
    (hQ0 : columnSum f V 0 = 10)
    (hQ1 : columnSum f V 1 = 8 ∨ columnSum f V 1 = 17) :
    3 ≤ L ∧ W = L+1 ∧ V = L+1 ∧
      Heads (columnSum d L) (columnSum e W) (columnSum f V) := by
  obtain ⟨hw, hcolsR⟩ := canonical_next_link n d e L W hd he
  have hw' : W = L+1 := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using hw.symm
  rw [hw'] at he hz hcolsR ⊢
  let r := nextColumns (columnSum d L) L
  have hzR : carry r (L+1) = 0 :=
    (carry_congr_upto r (columnSum e (L+1)) (L+1)
      hcolsR (L+1) (Nat.le_refl _)).trans hz
  obtain ⟨f', hf', hrep⟩ := representation_next (step n) e r (L+1) he
    (fun i hi => (hcolsR i hi).symm)
  have hrw : nextWidth r (L+1) = L+1 := by
    simp only [nextWidth, hzR, if_true]
  rw [hrw] at hf' hrep
  obtain ⟨hv, hcols⟩ := canonical_columns_agree (step (step n)) f' f
    (L+1) V hf' hf
  subst V
  have hcolsQ : ∀ i, i < L+1 →
      afterGrowthThenZero (columnSum d L) L i = columnSum f (L+1) i := by
    intro i hi
    exact (hrep i hi).symm.trans (hcols i hi)
  have hLpos := hd.1
  have h0 : afterGrowthThenZero (columnSum d L) L 0 = 10 :=
    (hcolsQ 0 (by omega)).trans hQ0
  have h1 : afterGrowthThenZero (columnSum d L) L 1 = 8 ∨
      afterGrowthThenZero (columnSum d L) L 1 = 17 := by
    rw [hcolsQ 1 (by omega)]
    exact hQ1
  have hraw := growth_nongrowth_head (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hd) hg hzR h0 h1
  refine ⟨hraw.1, rfl, rfl, ?_⟩
  simpa only [Heads, hcolsR 0 (by omega), hcolsR 1 (by omega),
    hcolsQ 0 (by omega), hcolsQ 1 (by omega)] using hraw.2

/-- The previous source is the supplied actual canonical predecessor, with
its width left independent until its carry is proved zero. -/
theorem canonical_outer_fourteen_inverse
    (n : Nat) (p d : Nat → Nat) (W L : Nat)
    (hp : Canonical n p W) (hd : Canonical (step n) d L)
    (hL : 3 ≤ L) (h0 : columnSum d L 0 = 14)
    (h1 : columnSum d L 1 = 9 ∨ columnSum d L 1 = 3 ∨
      columnSum d L 1 = 12) :
    W = L ∧ carry (columnSum p W) W = 0 ∧ columnSum p W 0 = 7 ∧
      PreviousCases (columnSum p W) (columnSum d L) := by
  obtain ⟨hw, hcols⟩ := canonical_next_link n p d W L hp hd
  have hraw0 : nextColumns (columnSum p W) W 0 = 14 :=
    (hcols 0 (by omega)).trans h0
  have hraw1 : nextColumns (columnSum p W) W 1 = 9 ∨
      nextColumns (columnSum p W) W 1 = 3 ∨
      nextColumns (columnSum p W) W 1 = 12 := by
    rw [hcols 1 (by omega)]
    exact h1
  have hraw := outer_fourteen_inverse (columnSum p W) W
    (NormalizationBridge.canonical_admissible n p W hp) (by omega) hraw0 hraw1
  have hw' : W = L := by
    simpa only [nextWidth, hraw.1, if_true] using hw
  refine ⟨hw', hraw.1, hraw.2.2.1, ?_⟩
  simpa only [PreviousCases, hcols 1 (by omega)] using hraw.2.2.2

/-- The SAME four ordinary canonical rows have the derived exact010 clock
and all three allowed second-column chains, without a Q2 hypothesis. -/
theorem canonical_010_head (n : Nat) (p d e f : Nat → Nat) (M L W V : Nat)
    (hp : Canonical n p M) (hd : Canonical (step n) d L)
    (he : Canonical (step (step n)) e W)
    (hf : Canonical (step (step (step n))) f V)
    (hg : carry (columnSum d L) L = 1)
    (hz : carry (columnSum e W) W = 0)
    (hQ0 : columnSum f V 0 = 10)
    (hQ1 : columnSum f V 1 = 8 ∨ columnSum f V 1 = 17) :
    carry (columnSum p M) M = 0 ∧ M = L ∧ W = L+1 ∧ V = L+1 ∧
      3 ≤ L ∧ Heads (columnSum d L) (columnSum e W) (columnSum f V) ∧
      columnSum p M 0 = 7 ∧ PreviousCases (columnSum p M) (columnSum d L) := by
  have hhead := canonical_growth_nongrowth_head (step n) d e f L W V
    hd he hf hg hz hQ0 hQ1
  have hh := hhead.2.2.2
  have ht1 : columnSum d L 1 = 9 ∨ columnSum d L 1 = 3 ∨
      columnSum d L 1 = 12 := by
    rcases hh.2.2.2 with h8 | h17
    · exact Or.inl h8.2.2
    · exact Or.inr h17.2.2
  have hprev := canonical_outer_fourteen_inverse n p d M L hp hd hhead.1 hh.1 ht1
  exact ⟨hprev.2.1, hprev.1, hhead.2.1, hhead.2.2.1, hhead.1,
    hh, hprev.2.2.1, hprev.2.2.2⟩

/-- Literal actual196 times, with all four supplied canonical rows and no
first-hit or third-coefficient assumption. -/
theorem actual196_prior_ten_head (t : Nat) (p d e f : Nat → Nat) (M L W V : Nat)
    (hp : Canonical (orbit 196 t) p M)
    (hd : Canonical (orbit 196 (t+1)) d L)
    (he : Canonical (orbit 196 (t+2)) e W)
    (hf : Canonical (orbit 196 (t+3)) f V)
    (hg : carry (columnSum d L) L = 1)
    (hz : carry (columnSum e W) W = 0)
    (hQ0 : columnSum f V 0 = 10)
    (hQ1 : columnSum f V 1 = 8 ∨ columnSum f V 1 = 17) :
    carry (columnSum p M) M = 0 ∧ M = L ∧ W = L+1 ∧ V = L+1 ∧
      3 ≤ L ∧ Heads (columnSum d L) (columnSum e W) (columnSum f V) ∧
      columnSum p M 0 = 7 ∧ PreviousCases (columnSum p M) (columnSum d L) := by
  exact canonical_010_head (orbit 196 t) p d e f M L W V hp
    (by simpa only [orbit] using hd)
    (by simpa only [orbit] using he)
    (by simpa only [orbit] using hf) hg hz hQ0 hQ1

#print axioms growth_nongrowth_head
#print axioms outer_fourteen_inverse
#print axioms canonical_growth_nongrowth_head
#print axioms canonical_outer_fourteen_inverse
#print axioms canonical_010_head
#print axioms actual196_prior_ten_head

end P196.Actual196NongrowthAdjacency.PriorClockTen
