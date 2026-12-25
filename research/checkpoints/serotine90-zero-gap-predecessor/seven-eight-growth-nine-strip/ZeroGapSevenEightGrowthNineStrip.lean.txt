import P196.Foundations.IncomingCarry

/-!
An actual growth step that emits a neutral-nine strip forces alternating
source residues. All carry equalities refer to the SAME finite word.
The seed residues are two or three; the alternating partners are seven
or six. The terminal statement uses the literal even-centre growth output.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The residue at the seed index is r; each emitted nine flips it to 9-r. -/
def growthStripResidue (r u i : Nat) : Nat :=
  if (i-(u-1))%2 = 0 then r else 9-r

private theorem reset_at_non_nine
    (g : Nat → Nat) (W i : Nat) (ha : Admissible W g)
    (hi : i < W) (hne : g i ≠ 9) :
    carry g (i+1) = carry g (W-i) := by
  have ht := folded_carry_transition g W i hi ha.2.2.2.1
  have hb0 := carry_bounded g W ha.2.2.1 i (Nat.le_of_lt hi)
  have hb1 := carry_bounded g W ha.2.2.1 (W-1-i)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
  have heq : (g i+carry g i)/10 = (g i+carry g (W-1-i))/10 := by
    by_cases hsame : (g i+carry g i)/10 = (g i+carry g (W-1-i))/10
    · exact hsame
    · exact False.elim (hne
        ((IncomingCarry.column_transfer_ne_iff (g i) (carry g i)
          (carry g (W-1-i)) (ha.2.2.1 i hi) hb0 hb1).mp hsame).2)
  exact ht.1.trans (heq.trans ht.2.symm)

private theorem neutral_emission_reduce (a B p b t : Nat)
    (h : 9+10*(t+p) = B+(a+9*p)+p+b) :
    B+a+b = 9+10*t := by
  omega

private theorem neutral_source_not_nine (a B b t : Nat)
    (ha0 : 1 ≤ a) (ha8 : a ≤ 8) (hb : b ≤ 1)
    (h : B+a+b = 9+10*t) : B ≠ 9 := by
  omega

private theorem neutral_source_residue (a B b t : Nat)
    (ha8 : a ≤ 8) (hreset : t = b)
    (h : B+a+b = 9+10*t) : B = (9-a)+9*t := by
  omega

private theorem successor_cut (W i : Nat) (hi : i+1 < W) :
    W-(i+1)+1 = W-i := by
  omega

private theorem growth_nine_step
    (g : Nat → Nat) (W i a : Nat) (ha : Admissible W g)
    (hi : i+1 < W) (hc : carry g W = 1)
    (ha0 : 1 ≤ a) (ha8 : a ≤ 8)
    (hprev : g i = a+9*carry g (i+1))
    (hmatch : carry g (i+1) = carry g (W-i))
    (h9 : nextColumns g W (i+1) = 9) :
    g (i+1) = (9-a)+9*carry g (i+1+1) ∧
      carry g (i+1+1) = carry g (W-(i+1)) := by
  have hcut := successor_cut W i hi
  have he := next_column_overflow_interior g W (i+1)
    (Nat.succ_pos i) hi ha.2.2.2.1 hc
  rw [h9, Nat.add_sub_cancel, hcut, ← hmatch, hprev] at he
  have hlinear := neutral_emission_reduce a (g (i+1)) (carry g (i+1))
    (carry g (W-(i+1))) (carry g (i+1+1)) he
  have hb := carry_bounded g W ha.2.2.1 (W-(i+1)) (Nat.sub_le _ _)
  have hne := neutral_source_not_nine a (g (i+1))
    (carry g (W-(i+1))) (carry g (i+1+1)) ha0 ha8 hb hlinear
  have hreset := reset_at_non_nine g W (i+1) ha hi hne
  exact ⟨neutral_source_residue a (g (i+1)) (carry g (W-(i+1)))
    (carry g (i+1+1)) ha8 hreset hlinear, hreset⟩

private theorem seed_quotient (r c : Nat)
    (hr : r = 2 ∨ r = 3) (hc : c ≤ 1) : (r+9+c)/10 = 1 := by
  rcases hr with hr | hr <;> omega

private theorem growth_seed
    (g : Nat → Nat) (W i r : Nat) (ha : Admissible W g)
    (hi : i < W) (hr : r = 2 ∨ r = 3) (hseed : g i = r+9) :
    g i = r+9*carry g (i+1) ∧
      carry g (i+1) = carry g (W-i) := by
  have ht := folded_carry_transition g W i hi ha.2.2.2.1
  have hb0 := carry_bounded g W ha.2.2.1 i (Nat.le_of_lt hi)
  have hb1 := carry_bounded g W ha.2.2.1 (W-1-i)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hlo : carry g (i+1) = 1 := by
    rw [ht.1, hseed]
    exact seed_quotient r (carry g i) hr hb0
  have hhi : carry g (W-i) = 1 := by
    rw [ht.2, hseed]
    exact seed_quotient r (carry g (W-1-i)) hr hb1
  refine ⟨?_, hlo.trans hhi.symm⟩
  simpa only [hlo, Nat.mul_one] using hseed

private theorem alternating_bounds (r d : Nat) (hr : r = 2 ∨ r = 3) :
    1 ≤ (if d%2 = 0 then r else 9-r) ∧
      (if d%2 = 0 then r else 9-r) ≤ 8 := by
  by_cases hd : d%2 = 0
  · simp only [if_pos hd]
    rcases hr with hr | hr <;> omega
  · simp only [if_neg hd]
    rcases hr with hr | hr <;> omega

private theorem alternating_flip (r d : Nat) (hr : r = 2 ∨ r = 3) :
    9-(if d%2 = 0 then r else 9-r) =
      (if (d+1)%2 = 0 then r else 9-r) := by
  have hr9 : r ≤ 9 := by omega
  by_cases hd : d%2 = 0
  · have hn : (d+1)%2 ≠ 0 := by omega
    simp only [if_pos hd, if_neg hn]
  · have hn : (d+1)%2 = 0 := by omega
    simp only [if_neg hd, if_pos hn] <;> omega

private theorem seed_index (W u v : Nat)
    (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ W) : u-1 < W := by
  omega

private theorem offset_step_indices (W u v d : Nat)
    (hu : 1 ≤ u) (hv : v ≤ W) (hd : d+1 < v-(u-1)) :
    d < v-(u-1) ∧ u ≤ (u-1)+d+1 ∧
      (u-1)+d+1 < v ∧ (u-1)+d+1 < W := by
  omega

private theorem offset_at (u v i : Nat) (hui : u-1 ≤ i) (hiv : i < v) :
    (u-1)+(i-(u-1)) = i ∧ i-(u-1) < v-(u-1) := by
  omega

private theorem closed_cut_indices (W u v i : Nat)
    (hu : 1 ≤ u) (hv : v ≤ W) (hui : u ≤ i) (hiv : i ≤ v) :
    u-1 ≤ i-1 ∧ i-1 < v ∧ i-1+1 = i ∧ W-(i-1) = W-i+1 := by
  omega

/-- Pull the emitted nine strip back through one actual growth step.
The coefficient formula and both carry comparisons use the SAME g.
The final cut v is retained even though its coefficient is outside the strip. -/
theorem physical_seven_eight_growth_nine_strip
    (g : Nat → Nat) (W u v r : Nat) (ha : Admissible W g)
    (hc : carry g W = 1)
    (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ W)
    (hr : r = 2 ∨ r = 3) (hseed : g (u-1) = r+9)
    (hstrip : ∀ i, u ≤ i → i < v → nextColumns g W i = 9) :
    (∀ i, u-1 ≤ i → i < v →
      g i = growthStripResidue r u i+9*carry g (i+1) ∧
      carry g (i+1) = carry g (W-i)) ∧
    (∀ i, u ≤ i → i ≤ v →
      carry g i = carry g (W-i+1)) := by
  have hs := growth_seed g W (u-1) r ha (seed_index W u v hu huv hv) hr hseed
  have hoffset : ∀ d, d < v-(u-1) →
      g ((u-1)+d) = (if d%2 = 0 then r else 9-r)+
        9*carry g ((u-1)+d+1) ∧
      carry g ((u-1)+d+1) = carry g (W-((u-1)+d)) := by
    intro d
    induction d with
    | zero =>
        intro _
        change g (u-1) = r+9*carry g ((u-1)+1) ∧
          carry g ((u-1)+1) = carry g (W-(u-1))
        exact hs
    | succ d ih =>
        intro hd
        obtain ⟨hdprev, hui, hiv, hiW⟩ := offset_step_indices W u v d hu hv hd
        obtain ⟨hprev, hmatch⟩ := ih hdprev
        obtain ⟨ha0, ha8⟩ := alternating_bounds r d hr
        have hflip := alternating_flip r d hr
        have hnext := growth_nine_step g W ((u-1)+d)
          (if d%2 = 0 then r else 9-r) ha hiW hc ha0 ha8 hprev hmatch
          (hstrip ((u-1)+d+1) hui hiv)
        constructor
        · simpa only [hflip, Nat.add_assoc] using hnext.1
        · simpa only [Nat.add_assoc] using hnext.2
  have hsource : ∀ i, u-1 ≤ i → i < v →
      g i = growthStripResidue r u i+9*carry g (i+1) ∧
      carry g (i+1) = carry g (W-i) := by
    intro i hui hiv
    obtain ⟨hpos, hbound⟩ := offset_at u v i hui hiv
    simpa only [growthStripResidue, hpos] using hoffset (i-(u-1)) hbound
  refine ⟨hsource, ?_⟩
  intro i hui hiv
  obtain ⟨hprevLo, hprevHi, hpred, hcut⟩ :=
    closed_cut_indices W u v i hu hv hui hiv
  simpa only [hpred, hcut] using (hsource (i-1) hprevLo hprevHi).2

private theorem even_centre_indices (W u v : Nat)
    (hu : 1 ≤ u) (huv : u < v) (hW : W = 2*v) :
    u-1 ≤ v-1 ∧ v-1 < v ∧ v < W ∧ W-1-v = v-1 ∧
      v-1+1 = v ∧ W-v+1 = v+1 := by
  omega

private theorem centre_output_cancel (o a c : Nat)
    (h : o+10*c = a+9*c+c) : o = a := by
  omega

/-- At an even source width, the closed-cut identity identifies the two
actual central carries. The literal growth output is twice the preceding
alternating residue, with no independently chosen inlet. -/
theorem physical_seven_eight_growth_nine_even_centre
    (g : Nat → Nat) (W u v r : Nat) (ha : Admissible W g)
    (hc : carry g W = 1)
    (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ W)
    (hr : r = 2 ∨ r = 3) (hseed : g (u-1) = r+9)
    (hstrip : ∀ i, u ≤ i → i < v → nextColumns g W i = 9)
    (hW : W = 2*v) :
    nextColumns g W v = 2*growthStripResidue r u (v-1) := by
  have hdata := physical_seven_eight_growth_nine_strip
    g W u v r ha hc hu huv hv hr hseed hstrip
  obtain ⟨hprevLo, hprevHi, hiW, hmirror, hpred, hcut⟩ :=
    even_centre_indices W u v hu huv hW
  have hprev : g (v-1) =
      growthStripResidue r u (v-1)+9*carry g v := by
    simpa only [hpred] using (hdata.1 (v-1) hprevLo hprevHi).1
  have hsym : g v = g (v-1) := by
    simpa only [hmirror] using ha.2.2.2.1 v hiW
  have hrow : g v = growthStripResidue r u (v-1)+9*carry g v :=
    hsym.trans hprev
  have hmatch : carry g v = carry g (v+1) := by
    simpa only [hcut] using hdata.2 v (Nat.le_of_lt huv) (Nat.le_refl v)
  have he := column_equation g v
  rw [hrow, ← hmatch] at he
  have hout : DecimalDigits.output g v = growthStripResidue r u (v-1) :=
    centre_output_cancel (DecimalDigits.output g v)
      (growthStripResidue r u (v-1)) (carry g v) he
  have hcEven : carry g (2*v) = 1 := by simpa only [hW] using hc
  have hcentre : nextColumns g W v = 2*extended g W v := by
    simpa only [hW] using even_center_overflow g v hcEven
  have hext : extended g W v = DecimalDigits.output g v := by
    simp only [extended, hiW, if_pos]
  exact hcentre.trans (congrArg (fun z : Nat => 2*z) (hext.trans hout))

#print axioms physical_seven_eight_growth_nine_strip
#print axioms physical_seven_eight_growth_nine_even_centre

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip
