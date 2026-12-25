import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation

/-!
Lift the SAME first state-21 exit through the two actual growth predecessors.
The source-nine exit retains its actual distinct carry choices.
This draft adds scalar algebra, not a finite-state or predecessor census.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceExitLift

open DecimalDigits FoldedDecimal
open ZeroGapMarkerState21NineStrip (State21Ports)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Necessary source fibres. r is the previous source residue, G the
current first-growth coefficient, B the current source coefficient, and
a,b,d are the actual incoming-low, outgoing-high, and outgoing-low carries. -/
def SourceExitSupport (r G B a b d : Nat) : Prop :=
  (r = 4 ∧ G = 4 ∧
    ((B = 0 ∧ b = 0 ∧ d = 0) ∨
      (B = 9 ∧ a = 1 ∧ b = 1 ∧ d = 1))) ∨
  (r = 4 ∧ G = 7 ∧
    ((B = 3 ∧ b = 0 ∧ d = 0) ∨
      (B = 12 ∧ b = 1 ∧ d = 1))) ∨
  (r = 4 ∧ G = 8 ∧
    ((B = 4 ∧ b = 0 ∧ d = 0) ∨
      (B = 13 ∧ b = 1 ∧ d = 1))) ∨
  (r = 5 ∧ G = 4 ∧ B = 9 ∧ a = 1 ∧ b = 0 ∧ d = 1) ∨
  (r = 5 ∧ G = 7 ∧
    ((B = 2 ∧ b = 0 ∧ d = 0) ∨
      (B = 11 ∧ b = 1 ∧ d = 1))) ∨
  (r = 5 ∧ G = 8 ∧
    ((B = 3 ∧ b = 0 ∧ d = 0) ∨
      (B = 12 ∧ b = 1 ∧ d = 1)))

/-- Necessary fibres of the reduced actual growth equation.
The accepted non-nine reset identifies d=b only after excluding B=9. -/
theorem source_exit_lift
    (r G B a b d s : Nat)
    (hr : r = 4 ∨ r = 5) (hG : G = 4 ∨ G = 7 ∨ G = 8)
    (hB : B ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (hd : d ≤ 1) (hs : s ≤ 1)
    (hlo : d = (B+a)/10) (hhi : b = (B+s)/10)
    (he : G+10*d = B+r+b) :
    SourceExitSupport r G B a b d := by
  have hreset : B = 9 ∨ d = b := by
    by_cases h9 : B = 9
    · exact Or.inl h9
    · right
      have hquot : (B+a)/10 = (B+s)/10 := by
        by_cases hsame : (B+a)/10 = (B+s)/10
        · exact hsame
        · exact False.elim (h9
            ((IncomingCarry.column_transfer_ne_iff B a s hB ha hs).mp hsame).2)
      exact hlo.trans (hquot.trans hhi.symm)
  rcases hr with hr4 | hr5
  · subst r
    rcases hG with hG4 | hG7 | hG8
    · subst G
      exact Or.inl ⟨rfl, rfl, by omega⟩
    · subst G
      exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
    · subst G
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
  · subst r
    rcases hG with hG4 | hG7 | hG8
    · subst G
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))
    · subst G
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))))
    · subst G
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))))

private theorem growth_exit_indices (W v : Nat) (hv0 : 0 < v) (hv : v < W) :
    v-1 < W ∧ W-(v-1) = W-v+1 ∧ W-1-(v-1) = W-v := by
  omega

private theorem zero_quotient_small (a b : Nat) (h : (a+b)/10 = 0) :
    a ≤ 9 := by
  omega

private theorem growth_exit_arithmetic (E G d : Nat)
    (hG : G ≤ 9) (hE : E = 14 ∨ E = 17 ∨ E = 18)
    (he : E+10*d = G+10) :
    d = 0 ∧ E = G+10 ∧ (G = 4 ∨ G = 7 ∨ G = 8) := by
  omega

/-- The actual high-zero g boundary bounds g_v by nine. Hence every
non-nine exit14/17/18 has outgoing g carry zero and g_v=4/7/8. -/
private theorem actual_growth_exit
    (g : Nat → Nat) (W v : Nat) (ha : Admissible W g)
    (hv0 : 0 < v) (hv : v < W) (hc : carry g W = 1)
    (hprev : g (v-1) = 9) (hlo : carry g v = 1)
    (hhi : carry g (W-v) = 0)
    (hlabels : nextColumns g W v = 14 ∨
      nextColumns g W v = 17 ∨ nextColumns g W v = 18) :
    carry g (v+1) = 0 ∧ nextColumns g W v = g v+10 ∧
      (g v = 4 ∨ g v = 7 ∨ g v = 8) := by
  obtain ⟨hprevIn, houterIndex, hinIndex⟩ := growth_exit_indices W v hv0 hv
  have hbackPrev :=
    (folded_carry_transition g W (v-1) hprevIn ha.2.2.2.1).2
  have houter : carry g (W-v+1) = 0 := by
    simpa only [houterIndex, hinIndex, hprev, hhi] using hbackPrev
  have hback := (folded_carry_transition g W v hv ha.2.2.2.1).2
  rw [hhi] at hback
  have hGsmall : g v ≤ 9 :=
    zero_quotient_small (g v) (carry g (W-1-v)) hback.symm
  have he := next_column_overflow_interior g W v hv0 hv ha.2.2.2.1 hc
  have hlinear : nextColumns g W v+10*carry g (v+1) = g v+10 := by
    simpa only [houter, hprev, hlo, hhi, Nat.add_zero, Nat.add_assoc] using he
  exact growth_exit_arithmetic (nextColumns g W v) (g v)
    (carry g (v+1)) hGsmall hlabels hlinear

private theorem source_emission_reduce (G B r a b d : Nat)
    (h : G+10*(d+a) = B+(r+9*a)+a+b) :
    G+10*d = B+r+b := by
  omega

private theorem actual_source_exit
    (q : Nat → Nat) (L v r : Nat) (ha : Admissible L q)
    (hv0 : 0 < v) (hv : v < L) (hc : carry q L = 1)
    (hr : r = 4 ∨ r = 5)
    (hprev : q (v-1) = r+9*carry q v)
    (hmatch : carry q v = carry q (L-v+1))
    (hG : nextColumns q L v = 4 ∨
      nextColumns q L v = 7 ∨ nextColumns q L v = 8) :
    nextColumns q L v+10*carry q (v+1) =
      q v+r+carry q (L-v) ∧
    SourceExitSupport r (nextColumns q L v) (q v)
      (carry q v) (carry q (L-v)) (carry q (v+1)) := by
  have he := next_column_overflow_interior q L v hv0 hv ha.2.2.2.1 hc
  rw [← hmatch, hprev] at he
  have hlinear := source_emission_reduce (nextColumns q L v) (q v) r
    (carry q v) (carry q (L-v)) (carry q (v+1)) he
  have htrans := folded_carry_transition q L v hv ha.2.2.2.1
  have hsupport := source_exit_lift r (nextColumns q L v) (q v)
    (carry q v) (carry q (L-v)) (carry q (v+1)) (carry q (L-1-v))
    hr hG (ha.2.2.1 v hv)
    (carry_bounded q L ha.2.2.1 v (Nat.le_of_lt hv))
    (carry_bounded q L ha.2.2.1 (L-v) (Nat.sub_le _ _))
    (carry_bounded q L ha.2.2.1 (v+1) hv)
    (carry_bounded q L ha.2.2.1 (L-1-v)
      (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)))
    htrans.1 htrans.2 hlinear
  exact ⟨hlinear, hsupport⟩

private theorem exit_indices (L W j v : Nat)
    (hW : W = L+1) (huv : j+2 ≤ v) (hbound : 2*v ≤ L) :
    0 < v ∧ v < L ∧ v < W ∧ j ≤ v-1 ∧ j+1 ≤ v-1 ∧ v-1 < v ∧
      v-1+1 = v ∧ L-(v-1) = L-v+1 := by
  omega

private theorem phase_cases (d : Nat) :
    (if d%2 = 0 then 4 else 5) = 4 ∨
      (if d%2 = 0 then 4 else 5) = 5 := by
  by_cases h : d%2 = 0
  · simpa only [if_pos h] using (Or.inl rfl : (4 : Nat) = 4 ∨ 4 = 5)
  · simpa only [if_neg h] using (Or.inr rfl : (5 : Nat) = 4 ∨ 5 = 5)

private theorem six_implies_five (j : Nat) (h : 6 ≤ j) : 5 ≤ j := by
  omega

/-- Extend the SAME accepted first-exit witness with its actual first-growth
coefficient, outgoing carry, and source coefficient/carry fibres.
Every previous strip and centre conclusion is retained. -/
theorem physical_four_marker_source_exit_lift
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    e (j+1) = 4 →
    ∃ v, j+2 ≤ v ∧ 2*v ≤ L ∧ e v ≠ 9 ∧
      (∀ i, j+2 ≤ i → i < v → e i = 9) ∧
      (∀ i, j+2 ≤ i → i ≤ v → State21Ports e N i) ∧
      (∀ i, j+2 ≤ i → i < v →
        nextColumns e N i = 9 ∧
        nextColumns (nextColumns e N) N i = 9 ∧
        nextColumns (nextColumns (nextColumns e N) N) N i = 9) ∧
      (e v = 14 ∨ e v = 17 ∨ e v = 18) ∧
      (∀ i, j+1 ≤ i → i < v → g i = 9) ∧
      (∀ i, j+2 ≤ i → i ≤ v → carry g i = 1 ∧ carry g (W-i) = 0) ∧
      (∀ i, j ≤ i → i < v →
        q i = (if (i-j)%2 = 0 then 4 else 5)+9*carry q (i+1) ∧
        carry q (i+1) = carry q (L-i)) ∧
      (carry g (v+1) = 0 ∧ e v = g v+10 ∧
        (g v = 4 ∨ g v = 7 ∨ g v = 8)) ∧
      carry q v = carry q (L-v+1) ∧
      g v+10*carry q (v+1) =
        q v+(if (v-1-j)%2 = 0 then 4 else 5)+carry q (L-v) ∧
      SourceExitSupport (if (v-1-j)%2 = 0 then 4 else 5)
        (g v) (q v) (carry q v) (carry q (L-v)) (carry q (v+1)) := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → e (j+1) = 4 → _
  intro hc0 hc1 hc2 hsmall hEfour
  obtain ⟨v, huv, hbound, hnine, hstrip, hports, houtputs, hlabels,
      hgstrip, hgports, hqstrip⟩ :=
    ZeroGapMarkerState21SourceAlternation.physical_four_marker_source_centre_exit
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
  change (∀ i, j+1 ≤ i → i < v → g i = 9) at hgstrip
  change (∀ i, j+2 ≤ i → i ≤ v → carry g i = 1 ∧ carry g (W-i) = 0) at hgports
  obtain ⟨hcq, hW, _, hcg, _, _, _, _, _, _, _, _, _⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L j ha h0 h1 h2 h3 (six_implies_five j hj0) hj hx hpre
  change W = L+1 at hW
  change carry g W = 1 at hcg
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  obtain ⟨hv0, hvL, hvW, hqPrev, hgPrev, hPrevLt, hPrevSucc, hPrevMirror⟩ :=
    exit_indices L W j v hW huv hbound
  have hgnine : g (v-1) = 9 := hgstrip (v-1) hgPrev hPrevLt
  have hgp := hgports v huv (Nat.le_refl v)
  have hgdata : carry g (v+1) = 0 ∧ e v = g v+10 ∧
      (g v = 4 ∨ g v = 7 ∨ g v = 8) :=
    actual_growth_exit g W v ga hv0 hvW hcg hgnine hgp.1 hgp.2 hlabels
  let r := if (v-1-j)%2 = 0 then 4 else 5
  have hr : r = 4 ∨ r = 5 := phase_cases (v-1-j)
  have hqPrevious := hqstrip (v-1) hqPrev hPrevLt
  have hqvalue : q (v-1) = r+9*carry q v := by
    simpa only [hPrevSucc] using hqPrevious.1
  have hqmatch : carry q v = carry q (L-v+1) := by
    simpa only [hPrevSucc, hPrevMirror] using hqPrevious.2
  have hsource :
      g v+10*carry q (v+1) = q v+r+carry q (L-v) ∧
      SourceExitSupport r (g v) (q v)
        (carry q v) (carry q (L-v)) (carry q (v+1)) :=
    actual_source_exit q L v r ha hv0 hvL hcq hr hqvalue hqmatch hgdata.2.2
  exact ⟨v, huv, hbound, hnine, hstrip, hports, houtputs, hlabels,
    hgstrip, hgports, hqstrip, hgdata, hqmatch, hsource.1, hsource.2⟩

#print axioms source_exit_lift
#print axioms physical_four_marker_source_exit_lift

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceExitLift
