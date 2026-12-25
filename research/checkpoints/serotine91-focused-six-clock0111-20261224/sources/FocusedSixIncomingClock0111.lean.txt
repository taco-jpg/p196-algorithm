import P196.Direct196Nongrowth.FocusedSixGrandparents
import P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts

/-! Four incoming edges on the SAME positive ordinary orbit.
The full intended history is expanded in all imported type audits.
Only accepted prior modules may be copied into a native packet.
No future clock, first-hit, palindrome or P196 conclusion is asserted. -/
namespace P196.Direct196Nongrowth.FocusedSixIncomingClock0111
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def History (b c a e : Nat → Nat) (X Y V W L : Nat)
    (s : Word) (options : List Word) : Prop :=
  6 ≤ X ∧ 6 ≤ Y ∧ 6 ≤ V ∧ 6 ≤ W ∧
  columnSum b X 0 = 9 ∧ columnSum c Y 0 = 18 ∧
  wordPrefix (columnSum e W) 6 = s ∧
  wordPrefix (columnSum a V) 6 ∈ options ∧
  Y = X ∧ V = Y+1 ∧ W = V+1 ∧ L = W+1 ∧
  carry (columnSum b X) X = 0 ∧ carry (columnSum c Y) Y = 1 ∧
  carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 ∧
  carry (columnSum b X) (X-1) = 0

private theorem case_targets (p s q : Word) (options : List Word)
    (hp : (p,s,options) ∈ FocusedSixGrandparents.grandparentCases)
    (hq : q ∈ options) :
    q.take 5 ∈ GrandparentNongrowthFiveCuts.growthTargets := by
  have checked : FocusedSixGrandparents.grandparentCases.all (fun item =>
      item.2.2.all (fun w => decide
        (w.take 5 ∈ GrandparentNongrowthFiveCuts.growthTargets))) = true := by decide
  exact of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked) (p,s,options) hp)) q hq)

private theorem current_head_one (p s : Word) (options : List Word)
    (hp : (p,s,options) ∈ FocusedSixGrandparents.grandparentCases) : p[0]! = 1 := by
  have checked : FocusedSixGrandparents.grandparentCases.all
      (fun item => decide (item.1[0]! = 1)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p,s,options) hp)

private theorem source_of_outer_eighteen
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q)
    (h0 : nextColumns q W 0 = 18) :
    carry q W = 0 ∧ q 0 = 9 ∧ carry q (W-1) = 0 := by
  have hq := ha.2.2.1 0 ha.1
  have hc := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
  have hb := carry_bounded q W ha.2.2.1 (W-1) (Nat.sub_le W 1)
  have hc0 : carry q 0 = 0 := rfl
  have hc1 : carry q 1 = q 0 / 10 := rfl
  have hz : carry q W = 0 := by
    by_cases hz : carry q W = 0
    · exact hz
    · have hg : carry q W = 1 := by omega
      have he := next_column_overflow_outer q W ha.1 hg
      omega
  have hh := (folded_carry_transition q W 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero, hz] at hh
  have he := next_column_no_overflow q W 0 ha.1 ha.2.2.2.1 hz
  simp only [Nat.sub_zero, Nat.zero_add, Nat.add_zero, hc0, hz, h0] at he
  have hsmall : q 0 + carry q (W-1) < 10 := by omega
  have hlow : carry q 1 = 0 := by omega
  refine ⟨hz, ?_, ?_⟩ <;> omega

/-- Four supplied predecessor rows are fixed to this same ordinary orbit. -/
theorem numeric_after_six
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (b c a e d : Nat → Nat) (X Y V W L : Nat)
    (hb : Canonical (orbit n (t-4)) b X)
    (hc : Canonical (orbit n (t-3)) c Y)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (options : List Word)
    (hp : (p,s,options) ∈ FocusedSixGrandparents.grandparentCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    History b c a e X Y V W L s options := by
  obtain ⟨hV6,hW6,hsource,hgrand,hWV,hLW,hga,hge⟩ :=
    FocusedSixGrandparents.numeric_after_six
      n t hn ht a e d V W L ha he hd hL p s options hp hcurrent
  have htarget : wordPrefix (columnSum a V) 5 ∈
      GrandparentNongrowthFiveCuts.growthTargets := by
    exact case_targets p s (wordPrefix (columnSum a V) 6) options hp hgrand
  have hshift3 : t-2-1 = t-3 := by omega
  have hcPrev : Canonical (orbit n (t-2-1)) c Y := by
    rw [hshift3]
    exact hc
  obtain ⟨hY6,hc0,hgc,hVY⟩ :=
    GrandparentNongrowthFiveCuts.numeric_after_four_growth
      n (t-2) hn (by omega) c a Y V hcPrev ha (by omega) htarget
  have hshift4 : t-4+1 = t-3 := by omega
  have hstep : step (orbit n (t-4)) = orbit n (t-3) := by
    change orbit n (t-4+1) = orbit n (t-3)
    rw [hshift4]
  have hcStep : Canonical (step (orbit n (t-4))) c Y := by
    rw [hstep]
    exact hc
  let q : Nat → Nat := columnSum b X
  have hadm : Admissible X q :=
    NormalizationBridge.canonical_admissible (orbit n (t-4)) b X hb
  obtain ⟨f,hf,hrep⟩ := representation_next
    (orbit n (t-4)) b q X hb (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-4))) f c (nextWidth q X) Y hf hcStep
  have hout : nextColumns q X 0 = 18 := by
    exact (hrep 0 (by omega)).symm.trans ((hcols 0 (by omega)).trans hc0)
  obtain ⟨hgb,hb0,hback⟩ := source_of_outer_eighteen q X hadm hout
  have hYX : Y = X := by simpa [nextWidth,hgb] using hw.symm
  have hX6 : 6 ≤ X := by omega
  exact ⟨hX6,hY6,hV6,hW6,hb0,hc0,hsource,hgrand,hYX,hVY,hWV,hLW,
    hgb,hgc,hga,hge,hback⟩

/-- Existential witnesses are exactly the ordinary rows t−4 through t−1. -/
theorem numeric_after_six_exists
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (options : List Word)
    (hp : (p,s,options) ∈ FocusedSixGrandparents.grandparentCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    ∃ (b c a e : Nat → Nat) (X Y V W : Nat),
      Canonical (orbit n (t-4)) b X ∧ Canonical (orbit n (t-3)) c Y ∧
      Canonical (orbit n (t-2)) a V ∧ Canonical (orbit n (t-1)) e W ∧
      History b c a e X Y V W L s options := by
  obtain ⟨b,X,hb⟩ := canonical_exists (orbit n (t-4)) (orbit_positive n hn (t-4))
  obtain ⟨c,Y,hc⟩ := canonical_exists (orbit n (t-3)) (orbit_positive n hn (t-3))
  obtain ⟨a,V,ha⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn (t-2))
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  exact ⟨b,c,a,e,X,Y,V,W,hb,hc,ha,he,
    numeric_after_six n t hn ht b c a e d X Y V W L
      hb hc ha he hd hL p s options hp hcurrent⟩

private def fifthDigits (i : Nat) : Nat := (52514 / 10^i) % 10

private theorem actual196_fifth_width
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 5) d L) : L = 5 := by
  have horbit : orbit 196 5 = 52514 := by decide
  have hcanonical : Canonical 52514 fifthDigits 5 := by
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro i _hi
    have hm := Nat.mod_lt (52514 / 10^i) (by decide : 0 < 10)
    unfold fifthDigits
    omega
  have hd' : Canonical 52514 d L := by simpa only [horbit] using hd
  obtain ⟨hw,_hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    52514 fifthDigits d 5 L hcanonical hd'
  exact hw.symm

/-- The actual196 interface has no age, future-clock or first-hit hypothesis. -/
theorem actual196_history
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s : Word) (options : List Word)
    (hp : (p,s,options) ∈ FocusedSixGrandparents.grandparentCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    ∃ (b c a e : Nat → Nat) (X Y V W : Nat),
      Canonical (orbit 196 (t-4)) b X ∧ Canonical (orbit 196 (t-3)) c Y ∧
      Canonical (orbit 196 (t-2)) a V ∧ Canonical (orbit 196 (t-1)) e W ∧
      History b c a e X Y V W L s options := by
  by_cases ht : 6 ≤ t
  · exact numeric_after_six_exists 196 t (by decide) ht d L hd hL p s options hp hcurrent
  · exfalso
    by_cases hfive : 5 ≤ t
    · have htime : t = 5 := by omega
      subst t
      have hwidth := actual196_fifth_width d L hd
      omega
    · have hc0 := congrArg (fun w : Word => w[0]!) hcurrent
      change columnSum d L 0 = p[0]! at hc0
      have hhead : columnSum d L 0 = 1 := hc0.trans (current_head_one p s options hp)
      exact (Prefix17159AfterFive.actual196_before_five_outer_ne_one
        t (by omega) d L hd) hhead

#print axioms numeric_after_six
#print axioms numeric_after_six_exists
#print axioms actual196_history
end P196.Direct196Nongrowth.FocusedSixIncomingClock0111
