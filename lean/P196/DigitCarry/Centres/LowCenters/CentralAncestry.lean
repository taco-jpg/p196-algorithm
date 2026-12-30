import P196.DigitCarry.Centres.LowCenters.Step

/-! A maximal central 18-run remains the same tracked ancestry as long as
the actual center is 18. This is the bridge needed before using the existing
ancestry extinction theorem for REPORT_206. -/

namespace PaperLowCenters

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory RunAncestry

private def CentralBlock (q : Nat → Nat) (L a : Nat) : Prop :=
  2*a < L ∧ ∀ i, a ≤ i → i < L-a → q i = 18

private theorem least_nat (P : Nat → Prop) (hex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  have h : ∀ n, P n → ∃ a, P a ∧ ∀ m, P m → a ≤ m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro hn
        by_cases hs : ∃ m, m < n ∧ P m
        · obtain ⟨m, hm, hp⟩ := hs
          exact ih m hm hp
        · refine ⟨n, hn, ?_⟩
          intro m hp
          by_cases he : n ≤ m
          · exact he
          · exact False.elim (hs ⟨m, by omega, hp⟩)
  obtain ⟨n, hn⟩ := hex
  exact h n hn

theorem maximal_central_eighteen (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hx : center q L = 18) :
    ∃ a, MaximalRun q L 18 a (L-a) := by
  classical
  let m := (L-1)/2
  have hL := ha.1
  have hm : 2*m < L := by dsimp [m]; omega
  have hx' : q m = 18 := hx
  have hex : ∃ a, CentralBlock q L a := by
    refine ⟨m, hm, ?_⟩
    intro i hi hi'
    by_cases he : i = m
    · simpa only [he] using hx'
    · have hm' : L-1-i = m := by dsimp [m] at *; omega
      rw [ha.2.2.2.1 i (by omega), hm']
      exact hx'
  obtain ⟨a, hs, hleast⟩ := least_nat (CentralBlock q L) hex
  have hleft : a = 0 ∨ q (a-1) ≠ 18 := by
    by_cases haz : a = 0
    · exact Or.inl haz
    · right
      intro hprev
      have ha0 : 0 < a := by omega
      have nextBlock : CentralBlock q L (a-1) := by
        refine ⟨by have := hs.1; omega, ?_⟩
        intro i hi hi'
        by_cases hlo : i < a
        · have he : i = a-1 := by omega
          simpa only [he] using hprev
        · by_cases hhi : i < L-a
          · exact hs.2 i (by omega) hhi
          · have he : i = L-a := by have := hs.1; omega
            have him : L-1-i = a-1 := by have := hs.1; omega
            rw [ha.2.2.2.1 i (by have := hs.1; omega), him]
            exact hprev
      have hmin : a ≤ a-1 := hleast (a-1) nextBlock
      omega
  refine ⟨a, ?_, ?_, hs.2, hleft, ?_⟩
  · have := hs.1; omega
  · omega
  · rcases hleft with hz | hn
    · left; omega
    · by_cases haz : a = 0
      · left; omega
      · right
        intro hc
        have him : L-1-(L-a) = a-1 := by have := hs.1; omega
        have hs' := ha.2.2.2.1 (L-a) (by have := hs.1; omega)
        rw [him] at hs'
        exact hn (hs'.symm.trans hc)

/-- Descendants of central runs remain centered, also in the degenerate
empty-interval cases. -/
theorem descendant_centered (q : Nat → Nat) (L a b : Nat)
    (ha : a < b) (hb : b ≤ L) (hs : a+b = L) :
    (descendant q L 18 a b).1 + (descendant q L 18 a b).2 = nextWidth q L := by
  have he : L-b = a := by omega
  simp only [descendant, he, nextWidth]
  split
  · dsimp only
    split <;> omega
  · dsimp only
    omega

/-- If the next actual center is still 18 it lies inside the descendant,
so this cannot be a newly born central 18-run replacing an extinct one. -/
theorem central_descendant_survives (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hr : MaximalRun q L 18 a b) (hs : a+b = L)
    (hx : center (nextColumns q L) (nextWidth q L) = 18) :
    (descendant q L 18 a b).1 < (descendant q L 18 a b).2 ∧
    MaximalRun (nextColumns q L) (nextWidth q L) 18
      (descendant q L 18 a b).1 (descendant q L 18 a b).2 := by
  let j := (nextWidth q L - 1)/2
  have hj : a ≤ j ∧ j < b := by
    have hab := hr.1
    dsimp [j, nextWidth]
    split <;> omega
  have hstep := descendant_step q L 18 a b ha (Or.inr rfl) hr
  have hmem := (hstep.1 j hj.1 hj.2).mp hx
  have hne : (descendant q L 18 a b).1 < (descendant q L 18 a b).2 := by omega
  exact ⟨hne, hstep.2.1 hne⟩

/-- Track the actual center without allowing ancestry replacement. -/
theorem central_track_survives (q : Nat → Nat) (L a b T : Nat)
    (ha : Admissible L q) (hr : MaximalRun q L 18 a b) (hs : a+b = L)
    (hx : ∀ t, t ≤ T → center (iterPairs q L t).2 (iterPairs q L t).1 = 18) :
    ∀ t, t ≤ T →
      MaximalRun (iterPairs q L t).2 (iterPairs q L t).1 18
        (track q L 18 a b t).1 (track q L 18 a b t).2 ∧
      (track q L 18 a b t).1 + (track q L 18 a b t).2 = (iterPairs q L t).1 := by
  intro t
  induction t with
  | zero => intro _; exact ⟨hr,hs⟩
  | succ t ih =>
      intro ht
      obtain ⟨hmax,hcent⟩ := ih (by omega)
      have hadm := iterPairs_admissible q L t ha
      have hnext := hx (t+1) ht
      have hsurv := central_descendant_survives (iterPairs q L t).2
        (iterPairs q L t).1 (track q L 18 a b t).1 (track q L 18 a b t).2
        hadm hmax hcent hnext
      have hs' := descendant_centered (iterPairs q L t).2
        (iterPairs q L t).1 (track q L 18 a b t).1 (track q L 18 a b t).2
        hmax.1 hmax.2.1 hcent
      exact ⟨hsurv.2,hs'⟩

/-- The actual saturated center exits by the existing uniform ancestry bound.
The endpoint convention is the half-open interval [a,b), so its length is b-a. -/
theorem center_eighteen_exit_bound (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hr : MaximalRun q L 18 a b) (hs : a+b = L) :
    ∃ t, 0 < t ∧ t ≤ 4*(b-a)+1 ∧
      center (iterPairs q L t).2 (iterPairs q L t).1 < 18 := by
  classical
  let T := 4*(b-a)+1
  have hx : center q L = 18 := hr.2.2.1 _ (by have := hr.1; omega)
    (by have := hr.1; omega)
  apply Classical.byContradiction
  intro hn
  have hall : ∀ t, t ≤ T → center (iterPairs q L t).2 (iterPairs q L t).1 = 18 := by
    intro t ht
    by_cases hz : t = 0
    · simpa only [hz, iterPairs] using hx
    have hb := center_bound _ _ (iterPairs_admissible q L t ha)
    have hne : ¬ center (iterPairs q L t).2 (iterPairs q L t).1 < 18 := by
      intro h; exact hn ⟨t, by omega, ht, h⟩
    omega
  have hsurv := (central_track_survives q L a b T ha hr hs hall T (Nat.le_refl T)).1.1
  have hext := extinct_uniform q L 18 a b T ha (Or.inr rfl) hr (Nat.le_refl T)
  omega

theorem center_eighteen_five_run_bound (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hr : MaximalRun q L 18 a b) (hs : a+b = L) :
    ∃ t, 0 < t ∧ t ≤ 5*(b-a) ∧
      center (iterPairs q L t).2 (iterPairs q L t).1 < 18 := by
  obtain ⟨t,ht,hb,hx⟩ := center_eighteen_exit_bound q L a b ha hr hs
  exact ⟨t,ht,by have := hr.1; omega,hx⟩

theorem center_eighteen_exits (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hx : center q L = 18) :
    ∃ t, center (iterPairs q L t).2 (iterPairs q L t).1 < 18 := by
  obtain ⟨a,hr⟩ := maximal_central_eighteen q L ha hx
  obtain ⟨t,_,_,ht⟩ := center_eighteen_exit_bound q L a (L-a) ha hr
    (by have := hr.1; omega)
  exact ⟨t,ht⟩

end PaperLowCenters
