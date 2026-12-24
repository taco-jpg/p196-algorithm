import P196.Direct196Nongrowth.NeighborFiveRankCertificate
import P196.Agent104P620Witness.ActualPrefix
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Direct196Nongrowth.Prefix17159AfterFive

/-!
Actual-orbit transport for the eight closed five-column rank roots.
Every backward edge is supplied by the same ordinary canonical predecessor.
The executable inverse and generic certificate soundness are imported unchanged.
Status: complete excluded source; native verification remains pending.
-/
namespace P196.Direct196Nongrowth.NeighborFiveActualAncestry

open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth.NeighborFiveRankCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Every stored row conflicts with genuine widths five and six. -/
private theorem stored_width_seven (q : Nat → Nat) (L r : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (hr : lookup rankTree (wordPrefix q 5) = some r) : 7 ≤ L := by
  have hstored := lookup_all checked_widths hr
  have hconf := hstored.2
  change decide
    ((q 0 ≠ q 4 ∨ q 1 ≠ q 3 ∨ q 2 % 2 ≠ 0) ∧
      (q 1 ≠ q 4 ∨ q 2 ≠ q 3)) = true at hconf
  have hc := of_decide_eq_true hconf
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hcases : L = 5 ∨ L = 6 := by omega
    rcases hcases with hfive | hsix
    · have hs0 := ha.2.2.2.1 0 (by omega)
      have hs1 := ha.2.2.2.1 1 (by omega)
      have he0 : q 0 = q 4 := by simpa only [hfive] using hs0
      have he1 : q 1 = q 3 := by simpa only [hfive] using hs1
      have he2 : q 2 % 2 = 0 :=
        ha.2.2.2.2 2 (by omega) (by omega)
      rcases hc.1 with h | h | h
      · exact False.elim (h he0)
      · exact False.elim (h he1)
      · exact False.elim (h he2)
    · have hs1 := ha.2.2.2.1 1 (by omega)
      have hs2 := ha.2.2.2.1 2 (by omega)
      have he1 : q 1 = q 4 := by simpa only [hsix] using hs1
      have he2 : q 2 = q 3 := by simpa only [hsix] using hs2
      rcases hc.2 with h | h
      · exact False.elim (h he1)
      · exact False.elim (h he2)

/-- Lookup at an actual positive orbit row bounds its time by its stored rank.
The induction retains one actual canonical predecessor at each step. -/
private theorem orbit_time_le_rank (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 5 ≤ L →
      lookup rankTree (wordPrefix (columnSum d L) 5) = some r →
      t ≤ r := by
  induction t with
  | zero =>
      intro _d _L r _hd _hL _hr
      exact Nat.zero_le r
  | succ t ih =>
      intro d L r hd hL hr
      have haTarget : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit n (t+1)) d L hd
      have hL7 := stored_width_seven (columnSum d L) L r haTarget hL hr
      obtain ⟨e,W,he⟩ := canonical_exists (orbit n t) (orbit_positive n hn t)
      let q : Nat → Nat := columnSum e W
      have ha : Admissible W q :=
        NormalizationBridge.canonical_admissible (orbit n t) e W he
      obtain ⟨f,hf,hrep⟩ := representation_next (orbit n t) e q W he
        (fun _ _ => rfl)
      have hdStep : Canonical (step (orbit n t)) d L := hd
      obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
        (step (orbit n t)) f d (nextWidth q W) L hf hdStep
      have hW6 : 6 ≤ W := by
        unfold nextWidth at hw
        split at hw <;> omega
      have hagree (i : Nat) (hi : i < L) :
          nextColumns q W i = columnSum d L i :=
        (hrep i (by omega)).symm.trans (hcols i (by omega))
      have hprefix :
          wordPrefix (nextColumns q W) 5 = wordPrefix (columnSum d L) 5 := by
        change [nextColumns q W 0, nextColumns q W 1, nextColumns q W 2,
            nextColumns q W 3, nextColumns q W 4] =
          [columnSum d L 0, columnSum d L 1, columnSum d L 2,
            columnSum d L 3, columnSum d L 4]
        rw [hagree 0 (by omega), hagree 1 (by omega), hagree 2 (by omega),
          hagree 3 (by omega), hagree 4 (by omega)]
      have hmem : wordPrefix q 5 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 5) := by
        rw [← hprefix]
        exact actual_mem_prefixPredecessors q W 5 ha (by decide) (by omega)
      obtain ⟨s,hs,hsr⟩ := checkedRows_closed checked_rows hr hmem
      have htime : t ≤ s := ih e W s he (by omega) hs
      omega

/-- Select only the eight roots already certified by checked_initials. -/
private theorem closed_case_initial (a b : Nat)
    (h : (a = 10 ∧ 1 ≤ b ∧ b ≤ 5) ∨
      (a = 11 ∧ 9 ≤ b ∧ b ≤ 11)) :
    checkInitial rankTree 5 [1,7,15,a,b] = true := by
  have hm : [1,7,15,a,b] ∈
      [[1,7,15,10,1],[1,7,15,10,2],[1,7,15,10,3],[1,7,15,10,4],
        [1,7,15,10,5],[1,7,15,11,9],[1,7,15,11,10],[1,7,15,11,11]] := by
    rcases h with ⟨ha,hlo,hhi⟩ | ⟨ha,hlo,hhi⟩
    · subst a
      have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
      rcases hb with hb | hb | hb | hb | hb <;> simp [hb]
    · subst a
      have hb : b = 9 ∨ b = 10 ∨ b = 11 := by omega
      rcases hb with hb | hb | hb <;> simp [hb]
  exact (List.all_eq_true.mp checked_initials) [1,7,15,a,b] hm

/-- Positive ordinary orbits cannot reach any of the eight closed roots
after six or more steps. There is no clock, palindrome, or first-hit premise. -/
theorem numeric_after_six_no_closed_five_prefix
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) :
    ¬ ((columnSum d L 3 = 10 ∧
          1 ≤ columnSum d L 4 ∧ columnSum d L 4 ≤ 5) ∨
       (columnSum d L 3 = 11 ∧
          9 ≤ columnSum d L 4 ∧ columnSum d L 4 ≤ 11)) := by
  intro hbad
  have hinit := closed_case_initial (columnSum d L 3) (columnSum d L 4) hbad
  have hprefix :
      wordPrefix (columnSum d L) 5 =
        [1,7,15,columnSum d L 3,columnSum d L 4] := by
    change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4] =
      [1,7,15,columnSum d L 3,columnSum d L 4]
    rw [h0,h1,h2]
  have hcheck : checkInitial rankTree 5 (wordPrefix (columnSum d L) 5) = true := by
    rw [hprefix]
    exact hinit
  obtain ⟨r,hr,hr5⟩ := checkInitial_sound hcheck
  have htime := orbit_time_le_rank n hn t d L r hd hL hr
  omega

/-- Only the newly needed time-five literal is checked here. Times zero
through four are supplied by the accepted AfterFive theorem. -/
private def timeFiveDigits (i : Nat) : Nat := (52514 / 10 ^ i) % 10

private theorem time_five_canonical :
    Canonical (orbit 196 5) timeFiveDigits 5 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i _hi
  change (52514 / 10 ^ i) % 10 ≤ 9
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))

private theorem time_five_outer_ne_one (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 5) d L) : columnSum d L 0 ≠ 1 := by
  obtain ⟨_hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 5) timeFiveDigits d 5 L time_five_canonical hd
  have he := hcols 0 (by decide)
  have houter : columnSum timeFiveDigits 5 0 = 9 := by decide
  omega

/-- Every actual196 row avoids these same eight roots. The nine other
neighboring five-column cases are not excluded by this theorem. -/
theorem actual196_no_closed_five_prefix
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) :
    ¬ ((columnSum d L 3 = 10 ∧
          1 ≤ columnSum d L 4 ∧ columnSum d L 4 ≤ 5) ∨
       (columnSum d L 3 = 11 ∧
          9 ≤ columnSum d L 4 ∧ columnSum d L 4 ≤ 11)) := by
  intro hbad
  by_cases ht : 6 ≤ t
  · exact numeric_after_six_no_closed_five_prefix 196 t (by decide) ht
      d L hd hL h0 h1 h2 hbad
  · by_cases hearly : t < 5
    · exact (P196.Direct196Nongrowth.Prefix17159AfterFive.actual196_before_five_outer_ne_one
        t hearly d L hd) h0
    · have heq : t = 5 := by omega
      subst t
      exact (time_five_outer_ne_one d L hd) h0

#print axioms numeric_after_six_no_closed_five_prefix
#print axioms actual196_no_closed_five_prefix

end P196.Direct196Nongrowth.NeighborFiveActualAncestry
