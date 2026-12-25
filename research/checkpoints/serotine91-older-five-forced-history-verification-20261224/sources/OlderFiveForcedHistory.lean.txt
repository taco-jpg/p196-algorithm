import P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts

/-! Four saved deterministic incoming rows. Four SAME canonical predecessor transports retain exact prefixes, zero terminal carries and unchanged widths. -/
namespace P196.Direct196Nongrowth.OlderFiveForcedHistory
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def forcedRows : List (Word × Word) := [([18,16,13,5,15],[9,8,6,12,17]),([9,8,6,12,17],[4,14,2,16,8]),([4,14,2,16,8],[2,7,1,8,4]),([2,7,1,8,4],[1,3,10,13,11])]

theorem checked_forced_rows :
    forcedRows.all (fun item => decide
      (SevenColumn.prefixPredecessors item.1 = [item.2] ∧
      item.1.length = 5 ∧ item.2.length = 5 ∧
      item.2[0]! ≠ item.2[4]! ∧ (10 < item.1[0]! ∨ item.2[0]! ≤ 8))) = true := by decide

private theorem forced_row_spec (p s : Word)
    (hp : (p,s) ∈ forcedRows) :
    SevenColumn.prefixPredecessors p = [s] ∧
      p.length = 5 ∧ s.length = 5 ∧
      s[0]! ≠ s[4]! ∧ (10 < p[0]! ∨ s[0]! ≤ 8) := by
  exact of_decide_eq_true ((List.all_eq_true.mp checked_forced_rows) (p,s) hp)

private theorem source_outer_test_nongrowth
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q)
    (htest : 10 < nextColumns q W 0 ∨ q 0 ≤ 8) :
    carry q W = 0 := by
  have hq := ha.2.2.1 0 ha.1
  have hc := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
  have hb := carry_bounded q W ha.2.2.1 (W-1) (Nat.sub_le W 1)
  have hone : carry q 1 = q 0 / 10 := rfl
  by_cases hz : carry q W = 0
  · exact hz
  · have hg : carry q W = 1 := by omega
    rcases htest with hlarge | hsmall
    · have houter := next_column_overflow_outer q W ha.1 hg
      omega
    · have hhigh := (folded_carry_transition q W 0 ha.1 ha.2.2.2.1).2
      simp only [Nat.sub_zero] at hhigh
      omega

/-- The supplied predecessor remains the SAME ordinary row at t-1.
Its full five-prefix and actual terminal carry determine the unchanged width. -/
theorem numeric_forced_nongrowth
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (hp : (p,s) ∈ forcedRows)
    (hcurrent : wordPrefix (columnSum d L) 5 = p) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 = s ∧
      carry (columnSum e W) W = 0 ∧ L = W := by
  obtain ⟨hrow,_hp5,_hs5,hne,htest⟩ := forced_row_spec p s hp
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  let q : Nat → Nat := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  obtain ⟨f,hf,hrep⟩ := representation_next
    (orbit n (t-1)) e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) f d (nextWidth q W) L hf hdStep
  have hW5 : 5 ≤ W := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix :
      wordPrefix (nextColumns q W) 5 = wordPrefix (columnSum d L) 5 := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
      nextColumns q W 3,nextColumns q W 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega)]
  have hmem : wordPrefix q 5 ∈ SevenColumn.prefixPredecessors p := by
    rw [← hcurrent,← hprefix]
    exact actual_mem_prefixPredecessors q W 5 ha (by decide) hW5
  have hsource : wordPrefix q 5 = s := by
    simpa only [hrow,List.mem_singleton] using hmem
  have hs0 := congrArg (fun w : Word => w[0]!) hsource
  have hs4 := congrArg (fun w : Word => w[4]!) hsource
  change q 0 = s[0]! at hs0
  change q 4 = s[4]! at hs4
  have hW6 : 6 ≤ W := by
    by_cases hwide : 6 ≤ W
    · exact hwide
    · have hW : W = 5 := by omega
      have hsym := ha.2.2.2.1 0 ha.1
      have h04 : q 0 = q 4 := by simpa only [hW] using hsym
      exact False.elim (hne (hs0.symm.trans (h04.trans hs4)))
  have hc0 := congrArg (fun w : Word => w[0]!) hcurrent
  change columnSum d L 0 = p[0]! at hc0
  have hout : nextColumns q W 0 = p[0]! :=
    (hagree 0 (by omega)).trans hc0
  have htestActual : 10 < nextColumns q W 0 ∨ q 0 ≤ 8 := by
    rcases htest with hlarge | hsmall
    · exact Or.inl (by simpa only [hout] using hlarge)
    · exact Or.inr (by simpa only [hs0] using hsmall)
  have hz := source_outer_test_nongrowth q W ha htestActual
  have hLW : L = W := by simpa [nextWidth,hz] using hw.symm
  exact ⟨hW6,hsource,hz,hLW⟩

def FourHistory (a b c e : Nat → Nat) (A B C W L : Nat) : Prop :=
  6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ W ∧
  wordPrefix (columnSum a A) 5 = [1,3,10,13,11] ∧
  wordPrefix (columnSum b B) 5 = [2,7,1,8,4] ∧
  wordPrefix (columnSum c C) 5 = [4,14,2,16,8] ∧
  wordPrefix (columnSum e W) 5 = [9,8,6,12,17] ∧
  A = L ∧ B = L ∧ C = L ∧ W = L ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e W) W = 0

theorem numeric_four_nongrowth
    (n t : Nat) (ht : 4 ≤ t)
    (a b c e d : Nat → Nat) (A B C W L : Nat)
    (ha : Canonical (orbit n (t-4)) a A)
    (hb : Canonical (orbit n (t-3)) b B)
    (hc : Canonical (orbit n (t-2)) c C)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [18,16,13,5,15]) :
    FourHistory a b c e A B C W L := by
  obtain ⟨hW,hep,hce,hWL⟩ := numeric_forced_nongrowth
    n t (by omega) e d W L he hd hL
    [18,16,13,5,15] [9,8,6,12,17] (by decide) hcurrent
  have hct : Canonical (orbit n ((t-1)-1)) c C := by
    simpa only [show (t-1)-1 = t-2 by omega] using hc
  obtain ⟨hC,hcp,hcc,hCW⟩ := numeric_forced_nongrowth
    n (t-1) (by omega) c e C W hct he hW
    [9,8,6,12,17] [4,14,2,16,8] (by decide) hep
  have hbt : Canonical (orbit n ((t-2)-1)) b B := by
    simpa only [show (t-2)-1 = t-3 by omega] using hb
  obtain ⟨hB,hbp,hcb,hBC⟩ := numeric_forced_nongrowth
    n (t-2) (by omega) b c B C hbt hc hC
    [4,14,2,16,8] [2,7,1,8,4] (by decide) hcp
  have hat : Canonical (orbit n ((t-3)-1)) a A := by
    simpa only [show (t-3)-1 = t-4 by omega] using ha
  obtain ⟨hA,hap,hca,hAB⟩ := numeric_forced_nongrowth
    n (t-3) (by omega) a b A B hat hb hB
    [2,7,1,8,4] [1,3,10,13,11] (by decide) hbp
  exact ⟨hA,hB,hC,hW,hap,hbp,hcp,hep,
    by omega,by omega,by omega,by omega,hca,hcb,hcc,hce⟩

theorem numeric_four_nongrowth_exists
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [18,16,13,5,15]) :
    ∃ (a b c e : Nat → Nat) (A B C W : Nat),
      Canonical (orbit n (t-4)) a A ∧
      Canonical (orbit n (t-3)) b B ∧
      Canonical (orbit n (t-2)) c C ∧
      Canonical (orbit n (t-1)) e W ∧
      FourHistory a b c e A B C W L := by
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit n (t-4)) (orbit_positive n hn (t-4))
  obtain ⟨b,B,hb⟩ := canonical_exists (orbit n (t-3)) (orbit_positive n hn (t-3))
  obtain ⟨c,C,hc⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn (t-2))
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  exact ⟨a,b,c,e,A,B,C,W,ha,hb,hc,he,
    numeric_four_nongrowth n t ht a b c e d A B C W L ha hb hc he hd hL hcurrent⟩

#print axioms checked_forced_rows
#print axioms numeric_forced_nongrowth
#print axioms numeric_four_nongrowth
#print axioms numeric_four_nongrowth_exists
end P196.Direct196Nongrowth.OlderFiveForcedHistory
