import P196.Direct196Nongrowth.Prefix1715SamePredecessor
import P196.Direct196Nongrowth.NeighborSixElevenCuts

/-! Incoming-only six-prefix composition. The SAME-predecessor import is accepted at def6acb4.
NeighborSixElevenCuts remains pending its original strict native gate.
The five current words retain one possible predecessor prefix each at time>=6.
This neither supplies an ordinary cycle nor excludes a complete focused root. -/
namespace P196.Direct196Nongrowth.FocusedSixIncomingPrefixes
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def focusedPairs : List (Word × Word) := [([1,7,15,10,9,8],[10,6,9,1,17,9]),([1,7,15,10,9,9],[10,6,9,1,17,10]),([1,7,15,11,4,5],[10,6,9,2,2,3]),([1,7,15,11,4,6],[10,6,9,2,2,4]),([1,7,15,11,4,7],[10,6,9,2,2,5])]

abbrev OldCut (q : Word) : Prop :=
  q = [10,6,9,1,17,0] ∨ q = [10,6,9,2,2,13] ∨ q = [10,6,9,2,2,14]

abbrev Allowed (q wanted : Word) : Prop :=
  q.take 3 ≠ [10,6,9] ∨ q ∈ NeighborSixElevenCuts.cutRoots ∨
    OldCut q ∨ q = wanted

theorem checked_focus_rows :
    focusedPairs.all (fun pair => (SevenColumn.prefixPredecessors pair.1).all
      (fun q => decide (Allowed q pair.2))) = true := by
  decide

private theorem row_sound (p wanted q : Word)
    (hp : (p,wanted) ∈ focusedPairs)
    (hq : q ∈ SevenColumn.prefixPredecessors p) : Allowed q wanted := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked_focus_rows) (p,wanted) hp)) q hq)

private theorem focus_shape (p wanted : Word) (hp : (p,wanted) ∈ focusedPairs) :
    p[0]! = 1 ∧ p[1]! = 7 ∧ p[2]! = 15 ∧ p[3]! ≤ 17 ∧ p[0]! ≠ p[5]! := by
  have checked : focusedPairs.all (fun pair => decide
      (pair.1[0]! = 1 ∧ pair.1[1]! = 7 ∧ pair.1[2]! = 15 ∧
        pair.1[3]! ≤ 17 ∧ pair.1[0]! ≠ pair.1[5]!)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p,wanted) hp)

/-- The supplied actual predecessor retains exactly the indicated six-column prefix. -/
theorem numeric_after_six
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (hs : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p wanted : Word) (hp : (p,wanted) ∈ focusedPairs)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 6 = wanted := by
  obtain ⟨hp0,hp1,hp2,hp3,hpne⟩ := focus_shape p wanted hp
  have hc0 := congrArg (fun w : Word => w[0]!) hcurrent
  have hc1 := congrArg (fun w : Word => w[1]!) hcurrent
  have hc2 := congrArg (fun w : Word => w[2]!) hcurrent
  have hc3 := congrArg (fun w : Word => w[3]!) hcurrent
  have hc5 := congrArg (fun w : Word => w[5]!) hcurrent
  change columnSum d L 0 = p[0]! at hc0
  change columnSum d L 1 = p[1]! at hc1
  change columnSum d L 2 = p[2]! at hc2
  change columnSum d L 3 = p[3]! at hc3
  change columnSum d L 5 = p[5]! at hc5
  have h0 : columnSum d L 0 = 1 := hc0.trans hp0
  have h1 : columnSum d L 1 = 7 := hc1.trans hp1
  have h2 : columnSum d L 2 = 15 := hc2.trans hp2
  have h3 : columnSum d L 3 ≤ 17 := by omega
  have incoming := Prefix1715SamePredecessor.numeric_after_five
    n t hn (by omega) e d W L hs hd (by omega) h0 h1 h2 h3
  rcases incoming with ⟨_hW4,hLW,_hg,hq0,hq1,hq2,_hrest⟩
  have haTarget : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit n t) d L hd
  have hL7 : 7 ≤ L := by
    by_cases hwide : 7 ≤ L
    · exact hwide
    · have hsix : L = 6 := by omega
      have hsym := haTarget.2.2.2.1 0 (by omega)
      have he : columnSum d L 0 = columnSum d L 5 := by
        simpa only [hsix] using hsym
      exact False.elim (hpne (hc0.symm.trans (he.trans hc5)))
  have hW6 : 6 ≤ W := by omega
  let q : Nat → Nat := columnSum e W
  have hhead : (wordPrefix q 6).take 3 = [10,6,9] := by
    change [columnSum e W 0,columnSum e W 1,columnSum e W 2] = [10,6,9]
    rw [hq0,hq1,hq2]
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W hs
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n (t-1)) e q W hs
    (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) f d (nextWidth q W) L hf hdStep
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix : wordPrefix (nextColumns q W) 6 = wordPrefix (columnSum d L) 6 := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
        nextColumns q W 3,nextColumns q W 4,nextColumns q W 5] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4,columnSum d L 5]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega),hagree 5 (by omega)]
  have hmem : wordPrefix q 6 ∈ SevenColumn.prefixPredecessors p := by
    have h := actual_mem_prefixPredecessors q W 6 ha (by decide) hW6
    simpa only [hprefix,hcurrent] using h
  have hnew : ¬ (wordPrefix q 6 ∈ NeighborSixElevenCuts.cutRoots) :=
    NeighborSixElevenCuts.numeric_after_five_no_cut_prefix
      n (t-1) hn (by omega) e W hs hW6
  have hold : ¬ OldCut (wordPrefix q 6) :=
    NeighborSixImmediateCuts.numeric_after_two_no_cut_prefix
      n (t-1) hn (by omega) e W hs hW6
  have hallowed := row_sound p wanted (wordPrefix q 6) hp hmem
  refine ⟨hW6, ?_⟩
  rcases hallowed with hbad | hbad | hbad | hgood
  · exact False.elim (hbad hhead)
  · exact False.elim (hnew hbad)
  · exact False.elim (hold hbad)
  · exact hgood

/-- The witness is the actual prior orbit row, with the forced prefix. -/
theorem numeric_after_six_exists
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p wanted : Word) (hp : (p,wanted) ∈ focusedPairs)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    ∃ (e : Nat → Nat) (W : Nat), Canonical (orbit n (t-1)) e W ∧
      6 ≤ W ∧ wordPrefix (columnSum e W) 6 = wanted := by
  obtain ⟨e,W,hs⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  obtain ⟨hW,he⟩ := numeric_after_six n t hn ht e d W L hs hd hL p wanted hp hcurrent
  exact ⟨e,W,hs,hW,he⟩

#print axioms checked_focus_rows
#print axioms numeric_after_six
#print axioms numeric_after_six_exists
end P196.Direct196Nongrowth.FocusedSixIncomingPrefixes
