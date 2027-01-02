import P196.OriginalMotifCertificate

/-!
The motif/high-column and original outer-potential predicates are distinct.
A nonempty original motif loop forces a nonempty retained left cap. The
actual outer column is therefore a cap column, independent of copy count.

The complete nonconstant edge below extends the exact [6,12] -> [14,4]
loop from admitted OriginalMotifPortBalance.nonconstant_pair_loop by an
original prefix, empty suffix, and the original terminal/true-center rule.
Its all-exponent correctness is supplied by motif_edge_sound, not a new
carry-path induction. The folded_head adapter is literal from admitted
OriginalMotifPositiveReturn. No outer-potential step or telescope is
reproved. This is a complete single edge, not a returned cycle or an
actual196-entry counterexample. The residual single-lap gain question
remains open.
-/
namespace P196.OriginalMotifCapLossSeparation

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open DecimalWidthGrowth
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem path_preserves_started {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) : s.started = true → t.started = true := by
  induction hp with
  | nil s => exact fun h => h
  | cons he ht ih =>
      intro _
      apply ih
      have h := congrArg State.started he.2.2.2.2
      simpa only [nextState] using h

private theorem nonempty_loop_started {s : State} {xs ys : List Nat}
    (hp : PairPath s xs ys s) (hne : xs ≠ []) : s.started = true := by
  cases hp with
  | nil => exact False.elim (hne rfl)
  | cons he ht =>
      apply path_preserves_started ht
      have h := congrArg State.started he.2.2.2.2
      simpa only [nextState] using h

private theorem empty_path_end {s t : State} {ys : List Nat}
    (hp : PairPath s [] ys t) : t = s := by
  cases hp
  rfl

/-- A positive-length loop cannot begin at the original unstarted port. -/
theorem motif_edge_left_nonempty {a b : Frame} (e : MotifEdge a b)
    (hm : a.motif ≠ []) : a.left ≠ [] := by
  intro hleft
  have hp := e.prefixPath
  rw [hleft] at hp
  have hend := empty_path_end hp
  have hstarted := nonempty_loop_started e.loop hm
  rw [hend] at hstarted
  change false = true at hstarted
  cases hstarted

/-- The original outer coefficient belongs to the retained left cap,
not to a copy-count-dependent position inside the motif. -/
theorem motif_edge_head_from_left {a b : Frame} (e : MotifEdge a b)
    (hm : a.motif ≠ []) (k : Nat) :
    columns (a.word k) 0 = a.left.getD 0 0 := by
  cases hleft : a.left with
  | nil => exact False.elim (motif_edge_left_nonempty e hm hleft)
  | cons x xs =>
      simp [columns, fullCoefficients, Frame.word, hleft]

private theorem folded_head (q : Nat → Nat) (L : Nat) (hL : 0 < L) :
    columns (foldPrefix L q) 0 = q 0 := by
  by_cases hsingle : L = 1
  · subst L
    rfl
  · have hhalf : 0 < L / 2 := by omega
    have hpairs :
        0 < (List.ofFn (fun i : Fin (L / 2) => q i.val)).length := by
      simpa only [List.length_ofFn] using hhalf
    simp only [columns, fullCoefficients, foldPrefix, List.append_assoc,
      List.getD_eq_getElem?_getD, List.getElem?_append_left hpairs,
      List.getElem?_ofFn, dif_pos hhalf, Option.getD_some]

private def tightInput : Frame := ⟨[2,10], [6,12], [], some 0⟩

private def tightOutput : Frame := ⟨[5,0], [14,4], [], some 2⟩

private def tightPort : State := ⟨0, 1, 0, -1, true⟩

private def tightMiddle : State := ⟨0, 0, 1, -1, true⟩

private def tightEdge : MotifEdge tightInput tightOutput := by
  have h2 : Transition (initial 0) 2 tightMiddle := by decide
  have h10 : Transition tightMiddle 10 tightPort := by decide
  have h6 : Transition tightPort 6 tightMiddle := by decide
  have h12 : Transition tightMiddle 12 tightPort := by decide
  have he2 : emit (initial 0) 2 tightMiddle.high = 5 := by decide
  have he10 : emit tightMiddle 10 tightPort.high = 0 := by decide
  have he6 : emit tightPort 6 tightMiddle.high = 14 := by decide
  have he12 : emit tightMiddle 12 tightPort.high = 4 := by decide
  have hpRaw := PairPath.cons h2 (PairPath.cons h10 (PairPath.nil tightPort))
  have hlRaw := PairPath.cons h6 (PairPath.cons h12 (PairPath.nil tightPort))
  have hp : PairPath (initial 0) [2,10] [5,0] tightPort := by
    simpa only [he2, he10] using hpRaw
  have hl : PairPath tightPort [6,12] [14,4] tightPort := by
    simpa only [he6, he12] using hlRaw
  exact {
    overflow := 0
    port := tightPort
    finish := tightPort
    outLeft := [5,0]
    outMotif := [14,4]
    outRight := []
    bridge := []
    added := 0
    leftAdded := 0
    rightAdded := 0
    added_split := rfl
    start_valid := by decide
    prefixPath := hp
    loop := hl
    suffix := PairPath.nil tightPort
    terminal := by decide
    left_layout := rfl
    bridge_layout := rfl
    right_layout := rfl
    center_layout := rfl
  }

/-- Exact full caps, terminal state, true centers, and the original update
for every exponent. A motif column of twelve coexists with zero loss in
the original lower-potential inequality. No phase return or actual196
entry is asserted. -/
theorem high_motif_tight_original_edge :
    ∃ (a b : Frame) (e : MotifEdge a b),
      a = (⟨[2,10], [6,12], [], some 0⟩ : Frame) ∧
      b = (⟨[5,0], [14,4], [], some 2⟩ : Frame) ∧
      e.overflow = 0 ∧ e.added = 0 ∧
      ∀ k : Nat,
        let q := columns (a.word k)
        let L := width (a.word k)
        Admissible L q ∧
        stepWord (a.word k) = b.word k ∧
        carry q L = 0 ∧ q 0 = 2 ∧ nextColumns q L 0 = 5 ∧
        nextWidth q L = L ∧ 12 ∈ a.motif ∧
        lowerPotential (nextColumns q L 0) + 1 + 4*L =
          lowerPotential (q 0) + 4*nextWidth q L := by
  refine ⟨tightInput, tightOutput, tightEdge, rfl, rfl, rfl, rfl, ?_⟩
  intro k
  let q := columns (tightInput.word k)
  let L := width (tightInput.word k)
  change Admissible L q ∧
    stepWord (tightInput.word k) = tightOutput.word k ∧
    carry q L = 0 ∧ q 0 = 2 ∧ nextColumns q L 0 = 5 ∧
    nextWidth q L = L ∧ 12 ∈ tightInput.motif ∧
    lowerPotential (nextColumns q L 0) + 1 + 4*L =
      lowerPotential (q 0) + 4*nextWidth q L
  have hs := motif_edge_sound tightEdge k
  have ha : Admissible L q := ready_admissible hs.1
  have hstep := hs.2
  change stepWord (tightInput.word k) = tightOutput.word (k + 0) at hstep
  rw [Nat.add_zero] at hstep
  have hhead : q 0 = 2 := rfl
  have hb := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hlast := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hlast
  have hc : carry q L = 0 := by
    rw [hhead] at hlast
    omega
  have hw : nextWidth q L = L := by simp [nextWidth, hc]
  have hnpos : 0 < nextWidth q L :=
    (NormalizationBridge.admissible_next q L ha).1
  have hnext := congrArg (fun w : Word => columns w 0) hstep
  change columns (foldPrefix (nextWidth q L) (nextColumns q L)) 0 = 5 at hnext
  rw [folded_head _ _ hnpos] at hnext
  refine ⟨ha, hstep, hc, hhead, hnext, hw, by decide, ?_⟩
  rw [hnext, hhead, hw]
  rfl

#print axioms P196.OriginalMotifCapLossSeparation.motif_edge_left_nonempty
#print axioms P196.OriginalMotifCapLossSeparation.motif_edge_head_from_left
#print axioms P196.OriginalMotifCapLossSeparation.high_motif_tight_original_edge

end P196.OriginalMotifCapLossSeparation
