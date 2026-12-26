import P196.Direct196Nongrowth.ElevenFifthSamePredecessors

/-!
The SAME current sixth column is tied to the SAME immediate predecessor.
The exact output identity retains its reflected carry. The actual196 endpoint
constructs canonical predecessors internally and adds no public age or future
hypothesis. This source remains uncompiled until its original native receipt.
-/
namespace P196.Direct196Nongrowth.ElevenIncomingSixthCorridor
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem next_agrees
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) :
    nextWidth (columnSum e W) W = L ∧
      ∀ i, i < L → nextColumns (columnSum e W) W i = columnSum d L i := by
  let q := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf hd
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by omega)).symm.trans (hcols i (by omega))

theorem overflow_sixth_identity
    (q : Nat → Nat) (W r : Nat)
    (ha : Admissible W q) (hW : 6 ≤ W)
    (hg : carry q W = 1) (hq4 : q 4 = r-2)
    (hc5 : carry q 5 = 0) (hb4 : carry q (W-4) = 0) :
    nextColumns q W 5 = output q 5 + (r-2) + carry q (W-5) := by
  have hs := next_column_overflow_interior q W 5
    (by decide) (by omega) ha.2.2.2.1 hg
  have ho := column_equation q 5
  have hidx : W-5+1 = W-4 := by omega
  rw [hidx,hb4,hq4,hc5] at hs
  rw [hc5] at ho
  omega

theorem numeric_sixth_corridor
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
    columnSum d L 5 =
      output (columnSum e W) 5 + (r-2) + carry (columnSum e W) (W-5) ∧
    r ≤ columnSum d L 5 + 2 ∧ columnSum d L 5 ≤ r+8 := by
  have hparent := ElevenFifthSamePredecessors.numeric_after_five
    n t hn ht a e d V W L r ha he hd hL hr0 hr1 hcurrent
  have hcopy := hparent
  obtain ⟨_hV,hW,_hWV,_hLW,hinc,hprefix,_hga,hc5,hb4,_hcases⟩ := hcopy
  have hg : carry (columnSum e W) W = 1 := hinc.2.2.1
  have hq4 : columnSum e W 4 = r-2 := by
    simpa using congrArg (fun xs : List Nat => xs[4]!) hprefix
  have hadm : Admissible W (columnSum e W) :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    have hi : t-1+1 = t := by omega
    rw [hi]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  have hcols := (next_agrees (orbit n (t-1)) e d W L he hdStep).2
  have heq : columnSum d L 5 =
      output (columnSum e W) 5 + (r-2) + carry (columnSum e W) (W-5) :=
    (hcols 5 (by omega)).symm.trans
      (overflow_sixth_identity (columnSum e W) W r hadm hW hg hq4 hc5 hb4)
  have hout := output_bounded (columnSum e W) 5
  have hcarry := carry_bounded (columnSum e W) W hadm.2.2.1
    (W-5) (Nat.sub_le W 5)
  exact ⟨hparent,heq,by omega,by omega⟩

theorem actual196_sixth_corridor
    (t : Nat) (d : Nat → Nat) (L r : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    ∃ (a e : Nat → Nat) (V W : Nat),
      Canonical (orbit 196 (t-2)) a V ∧
      Canonical (orbit 196 (t-1)) e W ∧
      ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
      columnSum d L 5 =
        output (columnSum e W) 5 + (r-2) + carry (columnSum e W) (W-5) ∧
      r ≤ columnSum d L 5 + 2 ∧ columnSum d L 5 ≤ r+8 := by
  have ht : 5 ≤ t := by
    by_cases h : 5 ≤ t
    · exact h
    · have h0 : columnSum d L 0 = 1 := by
        simpa using congrArg (fun xs : List Nat => xs[0]!) hcurrent
      exact False.elim
        ((Prefix17159AfterFive.actual196_before_five_outer_ne_one
          t (by omega) d L hd) h0)
  obtain ⟨a,V,ha⟩ := canonical_exists (orbit 196 (t-2))
    (orbit_positive 196 (by decide) (t-2))
  obtain ⟨e,W,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  exact ⟨a,e,V,W,ha,he,
    numeric_sixth_corridor 196 t (by decide) ht a e d V W L r
      ha he hd hL hr0 hr1 hcurrent⟩

#print axioms overflow_sixth_identity
#print axioms numeric_sixth_corridor
#print axioms actual196_sixth_corridor

end P196.Direct196Nongrowth.ElevenIncomingSixthCorridor
