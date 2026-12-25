import P196.Direct196Nongrowth.ElevenIncomingSixthCorridor
import P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth

/-! A second incoming growth strengthens the SAME-current sixth lower bound.
The actual wrappers derive all age and predecessor facts internally.
Source-only until original strict compilation, replay and full-type audit. -/
namespace P196.Direct196Nongrowth.ElevenStrictSixthCorridor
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

theorem physical_two_growth_strict_sixth_lower
    (q p : Nat → Nat) (V W r s : Nat)
    (hq : Admissible V q) (hp : Admissible W p)
    (hV : 6 ≤ V) (hW : 6 ≤ W) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hq4 : q 4 = r+7) (hg : carry q V = 1)
    (hp5 : p 5 = nextColumns q V 5)
    (hlow : carry p 5 = 0)
    (hs : s = output p 5 + (r-2) + carry p (W-5)) :
    r ≤ s+1 ∧ (s+1 = r → p 5 = 10) := by
  have hqInner := carry_bounded q V hq.2.2.1 (V-5) (Nat.sub_le V 5)
  have hqBack := (folded_carry_transition q V 4 (by omega) hq.2.2.2.1).2
  have hqIdx : V-1-4 = V-5 := by omega
  rw [hqIdx,hq4] at hqBack
  have hqBack4 : carry q (V-4) = 1 := by omega
  have hgrowth := next_column_overflow_interior q V 5
    (by decide) (by omega) hq.2.2.2.1 hg
  have hqCol := column_equation q 5
  have hqIdx2 : V-5+1 = V-4 := by omega
  rw [hqIdx2,hqBack4,hq4] at hgrowth
  have hpredLower : r ≤ p 5 + 3 := by omega
  have hpUpper := hp.2.2.1 5 (by omega)
  have hpBackBound := carry_bounded p W hp.2.2.1 (W-5) (Nat.sub_le W 5)
  have hpInnerBound := carry_bounded p W hp.2.2.1 (W-6) (Nat.sub_le W 6)
  have hpBack := (folded_carry_transition p W 5 (by omega) hp.2.2.2.1).2
  have hpIdx : W-1-5 = W-6 := by omega
  rw [hpIdx] at hpBack
  have hpCol := column_equation p 5
  rw [hlow] at hpCol
  by_cases hz : carry p (W-5) = 0
  · have hp9 : p 5 ≤ 9 := by omega
    have hout : output p 5 = p 5 := by omega
    constructor
    · omega
    · intro heq
      omega
  · have hone : carry p (W-5) = 1 := by omega
    constructor
    · omega
    · intro heq
      have hout : output p 5 = 0 := by omega
      omega

theorem actual196_same_predecessors_strict_corridor
    (t : Nat) (f a e d : Nat → Nat) (U V W L r : Nat)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    r ≤ columnSum d L 5 + 1 ∧ columnSum d L 5 ≤ r+8 ∧
      (columnSum d L 5 + 1 = r → columnSum e W 5 = 10) := by
  have ht : 5 ≤ t := by
    by_cases h : 5 ≤ t
    · exact h
    · have h0 : columnSum d L 0 = 1 := by
        simpa using congrArg (fun xs : List Nat => xs[0]!) hcurrent
      exact False.elim
        ((Prefix17159AfterFive.actual196_before_five_outer_ne_one
          t (by omega) d L hd) h0)
  have hthree := ActualElevenFifthThirdGrowth.actual196_three_incoming_growths
    t f a e d U V W L r hf ha he hd hL hr0 hr1 hcurrent
  obtain ⟨hbase,hap,hU,_hf0,_hfg,hVU,_hLU,_hpairs⟩ := hthree
  obtain ⟨_hV,hW,_hWV,_hLW,_hinc,_hep,hag,hElow,_hEback,_hcases⟩ := hbase
  have hV6 : 6 ≤ V := by omega
  have hqa4 : columnSum a V 4 = r+7 := by
    have hx := congrArg (fun xs : List Nat => xs.getD 4 0) hap
    change columnSum a V 4 = r+7 at hx
    exact hx
  have hstep : step (orbit 196 (t-2)) = orbit 196 (t-1) := by
    change orbit 196 (t-2+1) = orbit 196 (t-1)
    have hi : t-2+1 = t-1 := by omega
    rw [hi]
  have heStep : Canonical (step (orbit 196 (t-2))) e W := by
    rw [hstep]
    exact he
  have hae := (next_agrees (orbit 196 (t-2)) a e V W ha heStep).2
  obtain ⟨_hkeep,heq,_hold,hupper⟩ :=
    ElevenIncomingSixthCorridor.numeric_sixth_corridor
      196 t (by decide) ht a e d V W L r ha he hd hL hr0 hr1 hcurrent
  have hadma : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a V ha
  have hadme : Admissible W (columnSum e W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e W he
  have hresult := physical_two_growth_strict_sixth_lower
    (columnSum a V) (columnSum e W) V W r (columnSum d L 5)
    hadma hadme hV6 hW hr0 hr1 hqa4 hag
    (hae 5 (by omega)).symm hElow heq
  exact ⟨hresult.1,hupper,hresult.2⟩

theorem actual196_strict_sixth_corridor
    (t : Nat) (d : Nat → Nat) (L r : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    r ≤ columnSum d L 5 + 1 ∧ columnSum d L 5 ≤ r+8 := by
  obtain ⟨f,U,hf⟩ := canonical_exists (orbit 196 (t-3))
    (orbit_positive 196 (by decide) (t-3))
  obtain ⟨a,V,ha⟩ := canonical_exists (orbit 196 (t-2))
    (orbit_positive 196 (by decide) (t-2))
  obtain ⟨e,W,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  obtain ⟨hlower,hupper,_hendpoint⟩ :=
    actual196_same_predecessors_strict_corridor
      t f a e d U V W L r hf ha he hd hL hr0 hr1 hcurrent
  exact ⟨hlower,hupper⟩

#print axioms physical_two_growth_strict_sixth_lower
#print axioms actual196_same_predecessors_strict_corridor
#print axioms actual196_strict_sixth_corridor

end P196.Direct196Nongrowth.ElevenStrictSixthCorridor
