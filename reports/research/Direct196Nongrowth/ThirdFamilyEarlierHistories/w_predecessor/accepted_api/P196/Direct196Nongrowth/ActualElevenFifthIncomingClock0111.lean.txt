import P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth

/-!
Five supplied canonical rows for the broader Eleven fifth-column family.
The private outer-eighteen scalar proof is copied verbatim from the accepted
FocusedSixIncomingClock0111 source because that module exposes no public generic
endpoint for it. The public adapter below keeps the supplied numeric predecessor.
No early orbit computation or new inverse enumeration is used.
This source remains uncompiled until its original verification gate passes.
-/
namespace P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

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

theorem numeric_outer_eighteen_predecessor
    (n : Nat) (b f : Nat → Nat) (X U : Nat)
    (hb : Canonical n b X) (hf : Canonical (step n) f U)
    (hU : 6 ≤ U) (houter : columnSum f U 0 = 18) :
    6 ≤ X ∧ U = X ∧ columnSum b X 0 = 9 ∧
      carry (columnSum b X) X = 0 ∧
      carry (columnSum b X) (X-1) = 0 := by
  let q : Nat → Nat := columnSum b X
  have hadm : Admissible X q :=
    NormalizationBridge.canonical_admissible n b X hb
  obtain ⟨g,hg,hrep⟩ := representation_next n b q X hb (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) g f (nextWidth q X) U hg hf
  have hout : nextColumns q X 0 = 18 := by
    exact (hrep 0 (by omega)).symm.trans ((hcols 0 (by omega)).trans houter)
  obtain ⟨hgb,hb0,hback⟩ := source_of_outer_eighteen q X hadm hout
  have hUX : U = X := by simpa [nextWidth,hgb] using hw.symm
  have hX : 6 ≤ X := by omega
  exact ⟨hX,hUX,hb0,hgb,hback⟩

theorem actual196_incoming_clock0111
    (t : Nat) (b f a e d : Nat → Nat) (X U V W L r : Nat)
    (hb : Canonical (orbit 196 (t-4)) b X)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
      wordPrefix (columnSum a V) 5 = [9,16,11,9,r+7] ∧
      6 ≤ U ∧ columnSum f U 0 = 18 ∧ carry (columnSum f U) U = 1 ∧
      V = U+1 ∧ L = U+3 ∧
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5) ∈
        ElevenGrandparentGrowth.retainedPairs ∧
      6 ≤ X ∧ U = X ∧ columnSum b X 0 = 9 ∧
      carry (columnSum b X) X = 0 ∧ carry (columnSum b X) (X-1) = 0 ∧
      [carry (columnSum b X) X,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,1,1] := by
  obtain ⟨hhistory,hgrand,hU,houter,hgf,hVU,hLU,hpairs⟩ :=
    ActualElevenFifthThirdGrowth.actual196_three_incoming_growths
      t f a e d U V W L r hf ha he hd hL hr0 hr1 hcurrent
  obtain ⟨g,N,hg,_hlower,hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-3)
  obtain ⟨hwidth,_hcolumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 (t-3)) g f N U hg hf
  have ht4 : 4 ≤ t := by omega
  have hshift : t-4+1 = t-3 := by omega
  have hstep : step (orbit 196 (t-4)) = orbit 196 (t-3) := by
    change orbit 196 (t-4+1) = orbit 196 (t-3)
    rw [hshift]
  have hfStep : Canonical (step (orbit 196 (t-4))) f U := by
    rw [hstep]
    exact hf
  obtain ⟨hX,hUX,hb0,hgb,hback⟩ :=
    numeric_outer_eighteen_predecessor (orbit 196 (t-4)) b f X U
      hb hfStep hU houter
  have hga : carry (columnSum a V) V = 1 :=
    hhistory.2.2.2.2.2.2.1
  have hinc : P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming
      (columnSum e W) W L 11 := hhistory.2.2.2.2.1
  have hge : carry (columnSum e W) W = 1 := hinc.2.2.1
  have hclock :
      [carry (columnSum b X) X,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,1,1] := by
    rw [hgb,hgf,hga,hge]
  exact ⟨hhistory,hgrand,hU,houter,hgf,hVU,hLU,hpairs,
    hX,hUX,hb0,hgb,hback,hclock⟩

#print axioms numeric_outer_eighteen_predecessor
#print axioms actual196_incoming_clock0111
end P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111
