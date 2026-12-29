import P196.UniformSixRelaxationProbe.NinePairBoundary
import P196.UniformSixRelaxationProbe.NinePairDualPropagation

/-! The complementary actual nine-pair seed is excluded by the genuine
First228 outer boundary. This does not complement the physical laws or
their fixed outer data. The accepted first-cell transition is reused with
the actual zero inlet and high carry one at the moving origin. -/
namespace UniformSixRelaxationProbe.NinePairDualBoundary
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem even_outer_residue_table : ∀ p : Fin 8, p.val%2=0 →
    ((outerBands.getD p.val []).getD 19 0+1)%10=2 ∨
    ((outerBands.getD p.val []).getD 19 0+1)%10=4 ∨
    ((outerBands.getD p.val []).getD 19 0+1)%10=5 := by
  decide +kernel

/-- These are the actual even-phase outer-band residues, not complements
of an outer band or independently supplied boundary carries. -/
theorem even_outer_residue (t : Nat) (ht : t%2=0) :
    ((pieces t).U.getD ((pieces t).U.length-1) 0+1)%10=2 ∨
    ((pieces t).U.getD ((pieces t).U.length-1) 0+1)%10=4 ∨
    ((pieces t).U.getD ((pieces t).U.length-1) 0+1)%10=5 := by
  rw [outer_length]
  change ((outerBands.getD (t%8) []).getD 19 0+1)%10=2 ∨
    ((outerBands.getD (t%8) []).getD 19 0+1)%10=4 ∨
    ((outerBands.getD (t%8) []).getD 19 0+1)%10=5
  exact even_outer_residue_table ⟨t%8,Nat.mod_lt _ (by decide)⟩
    (by change (t%8)%2=0; omega)

/-- At the actual moving origin, a nine coefficient with low zero and
high one emits 11, 13 or 14. Full First228 supplies the checked transition;
no origin-zero, zero outer-band inlet, or extra accepted edge is assumed. -/
theorem first228_boundary_output (Q : Nat → List Nat) (h : First228 Q)
    (t : Nat) (heven : t%2=0) (hb : origin t<(Q 0).length)
    (hz : Fields.column (edge228 Q) t (origin t)=9)
    (hl : Fields.inlet (edge228 Q) t (origin t)=0)
    (hh : Fields.high (edge228 Q) t (origin t)=1) :
    Fields.column (edge228 Q) (t+1) (origin t)=11 ∨
    Fields.column (edge228 Q) (t+1) (origin t)=13 ∨
    Fields.column (edge228 Q) (t+1) (origin t)=14 := by
  let E := edge228 Q
  let M := (Q 0).length
  have hL : Fields.Laws E M (t+2) :=
    First228Fields.first228_column_laws Q h (t+2)
  have ht0 : t<t+2 := by omega
  have ht1 : t+1<t+2 := by omega
  have hg : growth t=1 := by unfold growth; omega
  have hsame : origin (t+1)=origin t :=
    NinePairBoundary.origin_even_next t heven
  have hz0 : coeff (E t) 0=9 := by
    simpa only [Fields.column,Nat.sub_self] using hz
  have hl0 : lowCarry (E t) 0=0 := by
    simpa only [Fields.inlet,Nat.sub_self] using hl
  have hh0 : highCarry (E t) 0=1 := by
    simpa only [Fields.high,Nat.sub_self] using hh
  have hE : mwedgeOK 10 (E t)=true := all_time_original Q h t
  have hgam : mwGam 10 (E t).B (E t).U (E t).J (E t).V (E t).C=1 := by
    have hg' := N76CycleLift.actual_growth t (Q (t%228))
      (mwedgeOK_sound hE).1.boundJ
    exact hg'.trans hg
  have hp : (E t).pJL=1 := by
    have hs := origin_step t
    rw [hsame] at hs
    change origin t+20*(E t).pJL=20+origin t at hs
    omega
  have hU : (E t).U2.length=(E t).U.length := by
    change (pieces (t+1)).U.length=(pieces t).U.length
    rw [outer_length,outer_length]
  have hJ : 0<(E t).J.length := by
    have hw := hL.width t ht0
    dsimp [M] at hw
    omega
  have hJ2 : 0<(E t).J2.length := by
    change 0<(E (t+1)).J.length
    have hw := hL.width (t+1) ht1
    dsimp [M] at hw
    omega
  have hstep := FirstCellTransition.checked_first_cell hE hgam hp hU hJ hJ2
  simp only [lowDigit,hz0,hl0,hh0,Nat.add_zero] at hstep
  have hnext : Fields.column E (t+1) (origin t)=(E t).J2.getD 0 0 := by
    change (E t).J2.getD (origin t-origin (t+1)) 0=(E t).J2.getD 0 0
    rw [hsame,Nat.sub_self]
  have hr : ((E t).U.getD ((E t).U.length-1) 0+1)%10=2 ∨
      ((E t).U.getD ((E t).U.length-1) 0+1)%10=4 ∨
      ((E t).U.getD ((E t).U.length-1) 0+1)%10=5 :=
    even_outer_residue t heven
  change Fields.column E (t+1) (origin t)=11 ∨
    Fields.column E (t+1) (origin t)=13 ∨
    Fields.column E (t+1) (origin t)=14
  rcases hr with hr | hr | hr
  · left
    omega
  · right
    left
    omega
  · right
    right
    omega

/-- The complementary seed is impossible in the original First228 stream.
The transport uses only the two source-time origin margins, obtained from
even-time origin equality. There is no additional t+2 origin hypothesis. -/
theorem first228_no_seed (Q : Nat → List Nat) (h : First228 Q)
    (t k : Nat) (heven : t%2=0)
    (ho : origin t+1≤k) (hk : k<(Q 0).length) :
    ¬ NinePairDualPropagation.Seed (edge228 Q) t k := by
  intro hs
  let E := edge228 Q
  let M := (Q 0).length
  let b := origin t
  let d := k-(b+1)
  have hL : Fields.Laws E M (t+2) :=
    First228Fields.first228_column_laws Q h (t+2)
  have ht0 : t<t+2 := by omega
  have ht1 : t+1<t+2 := by omega
  have hsame : origin (t+1)=b := NinePairBoundary.origin_even_next t heven
  have hb1 : b+1<M := by dsimp [b,M]; omega
  have hb0 : b<M := by omega
  have hd : k-d=b+1 := by dsimp [d,b]; omega
  have hS : NinePairDualPropagation.Seed E t (b+1) := by
    have hP := NinePairDualPropagation.propagate_left E hL t k d
      (by omega) hk heven hs
      (by dsimp [d,b]; omega)
      (by rw [hsame]; dsimp [d,b]; omega)
    simpa only [hd] using hP

  have hg : growth t=1 := by unfold growth; omega
  have hbm : b+1-1=b := by omega
  have hcb := Physical.column_bound E hL t b ht0
  have hs0 := Physical.column_step E hL t (b+1) ht0 hb1
    (by dsimp [b]; omega) (by rw [hsame]; omega)
  simp only [hg,hbm,hS.value_now,hS.value_next,hS.low_now,
    hS.high_now,Nat.add_zero] at hs0
  have hz0 : Fields.column E t b=9 := by omega

  have ha0b := Physical.inlet_bound E hL t b ht0
  have ha0s := Physical.inlet_step E hL t b ht0 hb0 (by dsimp [b]; omega)
  rw [hS.low_now,hz0] at ha0s
  have ha0 : Fields.inlet E t b=0 := by omega
  have hb0s := Physical.high_step E hL t b ht0 hb0 (by dsimp [b]; omega)
  rw [hz0,hS.high_now] at hb0s
  have hhigh0 : Fields.high E t b=1 := by omega

  have ha1s := Physical.inlet_step E hL (t+1) b ht1 hb0
    (by rw [hsame]; exact Nat.le_refl _)
  rw [hS.low_next] at ha1s
  have hz1le : Fields.column E (t+1) b≤9 := by omega
  have hout : Fields.column E (t+1) b=11 ∨
      Fields.column E (t+1) b=13 ∨ Fields.column E (t+1) b=14 :=
    first228_boundary_output Q h t heven hb0 hz0 ha0 hhigh0
  rcases hout with hout | hout | hout <;> omega

#print axioms even_outer_residue
#print axioms first228_boundary_output
#print axioms first228_no_seed
end UniformSixRelaxationProbe.NinePairDualBoundary
