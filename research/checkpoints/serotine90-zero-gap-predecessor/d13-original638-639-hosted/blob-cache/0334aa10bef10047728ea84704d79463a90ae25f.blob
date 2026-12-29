import P196.UniformSixRelaxationProbe.First228Fields
import P196.UniformSixRelaxationProbe.NinePairPropagation
import P196.UniformSixRelaxationProbe.FirstCellTransition

/-! The explicit two-row nine/carry seed is impossible in the original
First228 stream. The finite-distance transport stops one cell above the
actual source origin. The remaining boundary is evaluated using its real
outer-band normalization, not a zero-inlet or fixed-origin assumption.
NinePairPropagation and FirstCellTransition verification is tracked separately. -/
namespace UniformSixRelaxationProbe.NinePairBoundary
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem origin_closed_form (t : Nat) : origin t=20*(t/152) := by
  have hd : t*10/76/20=t/152 := by omega
  simp only [origin,displacement,hd]

theorem origin_even_next (t : Nat) (ht : t%2=0) :
    origin (t+1)=origin t := by
  have hd : (t+1)/152=t/152 := by omega
  simp only [origin_closed_form,hd]

private theorem even_boundary_table : ∀ p : Fin 8, p.val%2=0 →
    mwcU 10 (rootHeads.getD p.val []) (outerBands.getD p.val [])=1 →
    (outerBands.getD p.val []).getD 19 0=13 := by
  decide +kernel

private theorem even_boundary_last (t : Nat) (ht : t%2=0)
    (hc : mwcU 10 (pieces t).B (pieces t).U=1) :
    (pieces t).U.getD ((pieces t).U.length-1) 0=13 := by
  rw [outer_length]
  change (outerBands.getD (t%8) []).getD 19 0=13
  exact even_boundary_table ⟨t%8,Nat.mod_lt _ (by decide)⟩
    (by change (t%8)%2=0; omega) hc

/-- Full original acceptance excludes this explicit actual carry seed.
Only the two source-time origin margins are used; there is no t+2 origin
hypothesis and no restriction to a selected bulk or seam width. -/
theorem first228_no_seed (Q : Nat → List Nat) (h : First228 Q)
    (t k : Nat) (heven : t%2=0)
    (ho : origin t+1≤k) (hk : k<(Q 0).length) :
    ¬ NinePairPropagation.Seed (edge228 Q) t k := by
  intro hs
  let E := edge228 Q
  let M := (Q 0).length
  let b := origin t
  let d := k-(b+1)
  have hL : Fields.Laws E M (t+2) :=
    First228Fields.first228_column_laws Q h (t+2)
  have ht0 : t<t+2 := by omega
  have ht1 : t+1<t+2 := by omega
  have hsame : origin (t+1)=b := origin_even_next t heven
  have hb1 : b+1<M := by dsimp [b,M]; omega
  have hb0 : b<M := by omega
  have hd : k-d=b+1 := by dsimp [d,b]; omega
  have hS : NinePairPropagation.Seed E t (b+1) := by
    have hP := NinePairPropagation.propagate_left E hL t k d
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
  have ha0 : Fields.inlet E t b=1 := by omega
  have hb0s := Physical.high_step E hL t b ht0 hb0 (by dsimp [b]; omega)
  rw [hz0,hS.high_now] at hb0s
  have hhigh0 : Fields.high E t b=0 := by omega

  have ha1b := Physical.inlet_bound E hL (t+1) b ht1
  have ha1s := Physical.inlet_step E hL (t+1) b ht1 hb0
    (by rw [hsame]; exact Nat.le_refl _)
  rw [hS.low_next] at ha1s
  have hz1ge : 9≤Fields.column E (t+1) b := by omega

  have hz : coeff (E t) 0=9 := by
    simpa only [Fields.column,b,Nat.sub_self] using hz0
  have ha : lowCarry (E t) 0=1 := by
    simpa only [Fields.inlet,b,Nat.sub_self] using ha0
  have hh : highCarry (E t) 0=0 := by
    simpa only [Fields.high,b,Nat.sub_self] using hhigh0
  have hcU : mwcU 10 (pieces t).B (pieces t).U=1 := by
    simpa only [lowCarry,List.take_zero,norm_nil] using ha
  have hlast : (E t).U.getD ((E t).U.length-1) 0=13 :=
    even_boundary_last t heven hcU

  have hE : mwedgeOK 10 (E t)=true := all_time_original Q h t
  have hgam : mwGam 10 (E t).B (E t).U (E t).J (E t).V (E t).C=1 := by
    have hg' := N76CycleLift.actual_growth t (Q (t%228))
      (mwedgeOK_sound hE).1.boundJ
    exact hg'.trans hg
  have hp : (E t).pJL=1 := by
    have hs' := origin_step t
    rw [origin_even_next t heven] at hs'
    change origin t+20*(E t).pJL=20+origin t at hs'
    omega
  have hU : (E t).U2.length=(E t).U.length := by
    change (pieces (t+1)).U.length=(pieces t).U.length
    rw [outer_length,outer_length]
  have hJ : 0<(E t).J.length := by
    have hw := hL.width t ht0
    omega
  have hJ2 : 0<(E t).J2.length := by
    change 0<(E (t+1)).J.length
    have hw := hL.width (t+1) ht1
    omega
  have hbnd := FirstCellTransition.checked_first_cell hE hgam hp hU hJ hJ2
  simp only [lowDigit,hz,ha,hlast,hh] at hbnd
  have hout : (E t).J2.getD 0 0=3 := by omega
  have hnext : Fields.column E (t+1) b=(E t).J2.getD 0 0 := by
    change (E t).J2.getD (b-origin (t+1)) 0=(E t).J2.getD 0 0
    rw [hsame,Nat.sub_self]
  rw [hnext,hout] at hz1ge
  omega

#print axioms origin_even_next
#print axioms first228_no_seed
end UniformSixRelaxationProbe.NinePairBoundary
