import P196.UniformSixRelaxationProbe.EvenSmallJumpSeed
import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts

/-! Complementary boundary seeds for one original First228 stream.
Odd clock normalization exchanges the two actual nine/carry seeds. The
complementary seed is propagated through the same original physical
columns, then contradicted at the real outer-band boundary by the accepted
FirstCellTransition. No complemented global Fields stream is constructed.
The original seed exclusion and original small-jump theorem are imported
and reused for even normalization. The target row of the three-row
small-jump collector supplies no inlet bound or inlet value. -/
namespace UniformSixRelaxationProbe.NormalizedBoundarySeeds

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts (normalizeCoefficient normalizeInlet)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The actual seed complementary to NinePairPropagation.Seed. -/
structure ComplementSeed (E : Nat → MWEdge) (t k : Nat) : Prop where
  value_now : Fields.column E t k=9
  value_next : Fields.column E (t+1) k=9
  low_now : Fields.inlet E t k=0
  low_next : Fields.inlet E (t+1) k=0
  high_now : Fields.high E t k=1
  high_next : Fields.high E (t+1) k=0

private theorem successor_residue_nine (v : Nat)
    (hv : v≤18) (hz : (v+1)%10=0) : v=9 := by
  omega

/-- Both source-time origin margins remain explicit. -/
theorem complement_step_left {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t k : Nat)
    (ht : t+2≤T) (hk : k<M) (heven : t%2=0)
    (ho0 : origin t+2≤k) (ho1 : origin (t+1)+1≤k)
    (hs : ComplementSeed E t k) : ComplementSeed E t (k-1) := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have hk1 : k-1+1=k := by omega
  have hk2 : k-1-1+1=k-1 := by omega
  have hg0 : growth t=1 := by unfold growth; omega
  have hb0 := Physical.column_bound E h t (k-1) ht0
  have he0 := Physical.column_step E h t k ht0 hk
    (by omega) (by omega)
  simp only [hg0,hk1,hs.value_now,hs.value_next,hs.low_now,
    hs.high_now,Nat.add_zero,Nat.reduceMod] at he0
  have hm0 : (Fields.column E t (k-1)+1)%10=0 := by omega
  have hz0 : Fields.column E t (k-1)=9 :=
    successor_residue_nine _ hb0 hm0
  have hl0 := Physical.inlet_step E h t (k-1) ht0
    (by omega) (by omega)
  rw [hk1,hs.low_now,hz0] at hl0
  have ha0 : Fields.inlet E t (k-1)=0 := by omega
  have hh0 := Physical.high_step E h t (k-1) ht0
    (by omega) (by omega)
  rw [hk1,hz0,hs.high_now] at hh0
  have hhigh0 : Fields.high E t (k-1)=1 := by omega

  have hp0 := Physical.column_step E h t (k-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hk2,hz0,ha0,hhigh0,Nat.add_zero,Nat.reduceMod] at hp0
  have hz1ge : 9≤Fields.column E (t+1) (k-1) := by omega
  have hl1 := Physical.inlet_step E h (t+1) (k-1) ht1
    (by omega) (by omega)
  rw [hk1,hs.low_next] at hl1
  have hz1 : Fields.column E (t+1) (k-1)=9 := by omega
  have ha1 : Fields.inlet E (t+1) (k-1)=0 := by omega
  have hh1 := Physical.high_step E h (t+1) (k-1) ht1
    (by omega) (by omega)
  rw [hk1,hz1,hs.high_next] at hh1
  have hhigh1 : Fields.high E (t+1) (k-1)=0 := by omega
  exact ⟨hz0,hz1,ha0,ha1,hhigh0,hhigh1⟩

/-- Only finite leftward transport is used; the two origins stay separate. -/
theorem complement_propagate_left {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t k d : Nat)
    (ht : t+2≤T) (hk : k<M) (heven : t%2=0)
    (hs : ComplementSeed E t k)
    (ho0 : origin t+d+1≤k) (ho1 : origin (t+1)+d≤k) :
    ComplementSeed E t (k-d) := by
  revert ho0 ho1
  induction d with
  | zero =>
      intro _ _
      simpa only [Nat.sub_zero] using hs
  | succ d ih =>
      intro ho0 ho1
      have hprev := ih (by omega) (by omega)
      have hstep := complement_step_left E h t (k-d) ht (by omega) heven
        (by omega) (by omega) hprev
      have hi : k-d-1=k-(d+1) := by omega
      simpa only [Nat.succ_eq_add_one,hi] using hstep

private theorem even_outer_residue_table : ∀ p : Fin 8, p.val%2=0 →
    0<((outerBands.getD p.val []).getD 19 0+1)%10 := by
  decide +kernel

private theorem even_outer_last_positive (t : Nat) (ht : t%2=0) :
    0<((pieces t).U.getD ((pieces t).U.length-1) 0+1)%10 := by
  rw [outer_length]
  change 0<((outerBands.getD (t%8) []).getD 19 0+1)%10
  exact even_outer_residue_table ⟨t%8,Nat.mod_lt _ (by decide)⟩
    (by change (t%8)%2=0; omega)

/-- Genuine original boundary acceptance excludes the complementary seed.
The margin is (origin t)+1<=k, not origin(t+1)<=k. -/
theorem first228_no_complement_seed
    (Q : Nat → List Nat) (h : First228 Q) (t k : Nat)
    (heven : t%2=0) (ho : origin t+1≤k) (hk : k<(Q 0).length) :
    ¬ ComplementSeed (edge228 Q) t k := by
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
  have hS : ComplementSeed E t (b+1) := by
    have hP := complement_propagate_left E hL t k d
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
    hS.high_now,Nat.add_zero,Nat.reduceMod] at hs0
  have hm0 : (Fields.column E t b+1)%10=0 := by omega
  have hz0 : Fields.column E t b=9 :=
    successor_residue_nine _ hcb hm0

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

  have hz : coeff (E t) 0=9 := by
    simpa only [Fields.column,b,Nat.sub_self] using hz0
  have ha : lowCarry (E t) 0=0 := by
    simpa only [Fields.inlet,b,Nat.sub_self] using ha0
  have hh : highCarry (E t) 0=1 := by
    simpa only [Fields.high,b,Nat.sub_self] using hhigh0
  have hlast : 0<((E t).U.getD ((E t).U.length-1) 0+1)%10 :=
    even_outer_last_positive t heven

  have hE : mwedgeOK 10 (E t)=true := all_time_original Q h t
  have hgam : mwGam 10 (E t).B (E t).U (E t).J (E t).V (E t).C=1 := by
    have hg' := N76CycleLift.actual_growth t (Q (t%228))
      (mwedgeOK_sound hE).1.boundJ
    exact hg'.trans hg
  have hp : (E t).pJL=1 := by
    have hs' := origin_step t
    rw [NinePairBoundary.origin_even_next t heven] at hs'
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
  simp only [lowDigit,hz,ha,hh,Nat.add_zero,Nat.reduceMod] at hbnd
  have hout : 9<(E t).J2.getD 0 0 := by omega
  have hnext : Fields.column E (t+1) b=(E t).J2.getD 0 0 := by
    change (E t).J2.getD (b-origin (t+1)) 0=(E t).J2.getD 0 0
    rw [hsame,Nat.sub_self]
  rw [hnext] at hz1le
  omega

private theorem complement_jump_head (b v k a : Nat)
    (hb : b≤8) (hv : v≤18) (ha : a≤1)
    (hin : a=(v+k)/10)
    (he : b=(b+10+a)%10+(v+1)%10) : v=9 ∧ k=0 := by
  have hm : (b+10+a)%10=b+a := by omega
  rw [hm] at he
  have ha0 : a=0 := by omega
  have hvmod : (v+1)%10=0 := by omega
  have hv9 : v=9 := successor_residue_nine v hv hvmod
  exact ⟨hv9,by omega⟩

private theorem complement_jump_middle (b a : Nat)
    (hb : b≤8) (ha : a≤1)
    (he : 2*b+1=(b+a)%10+(b+1)%10) : a=0 := by
  have hm0 : (b+a)%10=b+a := Nat.mod_eq_of_lt (by omega)
  have hm1 : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
  rw [hm0,hm1] at he
  omega

/-- The complementary three-row small jump forces the complementary seed
in the SAME preceding actual column. The affine equations avoid truncated
subtraction assumptions; they already imply r<=8. -/
theorem even_complement_small_jump_forces_seed {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c r : Nat)
    (ht : t+2≤T) (hc : c+2<M) (heven : t%2=0)
    (ho0 : origin t+3≤c) (ho1 : origin (t+1)+2≤c)
    (ho2 : origin (t+2)+1≤c)
    (hy0 : Fields.column E t (c-1)+r=18)
    (hy1 : Fields.column E (t+1) (c-1)+r=8)
    (hy2 : Fields.column E (t+2) (c-1)+2*r=17)
    (hx1 : 10≤Fields.column E (t+1) c) :
    ComplementSeed E t (c-2) := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have hb : Fields.column E (t+1) (c-1)≤8 := by omega
  have hx : Fields.column E t (c-1)=Fields.column E (t+1) (c-1)+10 := by omega
  have hi1 : c-1+1=c := by omega
  have hi2 : c-2+1=c-1 := by omega
  have hisub : c-1-1=c-2 := by omega
  have h12 : t+1+1=t+2 := by omega
  have hg0 : growth t=1 := by unfold growth; omega
  have hg1 : growth (t+1)=0 := by unfold growth; omega

  have hb0 := Physical.high_bound E h t c ht0
  have hh0 := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1] at hh0
  have hhighz0 : Fields.high E t (c-1)=1 := by omega
  have hvb0 := Physical.column_bound E h t (c-2) ht0
  have ha0 := Physical.inlet_bound E h t (c-1) ht0
  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2] at hin0
  have he0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hisub,hi2,hhighz0] at he0
  rw [hx] at he0
  have hvk0 := complement_jump_head
    (Fields.column E (t+1) (c-1)) (Fields.column E t (c-2))
    (Fields.inlet E t (c-2)) (Fields.inlet E t (c-1))
    hb hvb0 ha0 hin0 he0
  have hvhigh0 := Physical.high_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2,hvk0.1,hhighz0] at hvhigh0
  have hhighv0 : Fields.high E t (c-2)=1 := by omega
  have hvstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hvk0.1,hvk0.2,Nat.add_zero,Nat.reduceMod] at hvstep0
  have hv1ge : 9≤Fields.column E (t+1) (c-2) := by omega

  have hb1 := Physical.high_bound E h (t+1) (c+1) ht1
  have hxb1 := Physical.column_bound E h (t+1) c ht1
  have hxc1 := Physical.high_step E h (t+1) c ht1
    (by omega) (by omega)
  have hhighc1 : Fields.high E (t+1) c=1 := by omega
  have hh1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hhighc1] at hh1
  have hhighz1 : Fields.high E (t+1) (c-1)=0 := by omega
  have ha1 := Physical.inlet_bound E h (t+1) (c-1) ht1
  have he1 := Physical.column_step E h (t+1) (c-1) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi1,hhighc1] at he1
  have hy2eq : Fields.column E (t+2) (c-1)=
      2*Fields.column E (t+1) (c-1)+1 := by omega
  rw [hy2eq] at he1
  have hlow1 : Fields.inlet E (t+1) (c-1)=0 :=
    complement_jump_middle (Fields.column E (t+1) (c-1))
      (Fields.inlet E (t+1) (c-1)) hb ha1 he1
  have hin1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2,hlow1] at hin1
  have hv1 : Fields.column E (t+1) (c-2)=9 := by omega
  have hk1 : Fields.inlet E (t+1) (c-2)=0 := by omega
  have hvhigh1 := Physical.high_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2,hv1,hhighz1] at hvhigh1
  have hhighv1 : Fields.high E (t+1) (c-2)=0 := by omega
  exact ⟨hvk0.1,hv1,hvk0.2,hk1,hhighv0,hhighv1⟩

/-- The exact normalized NoNineSeed exclusion for either fixed rotation.
First228 supplies the original boundary in both parity branches. -/
theorem first228_no_normalized_nine_seed
    (Q : Nat → List Nat) (h : First228 Q) (rotation t k : Nat)
    (heven : t%2=0) (ho : origin t+1≤k) (hk : k<(Q 0).length) :
    ¬ (normalizeCoefficient rotation (Fields.column (edge228 Q) t k)=9 ∧
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+1) k)=9 ∧
      normalizeInlet rotation (Fields.inlet (edge228 Q) t k)=1 ∧
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+1) k)=1 ∧
      normalizeInlet rotation (Fields.high (edge228 Q) t k)=0 ∧
      normalizeInlet rotation (Fields.high (edge228 Q) (t+1) k)=1) := by
  rintro ⟨v0,v1,l0,l1,h0,h1⟩
  by_cases hr : rotation%2=0
  · apply NinePairBoundary.first228_no_seed Q h t k heven ho hk
    exact ⟨(by simpa only [normalizeCoefficient,if_pos hr] using v0),
      (by simpa only [normalizeCoefficient,if_pos hr] using v1),
      (by simpa only [normalizeInlet,if_pos hr] using l0),
      (by simpa only [normalizeInlet,if_pos hr] using l1),
      (by simpa only [normalizeInlet,if_pos hr] using h0),
      (by simpa only [normalizeInlet,if_pos hr] using h1)⟩
  · have hL := First228Fields.first228_column_laws Q h (t+2)
    have hhb := Physical.high_bound (edge228 Q) hL t k (by omega)
    simp only [normalizeCoefficient,normalizeInlet,if_neg hr] at v0 v1 l0 l1 h0 h1
    apply first228_no_complement_seed Q h t k heven ho hk
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩


/-- The normalized small-jump triple is excluded for either fixed rotation.
The original First228 hypotheses and three asymmetric origin margins are
retained; no complemented global field or target-row carry is assumed. -/
theorem first228_no_normalized_small_jump
    (Q : Nat → List Nat) (h : First228 Q) (rotation t c r : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho0 : origin t+3≤c) (ho1 : origin (t+1)+2≤c)
    (ho2 : origin (t+2)+1≤c)
    (hy0 : normalizeCoefficient rotation
      (Fields.column (edge228 Q) t (c-1))=r)
    (hy1 : normalizeCoefficient rotation
      (Fields.column (edge228 Q) (t+1) (c-1))=r+10)
    (hy2 : normalizeCoefficient rotation
      (Fields.column (edge228 Q) (t+2) (c-1))=2*r+1)
    (hx1 : normalizeCoefficient rotation
      (Fields.column (edge228 Q) (t+1) c)≤8) : False := by
  by_cases hr : rotation%2=0
  · exact EvenSmallJumpSeed.first228_no_even_small_jump Q h t c r
      hc heven ho0 ho1 ho2
      (by simpa only [normalizeCoefficient,if_pos hr] using hy0)
      (by simpa only [normalizeCoefficient,if_pos hr] using hy1)
      (by simpa only [normalizeCoefficient,if_pos hr] using hy2)
      (by simpa only [normalizeCoefficient,if_pos hr] using hx1)
  · have hL := First228Fields.first228_column_laws Q h (t+2)
    have hbound := Physical.column_bound (edge228 Q) hL t (c-1) (by omega)
    simp only [normalizeCoefficient,if_neg hr] at hy0 hy1 hy2 hx1
    have hsum0 : Fields.column (edge228 Q) t (c-1)+r=18 := by omega
    have hsum1 : Fields.column (edge228 Q) (t+1) (c-1)+r=8 := by omega
    have hsum2 : Fields.column (edge228 Q) (t+2) (c-1)+2*r=17 := by omega
    have hright : 10≤Fields.column (edge228 Q) (t+1) c := by omega
    have hs := even_complement_small_jump_forces_seed (edge228 Q) hL
      t c r (Nat.le_refl _) hc heven ho0 ho1 ho2 hsum0 hsum1 hsum2 hright
    exact first228_no_complement_seed Q h t (c-2) heven
      (by omega) (by omega) hs

#print axioms complement_step_left
#print axioms complement_propagate_left
#print axioms first228_no_complement_seed
#print axioms even_complement_small_jump_forces_seed
#print axioms first228_no_normalized_nine_seed
#print axioms first228_no_normalized_small_jump
end UniformSixRelaxationProbe.NormalizedBoundarySeeds
