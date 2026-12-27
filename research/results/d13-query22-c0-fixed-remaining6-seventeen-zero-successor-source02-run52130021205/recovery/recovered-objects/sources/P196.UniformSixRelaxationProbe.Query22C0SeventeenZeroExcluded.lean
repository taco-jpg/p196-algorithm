import P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroNineRefinement
import P196.UniformSixRelaxationProbe.Query22ThirdLapPartialProfile

/-! The surviving M17/f0 nine arm conflicts with the SAME third observed
lap. Both choices of H(19,7) are retained until they force incompatible
values at A(27,5). No extra temporal period, new observation, or deeper
origin margin is introduced. -/
namespace UniformSixRelaxationProbe.Query22C0SeventeenZeroExcluded
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0LowModeSeventeenZeroSuccessor
open Query22C0SeventeenZeroNineRefinement
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- The finite late window is already inconsistent. The third-lap
profile is the existing consequence of the same36 observations. -/
theorem nine_arm_contradiction {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (anchors : SeventeenZeroAnchors A L H)
    (ports : NineDepthTwelvePorts A L H) : False := by
  have b197 := (r.bounds 19 (by decide) 7).2.2
  have b216 := (r.bounds 21 (by decide) 6).2.2
  have b226 := (r.bounds 22 (by decide) 6).2.2
  have b228 := (r.bounds 22 (by decide) 8).2.1
  have b235 := (r.bounds 23 (by decide) 5).2.2
  have b237 := (r.bounds 23 (by decide) 7).2.1
  have b245 := (r.bounds 24 (by decide) 5).2.2
  have b246 := (r.bounds 24 (by decide) 6).2.1
  have b247 := (r.bounds 24 (by decide) 7).2.1
  have b254 := (r.bounds 25 (by decide) 4).2.2
  have b256 := (r.bounds 25 (by decide) 6).2.1
  have b264 := (r.bounds 26 (by decide) 4).2.2
  have b266 := (r.bounds 26 (by decide) 6).2.1
  have leftbit := third.left_bit_bounds.1
  have rightbit := third.left_bit_bounds.2
  have ordered := third.ordered_left_bits
  have c246 := third.left_seam.1
  have c236 := third.left_seam.2.1
  have l236 := third.left_seam.2.2
  have c255 := third.left_fifth.1
  have l255 := third.left_fifth.2.1
  have c265 := third.left_fifth.2.2.1
  have c275 := third.left_fifth.2.2.2.1
  have high21 : H 21 7=(A 21 7+H 21 6)/10 :=
    r.high 21 (by decide) 7 (by decide) (by decide)
  have h217 : H 21 7=0 := by
    rw [anchors.coefficient217] at high21
    omega
  have odd217 : A 22 7=(A 21 7+L 21 7)%10+(A 21 7+H 21 6)%10 :=
    r.odd 21 (by decide) (by decide) 7 (by decide) (by decide)
  have a227 : A 22 7=3+H 21 6 := by
    rw [anchors.coefficient217,anchors.inlet217] at odd217
    omega
  have odd218 : A 22 8=(A 21 8+L 21 8)%10+(A 21 8+H 21 7)%10 :=
    r.odd 21 (by decide) (by decide) 8 (by decide) (by decide)
  rw [ports.coefficient218,ports.inlet218,h217] at odd218
  have high22 : H 22 7=(A 22 7+H 22 6)/10 :=
    r.high 22 (by decide) 7 (by decide) (by decide)
  have h227 : H 22 7=0 := by omega
  have low22 : L 22 7=(A 22 8+L 22 8)/10 :=
    r.low 22 (by decide) 7 (by decide) (by decide)
  have even22 : A 23 7=(A 22 7+L 22 7)%10+(A 22 8+H 22 7)%10 :=
    r.even 22 (by decide) (by decide) 7 (by decide) (by decide)
  rw [h227] at even22
  have low23 : L 23 6=(A 23 7+L 23 7)/10 :=
    r.low 23 (by decide) 6 (by decide) (by decide)
  have high23 : H 23 6=(A 23 6+H 23 5)/10 :=
    r.high 23 (by decide) 6 (by decide) (by decide)
  have h236 : H 23 6=0 := by omega
  have odd23 : A 24 7=(A 23 7+L 23 7)%10+(A 23 7+H 23 6)%10 :=
    r.odd 23 (by decide) (by decide) 7 (by decide) (by decide)
  rw [h236] at odd23
  have low24 : L 24 6=(A 24 7+L 24 7)/10 :=
    r.low 24 (by decide) 6 (by decide) (by decide)
  have high24 : H 24 6=(A 24 6+H 24 5)/10 :=
    r.high 24 (by decide) 6 (by decide) (by decide)
  have h246 : H 24 6=1 := by omega
  have even24 : A 25 6=(A 24 6+L 24 6)%10+(A 24 7+H 24 6)%10 :=
    r.even 24 (by decide) (by decide) 6 (by decide) (by decide)
  rw [h246] at even24
  have low25 : L 25 5=(A 25 6+L 25 6)/10 :=
    r.low 25 (by decide) 5 (by decide) (by decide)
  have high25 : H 25 5=(A 25 5+H 25 4)/10 :=
    r.high 25 (by decide) 5 (by decide) (by decide)
  have h255 : H 25 5=0 := by omega
  have odd25 : A 26 6=(A 25 6+L 25 6)%10+(A 25 6+H 25 5)%10 :=
    r.odd 25 (by decide) (by decide) 6 (by decide) (by decide)
  rw [h255] at odd25
  have low26 : L 26 5=(A 26 6+L 26 6)/10 :=
    r.low 26 (by decide) 5 (by decide) (by decide)
  have high26 : H 26 5=(A 26 5+H 26 4)/10 :=
    r.high 26 (by decide) 5 (by decide) (by decide)
  have even26 : A 27 5=(A 26 5+L 26 5)%10+(A 26 6+H 26 5)%10 :=
    r.even 26 (by decide) (by decide) 5 (by decide) (by decide)
  by_cases zero : H 19 7=0
  · have a228 : A 22 8=9 := by simpa only [zero] using odd218
    have l227 : L 22 7=L 22 8 := by omega
    have a237 : A 23 7=12+H 21 6+L 22 8 := by omega
    have left_one : L 26 4=1 := by omega
    have right_one : L 28 4=1 := by omega
    have a247 : A 24 7=4+2*H 21 6+2*L 22 8+L 23 7 := by omega
    have row25_small : A 25 6+L 25 6≤9 := by omega
    have step24 : A 25 6=7+L 24 6+(A 24 7+1)%10 := by omega
    have nine : A 24 7=9 := by omega
    have l246_same : L 24 6=L 24 7 := by omega
    have a256 : A 25 6=7+L 24 7 := by omega
    have a266 : A 26 6=14+2*L 24 7+L 25 6 := by omega
    have l265 : L 26 5=1 := by omega
    have h265 : H 26 5=1 := by omega
    have next_bound : A 27 5≤14 := by omega
    omega
  · have one : H 19 7=1 := by omega
    have a228 : A 22 8=1 := by simpa only [one] using odd218
    have l227 : L 22 7=0 := by omega
    have a237 : A 23 7=4+H 21 6 := by omega
    have left_zero : L 26 4=0 := by omega
    have a247 : A 24 7=8+2*H 21 6+L 23 7 := by omega
    have row25_large : 9≤A 25 6 := by omega
    have step24 : A 25 6=2+L 24 6+(A 24 7+1)%10 := by omega
    have eight : A 24 7=8 := by omega
    have l246_zero : L 24 6=0 := by omega
    have a256 : A 25 6=11 := by omega
    have a266 : A 26 6=2+L 25 6 := by omega
    have l265 : L 26 5=0 := by omega
    have h265 : H 26 5=0 := by omega
    have next_bound : A 27 5≤9 := by omega
    omega

/-- The seven arm is excluded by the accepted actual boundary obstruction;
the surviving nine arm contradicts the same third observed lap. -/
theorem first228_m17_zero_excluded
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (low : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+12) (c-10))=0)
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (seventeen : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+14) (c-11))=17)
    (fifteenth : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+15) (c-10))=0) :
    False := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  have original := first228_seventeen_zero_nine_refined Q hQ rotation t c hc heven ho
    values inlets low one seventeen fifteenth
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r : Rules A L H := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    E laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  have third : Query22ThirdLapPartialProfile.PartialProfile A L :=
    Query22ThirdLapPartialProfile.third_lap_partial_profile r.base values inlets
  exact nine_arm_contradiction r third original.2.2.original.original.anchors
    original.2.2.ports

/-- The original M17 hypotheses now select the positive fifteenth carry;
no choice is added to the physical caller. -/
theorem first228_m17_fifteenth_one
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (low : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+12) (c-10))=0)
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (seventeen : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+14) (c-11))=17) :
    normalizeInlet rotation (Fields.inlet (edge228 Q) (t+15) (c-10))=1 := by
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    (edge228 Q) laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  have bit := (r.bounds 15 (by decide) 10).2.1
  by_cases zero :
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+15) (c-10))=0
  · exact False.elim (first228_m17_zero_excluded Q hQ rotation t c hc heven ho
      values inlets low one seventeen zero)
  · omega

#print axioms UniformSixRelaxationProbe.Query22C0SeventeenZeroExcluded.nine_arm_contradiction
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenZeroExcluded.first228_m17_zero_excluded
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenZeroExcluded.first228_m17_fifteenth_one
end UniformSixRelaxationProbe.Query22C0SeventeenZeroExcluded
