import P196.UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts

/-! The first third-lap bit of the retained low-one M14 branch.
The actual row18 ninth coefficient is supplied by the retained low-one
correlation. Its next ninth update excludes the first-bit-one alternatives.
All earlier profiles remain attached; no zero-first branch is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0FourteenBackwardPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem first_seam_zero
    (e w d z b n : Nat)
    (_be : e≤1) (_bw : w≤9) (_bd : d≤1) (_bb : b≤1)
    (_lower : 9≤n)
    (_low : e=(w+d)/10)
    (_odd : z=(w+d)%10+w%10)
    (_even : n=1+e+b+(z+1)%10) : e=0 := by
  have band : 10*e≤w+d ∧ w+d≤10*e+9 := by constructor <;> omega
  clear _low
  by_cases zero : e=0
  · exact zero
  · have one : e=1 := by omega
    have wnine : w=9 := by omega
    have dOne : d=1 := by omega
    rw [wnine,dOne] at _odd
    have znine : z=9 := by omega
    rw [one,znine] at _even
    omega

private theorem earlier_ninth_ports
    (w d z q b : Nat)
    (_bw : w≤9) (_bd : d≤1) (_bz : z≤18) (_bq : q≤1) (_bb : b≤1)
    (_low0 : 0=(w+d)/10)
    (_odd : z=(w+d)%10+w%10)
    (_low1 : b=(z+q)/10)
    (_step : 11=1+b+(z+1)%10) :
    w=9 ∧ d=0 ∧ z=18 ∧ b=1 := by
  have remainder : (z+1)%10<10 := Nat.mod_lt _ (by decide)
  have bone : b=1 := by omega
  have zlower : 9≤z := by
    rw [bone] at _low1
    omega
  clear _low1
  have remZ : (z+1)%10+9=z := by omega
  have zeighteen : z=18 := by omega
  have small : w+d<10 := by omega
  clear _low0
  have remLow : (w+d)%10=w+d := Nat.mod_eq_of_lt small
  have remW : w%10=w := Nat.mod_eq_of_lt (by omega)
  rw [remLow,remW] at _odd
  have wnine : w=9 := by omega
  have dzero : d=0 := by omega
  exact ⟨wnine,dzero,zeighteen,bone⟩

structure FourteenFirstBitZeroProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenBackwardProfile A L H
  first_bit : L 26 4=0
  second_bit : L 28 4=1
  inlet198 : L 19 8=0
  inlet189 : L 18 9=1
  coefficient199 : A 19 9=9
  inlet199 : L 19 9=0
  coefficient209 : A 20 9=18
  inlet208 : L 20 8=1
  middle_ports :
    A 21 8=11 ∧ L 21 8=1 ∧ A 22 8=3 ∧ L 22 7=0 ∧
    A 23 7=7 ∧ L 23 7=1 ∧ A 24 7=15 ∧ L 24 6=1
  sixth_ports :
    A 25 6=9 ∧ L 25 6=1 ∧ A 26 6=9 ∧ L 26 5=0 ∧
    H 26 6=0 ∧ L 26 6=0

/-- The low-one correlation, rather than an independent choice of a
ninth coefficient, fixes the first third-lap bit and its earlier ports. -/
theorem fourteen_first_bit_zero_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenBackwardProfile A L H) :
    FourteenFirstBitZeroProfile A L H := by
  have a189 : A 18 9=9 :=
    p.original.original.original.original.correlated.2.2.2.1
  have one188 : L 18 8=1 :=
    p.original.original.original.original.original.second_bit
  have bit189 := (r.bounds 18 (by decide) 9).2.1
  have low188 : L 18 8=(A 18 9+L 18 9)/10 :=
    r.low 18 (by decide) 8 (by decide) (by decide)
  have one189 : L 18 9=1 := by
    rw [one188,a189] at low188
    omega
  have even189 : A 19 9=(A 18 9+L 18 9)%10+(A 18 10+H 18 9)%10 :=
    r.even 18 (by decide) (by decide) 9 (by decide) (by decide)
  have nineOne : (9+1 : Nat)%10=0 := by decide
  have step189 : A 19 9=(A 18 10+H 18 9)%10 := by
    simpa only [a189,one189,nineOne,Nat.zero_add] using even189
  have upper199 : A 19 9≤9 := by
    have remainder : (A 18 10+H 18 9)%10<10 := Nat.mod_lt _ (by decide)
    omega
  have bit264 := (r.bounds 26 (by decide) 4).2.1
  have bit199 := (r.bounds 19 (by decide) 9).2.1
  have bit208 := (r.bounds 20 (by decide) 8).2.1
  have bit209 := (r.bounds 20 (by decide) 9).2.1
  have upper209 := (r.bounds 20 (by decide) 9).1
  have low198 : L 19 8=(A 19 9+L 19 9)/10 :=
    r.low 19 (by decide) 8 (by decide) (by decide)
  have lowSeam : L 26 4=(A 19 9+L 19 9)/10 := by
    simpa only [p.original.original.seam_bit] using low198
  have odd199 : A 20 9=(A 19 9+L 19 9)%10+(A 19 9+H 19 8)%10 :=
    r.odd 19 (by decide) (by decide) 9 (by decide) (by decide)
  have step199 : A 20 9=(A 19 9+L 19 9)%10+A 19 9%10 := by
    simpa only [p.original.original.high198,Nat.add_zero] using odd199
  have low208 : L 20 8=(A 20 9+L 20 9)/10 :=
    r.low 20 (by decide) 8 (by decide) (by decide)
  have a208 : A 20 8=11+L 26 4 := by
    simpa only [p.original.original.seam_bit] using p.original.original.coefficient208
  have even208 : A 21 8=(A 20 8+L 20 8)%10+(A 20 9+H 20 8)%10 :=
    r.even 20 (by decide) (by decide) 8 (by decide) (by decide)
  have rem208 : (11+L 26 4+L 20 8)%10=1+L 26 4+L 20 8 := by omega
  have next218 : A 21 8=1+L 26 4+L 20 8+(A 20 9+1)%10 := by
    simpa only [a208,p.high208,rem208] using even208
  have zero : L 26 4=0 := first_seam_zero
    (L 26 4) (A 19 9) (L 19 9) (A 20 9) (L 20 8) (A 21 8)
    bit264 upper199 bit199 bit208 p.range218.1 lowSeam step199 next218
  have selected :
      A 21 8=11 ∧ L 21 8=1 ∧ A 22 8=3 ∧ L 22 7=0 ∧
      A 23 7=7 ∧ L 23 7=1 ∧ A 24 7=15 ∧ L 24 6=1 := by
    have modes := p.modes
    unfold FourteenBackwardModes at modes
    rcases modes with good | bad | bad
    · exact good.2
    · have one := bad.1
      omega
    · have one := bad.1
      omega
  have earlier := earlier_ninth_ports
    (A 19 9) (L 19 9) (A 20 9) (L 20 9) (L 20 8)
    upper199 bit199 upper209 bit209 bit208
    (by simpa only [zero] using lowSeam) step199 low208
    (by simpa only [zero,selected.1,Nat.add_zero] using next218)
  have inlet198 : L 19 8=0 := by
    have seam := p.original.original.seam_bit
    omega
  have inlet256 : L 25 6=1 := by
    have sum := p.inlet256
    omega
  have coefficient266 : A 26 6=9 := by
    simpa only [zero] using p.coefficient266
  have inlet265 : L 26 5=0 := by
    simpa only [zero] using p.original.inlet265
  have high266 : H 26 6=0 := by
    simpa only [zero] using p.original.high266
  have inlet266 : L 26 6=0 := p.original.mixed_inlet266 zero p.seam_one
  exact ⟨p,zero,p.seam_one,inlet198,one189,
    earlier.1,earlier.2.1,earlier.2.2.1,earlier.2.2.2,selected,
    ⟨p.coefficient256,inlet256,coefficient266,inlet265,high266,inlet266⟩⟩

theorem first228_m14_first_bit_zero
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
    (low : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+12) (c-10))=0)
    (one : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+18) (c-7))=1)
    (fourteen : normalizeCoefficient rotation
      (Fields.column (edge228 Q) (t+14) (c-11))=14) :
    let A : Nat → Nat → Nat := fun i d =>
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))
    let L : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      Query22C0LowModeResidueProfile.RetainedLowModeResidueProfile A L H ∧
      FourteenFirstBitZeroProfile A L H := by
  let E := edge228 Q
  let A : Nat → Nat → Nat := fun i d =>
    normalizeCoefficient rotation (Fields.column E (t+i) (c-d))
  let L : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.inlet E (t+i) (c-d))
  let H : Nat → Nat → Nat := fun i d =>
    normalizeInlet rotation (Fields.high E (t+i) (c-d))
  have laws := First228Fields.first228_column_laws Q hQ (t+35)
  have r : Rules A L H := Query22ThirdObservedLapTenthRules.fields_normalized_rules
    E laws rotation t c (Nat.le_refl _) hc heven
    (by intro u hu hv; have bound := ho u hu hv; omega)
  have profiles := first228_m14_backward_ports
    Q hQ rotation t c hc heven ho values inlets low one fourteen
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    Query22C0LowModeResidueProfile.RetainedLowModeResidueProfile A L H ∧
    FourteenFirstBitZeroProfile A L H
  exact ⟨profiles.1,profiles.2.1,fourteen_first_bit_zero_core r profiles.2.2⟩


#print axioms UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero.fourteen_first_bit_zero_core
#print axioms UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero.first228_m14_first_bit_zero
end UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero
