import P196.UniformSixRelaxationProbe.Query22C0FourteenMiddleSeam

/-! Necessary third-lap ports for the retained M14 branch. The actual
ordered seam bits remain visible. The first and third alternatives keep
the row26 sixth-depth inlet free; only the middle alternative fixes it. -/
namespace UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0FourteenMiddleSeam
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def FourteenLateModes (e g a t z f k : Nat) : Prop :=
  (e=0 ∧ g=0 ∧ a=12 ∧ t=1 ∧ z=5 ∧ k=0) ∨
  (e=0 ∧ g=1 ∧ a=9 ∧ t=1 ∧ z=9 ∧ f=0 ∧ k=0) ∨
  (e=1 ∧ g=1 ∧ a=9 ∧ t=0 ∧ z=18 ∧ k=1)

private theorem fourteen_late_modes
    (e g a t z f k : Nat)
    (be : e≤1) (bg : g≤1) (ordered : e≤g)
    (bt : t≤1) (bf : f≤1) (bk : k≤1)
    (upper0 : e=0 → a≤12)
    (lowA : (a+t)/10+e=1)
    (oddA : z=(a+t)%10+a%10)
    (lowZ : k=(z+f)/10)
    (step : 11+4*g=(6+9*e+k)%10+(z+e)%10) :
    FourteenLateModes e g a t z f k := by
  have bandZ : 10*k≤z+f ∧ z+f≤10*k+9 := by constructor <;> omega
  clear lowZ
  unfold FourteenLateModes
  by_cases ezero : e=0
  · subst e
    have upper : a≤12 := upper0 rfl
    have bandA : 10≤a+t ∧ a+t≤19 := by constructor <;> omega
    clear lowA upper0
    change 11+4*g=(6+k)%10+z%10 at step
    have remSix : (6+k)%10=6+k := Nat.mod_eq_of_lt (by omega)
    by_cases anine : a=9
    · have tone : t=1 := by omega
      have znine : z=9 := by simpa only [anine,tone] using oddA
      rw [remSix,znine] at step
      change 11+4*g=6+k+9 at step
      have gone : g=1 := by omega
      have kzero : k=0 := by omega
      have fzero : f=0 := by omega
      exact Or.inr (Or.inl ⟨rfl,gone,anine,tone,znine,fzero,kzero⟩)
    · have lower : 10≤a := by omega
      have remLow : (a+t)%10+10=a+t := by omega
      have remHigh : a%10+10=a := by omega
      have zform : z+20=2*a+t := by omega
      have zsmall : z≤5 := by omega
      have kzero : k=0 := by omega
      have remZ : z%10=z := Nat.mod_eq_of_lt (by omega)
      rw [remSix,remZ,kzero] at step
      have gzero : g=0 := by omega
      have zfive : z=5 := by omega
      have atwelve : a=12 := by omega
      have tone : t=1 := by omega
      exact Or.inl ⟨rfl,gzero,atwelve,tone,zfive,kzero⟩
  · have eone : e=1 := by omega
    subst e
    have gone : g=1 := by omega
    subst g
    have bandA : a+t≤9 := by omega
    clear lowA upper0
    have remLow : (a+t)%10=a+t := Nat.mod_eq_of_lt (by omega)
    have remHigh : a%10=a := Nat.mod_eq_of_lt (by omega)
    rw [remLow,remHigh] at oddA
    have zsmall : z≤18 := by omega
    change 15=(15+k)%10+(z+1)%10 at step
    have remFifteen : (15+k)%10=5+k := by omega
    rw [remFifteen] at step
    have modBound : (z+1)%10<10 := Nat.mod_lt _ (by decide)
    have kone : k=1 := by omega
    have lowerZ : 9≤z := by omega
    have remZ : (z+1)%10+10=z+1 := by omega
    have zeighteen : z=18 := by omega
    have anine : a=9 := by omega
    have tzero : t=0 := by omega
    exact Or.inr (Or.inr ⟨rfl,rfl,anine,tzero,zeighteen,kone⟩)

structure FourteenThirdLapProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenMiddleProfile A L H
  high255 : H 25 5=0
  high265 : H 26 5=L 26 4
  high266 : H 26 6=L 26 4
  coefficient256 : A 25 6+3*L 28 4=12
  inlet256 : L 25 6+L 26 4=1
  coefficient266 : A 26 6=5+4*L 28 4+9*L 26 4
  inlet265 : L 26 5=L 26 4
  mixed_inlet266 : L 26 4=0 → L 28 4=1 → L 26 6=0
  modes : FourteenLateModes
    (L 26 4) (L 28 4) (A 25 6) (L 25 6)
    (A 26 6) (L 26 6) (L 26 5)

structure PartialSixthPortProfile (A L H : Nat → Nat → Nat) : Prop where
  high255 : H 25 5=0
  high265 : H 26 5=L 26 4
  high266 : H 26 6=L 26 4
  coefficient256 : A 25 6+3*L 28 4=12
  inlet256 : L 25 6+L 26 4=1
  coefficient266 : A 26 6=5+4*L 28 4+9*L 26 4
  inlet265 : L 26 5=L 26 4
  mixed_inlet266 : L 26 4=0 → L 28 4=1 → L 26 6=0
  modes : FourteenLateModes
    (L 26 4) (L 28 4) (A 25 6) (L 25 6)
    (A 26 6) (L 26 6) (L 26 5)


/-- Necessary sixth-depth ports supplied by Rules and the actual partial third-lap profile. -/
theorem partial_profile_sixth_port_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L) :
    PartialSixthPortProfile A L H := by
  have be : L 26 4≤1 := third.left_bit_bounds.1
  have bg : L 28 4≤1 := third.left_bit_bounds.2
  have ordered : L 26 4≤L 28 4 := third.ordered_left_bits
  have a255 : A 25 5=2+5*L 26 4 := third.left_fifth.1
  have relation255 : L 25 5+L 26 4=1 := third.left_fifth.2.1
  have a265 : A 26 5=6+9*L 26 4 := third.left_fifth.2.2.1
  have a275 : A 27 5=11+4*L 28 4 := third.left_fifth.2.2.2.1
  have high255 : H 25 5=(A 25 5+H 25 4)/10 :=
    r.high 25 (by decide) 5 (by decide) (by decide)
  have h255 : H 25 5=0 := by
    have bit := (r.bounds 25 (by decide) 4).2.2
    omega
  have high265 : H 26 5=(A 26 5+H 26 4)/10 :=
    r.high 26 (by decide) 5 (by decide) (by decide)
  have h265 : H 26 5=L 26 4 := by
    have bit := (r.bounds 26 (by decide) 4).2.2
    omega
  have low255 : L 25 5=(A 25 6+L 25 6)/10 :=
    r.low 25 (by decide) 5 (by decide) (by decide)
  have lowA : (A 25 6+L 25 6)/10+L 26 4=1 := by
    rw [← low255]
    exact relation255
  have odd256 : A 26 6=(A 25 6+L 25 6)%10+(A 25 6+H 25 5)%10 :=
    r.odd 25 (by decide) (by decide) 6 (by decide) (by decide)
  have oddA : A 26 6=(A 25 6+L 25 6)%10+A 25 6%10 := by
    simpa only [h255,Nat.add_zero] using odd256
  have low265 : L 26 5=(A 26 6+L 26 6)/10 :=
    r.low 26 (by decide) 5 (by decide) (by decide)
  have even265 : A 27 5=(A 26 5+L 26 5)%10+(A 26 6+H 26 5)%10 :=
    r.even 26 (by decide) (by decide) 5 (by decide) (by decide)
  have step : 11+4*L 28 4=(6+9*L 26 4+L 26 5)%10+(A 26 6+L 26 4)%10 := by
    simpa only [a265,a275,h265] using even265
  have upper0 : L 26 4=0 → A 25 6≤12 := by
    intro zero
    have a246 : A 24 6=12 := by
      simpa only [zero] using third.left_seam.1
    have bit := (r.bounds 24 (by decide) 6).2.1
    have even246 : A 25 6=(A 24 6+L 24 6)%10+(A 24 7+H 24 6)%10 :=
      r.even 24 (by decide) (by decide) 6 (by decide) (by decide)
    have rem : (12+L 24 6)%10=2+L 24 6 := by omega
    rw [a246,rem] at even246
    have other : (A 24 7+H 24 6)%10<10 := Nat.mod_lt _ (by decide)
    omega
  have selected := fourteen_late_modes
    (L 26 4) (L 28 4) (A 25 6) (L 25 6)
    (A 26 6) (L 26 6) (L 26 5)
    be bg ordered (r.bounds 25 (by decide) 6).2.1
    (r.bounds 26 (by decide) 6).2.1 (r.bounds 26 (by decide) 5).2.1
    upper0 lowA oddA low265 step
  have h266 : H 26 6=L 26 4 := by
    have eqn : H 26 6=(A 26 6+H 26 5)/10 :=
      r.high 26 (by decide) 6 (by decide) (by decide)
    rw [h265] at eqn
    rcases selected with h | h | h <;> omega
  have form256 : A 25 6+3*L 28 4=12 := by
    rcases selected with h | h | h <;> omega
  have formL256 : L 25 6+L 26 4=1 := by
    rcases selected with h | h | h <;> omega
  have form266 : A 26 6=5+4*L 28 4+9*L 26 4 := by
    rcases selected with h | h | h <;> omega
  have formL265 : L 26 5=L 26 4 := by
    rcases selected with h | h | h <;> omega
  have mixed : L 26 4=0 → L 28 4=1 → L 26 6=0 := by
    intro zero one
    rcases selected with h | h | h <;> omega
  exact ⟨h255,h265,h266,form256,formL256,form266,formL265,mixed,selected⟩

/-- The original M14 profile supplies the actual third-lap coefficients
and ordered bits. No extra Boundary or later observation window is used. -/
theorem fourteen_third_lap_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenMiddleProfile A L H) :
    FourteenThirdLapProfile A L H := by
  have q := partial_profile_sixth_port_core r p.third
  exact ⟨p,q.high255,q.high265,q.high266,q.coefficient256,
    q.inlet256,q.coefficient266,q.inlet265,q.mixed_inlet266,q.modes⟩

theorem first228_m14_third_lap_profile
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
      FourteenThirdLapProfile A L H := by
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
  have profiles := first228_m14_middle_seam
    Q hQ rotation t c hc heven ho values inlets low one fourteen
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    Query22C0LowModeResidueProfile.RetainedLowModeResidueProfile A L H ∧
    FourteenThirdLapProfile A L H
  exact ⟨profiles.1,profiles.2.1,fourteen_third_lap_core r profiles.2.2⟩

#print axioms UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile.fourteen_third_lap_core
#print axioms UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile.first228_m14_third_lap_profile
#print axioms UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile.partial_profile_sixth_port_core
end UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile
