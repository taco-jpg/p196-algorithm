import P196.UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile

/-! Backward ports of the retained M14 low-one branch.
The existing third-lap sixth-depth values are joined to the actual
rows20--24 Tenth equations. The second third-lap bit is forced to one,
while all three earlier carry families and the full original profile
remain attached. This is a necessary refinement, not a realization. -/
namespace UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0FourteenMiddleSeam
open Query22C0FourteenThirdLapProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private def DownstreamCases (e g x l y k : Nat) : Prop :=
  (e=0 ∧ g=0 ∧ x=9 ∧ l=0 ∧ y=18 ∧ k=1) ∨
  (e=0 ∧ g=1 ∧ x=7 ∧ l=1 ∧ y=15 ∧ k=1) ∨
  (e=1 ∧ g=1 ∧ x=10 ∧ l=1 ∧ y=1 ∧ k=0) ∨
  (e=1 ∧ g=1 ∧ x=15 ∧ l=0 ∧ y=10 ∧ k=1)

private theorem downstream_cases
    (e g x l y q k a : Nat)
    (_be : e≤1) (_bg : g≤1) (_ordered : e≤g)
    (_bl : l≤1) (_bq : q≤1) (_bk : k≤1)
    (_lower : 4+2*e≤x)
    (_lowX : e=(x+l)/10)
    (_oddX : y=(x+l)%10+x%10)
    (_lowY : k=(y+q)/10)
    (_step : a=(12+5*e+k)%10+(y+1)%10)
    (_form : a+3*g=12) :
    DownstreamCases e g x l y k := by
  have bandX : 10*e≤x+l ∧ x+l≤10*e+9 := by constructor <;> omega
  have bandY : 10*k≤y+q ∧ y+q≤10*k+9 := by constructor <;> omega
  clear _lowX _lowY
  unfold DownstreamCases
  by_cases ezero : e=0
  · have remLow : (x+l)%10=x+l := Nat.mod_eq_of_lt (by omega)
    have remHigh : x%10=x := Nat.mod_eq_of_lt (by omega)
    rw [remLow,remHigh] at _oddX
    have yform : y=2*x+l := by omega
    have yupper : y≤18 := by omega
    have first : (12+5*e+k)%10=2+k := by omega
    rw [first] at _step
    by_cases gzero : g=0
    · have avalue : a=12 := by omega
      have remainder : (y+1)%10<10 := Nat.mod_lt _ (by decide)
      have kone : k=1 := by omega
      have ylower : 9≤y := by omega
      have remY : (y+1)%10+9=y := by omega
      have yvalue : y=18 := by omega
      have xvalue : x=9 := by omega
      have lzero : l=0 := by omega
      exact Or.inl ⟨ezero,gzero,xvalue,lzero,yvalue,kone⟩
    · have gone : g=1 := by omega
      have avalue : a=9 := by omega
      by_cases kzero : k=0
      · have ysmall : y≤9 := by omega
        have notnine : y≠9 := by
          intro nine
          rw [nine] at _step
          omega
        have remY : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
        rw [remY] at _step
        omega
      · have kone : k=1 := by omega
        have ylower : 9≤y := by omega
        have remY : (y+1)%10+9=y := by omega
        have yvalue : y=15 := by omega
        have xvalue : x=7 := by omega
        have lone : l=1 := by omega
        exact Or.inr (Or.inl ⟨ezero,gone,xvalue,lone,yvalue,kone⟩)
  · have eone : e=1 := by omega
    have gone : g=1 := by omega
    have avalue : a=9 := by omega
    have first : (12+5*e+k)%10=7+k := by omega
    rw [first] at _step
    have notnine : x≠9 := by
      intro nine
      have lone : l=1 := by omega
      rw [nine,lone] at _oddX
      have ynine : y=9 := by omega
      rw [ynine] at _step
      omega
    have xlower : 10≤x := by omega
    have remLow : (x+l)%10+10=x+l := by omega
    have remHigh : x%10+10=x := by omega
    have yform : y+20=2*x+l := by omega
    have yupper : y≤18 := by omega
    by_cases kzero : k=0
    · have ysmall : y≤9 := by omega
      have notnineY : y≠9 := by
        intro nine
        rw [nine] at _step
        omega
      have remY : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
      rw [remY] at _step
      have yvalue : y=1 := by omega
      have xvalue : x=10 := by omega
      have lone : l=1 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨eone,gone,xvalue,lone,yvalue,kzero⟩))
    · have kone : k=1 := by omega
      have ylower : 9≤y := by omega
      have remY : (y+1)%10+9=y := by omega
      have yvalue : y=10 := by omega
      have xvalue : x=15 := by omega
      have lzero : l=0 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨eone,gone,xvalue,lzero,yvalue,kone⟩))

/-- The actual row22 eighth-depth inlet is free in the first and third
families. The second family forces it to zero. -/
def FourteenBackwardModes (e n s v b u x l y k : Nat) : Prop :=
  (e=0 ∧ n=11 ∧ s=1 ∧ v=3 ∧ u=0 ∧ x=7 ∧ l=1 ∧ y=15 ∧ k=1) ∨
  (e=1 ∧ n=9 ∧ s=1 ∧ v=9 ∧ b=0 ∧ u=0 ∧ x=15 ∧ l=0 ∧ y=10 ∧ k=1) ∨
  (e=1 ∧ n=12 ∧ s=0 ∧ v=4 ∧ u=0 ∧ x=10 ∧ l=1 ∧ y=1 ∧ k=0)

private theorem upstream_cases
    (e g n s v b u x l y k : Nat)
    (_be : e≤1) (_bs : s≤1) (_bb : b≤1) (_bu : u≤1)
    (_lower : 9≤n) (_upper : n≤11+e)
    (_lowN : 1=(n+s)/10)
    (_oddN : v=(n+s)%10+n%10)
    (_lowV : u=(v+b)/10)
    (_step : x=4+2*e+u+v%10)
    (_cases : DownstreamCases e g x l y k) :
    g=1 ∧ FourteenBackwardModes e n s v b u x l y k := by
  have bandN : 10≤n+s ∧ n+s≤19 := by constructor <;> omega
  have bandV : 10*u≤v+b ∧ v+b≤10*u+9 := by constructor <;> omega
  clear _lowN _lowV
  unfold DownstreamCases at _cases
  unfold FourteenBackwardModes
  by_cases nnine : n=9
  · have sone : s=1 := by omega
    rw [nnine,sone] at _oddN
    have vnine : v=9 := by omega
    rw [vnine] at _step
    change x=4+2*e+u+9 at _step
    rcases _cases with first | second | third | fourth
    · omega
    · omega
    · omega
    · have uzero : u=0 := by omega
      have bzero : b=0 := by omega
      exact ⟨fourth.2.1,Or.inr (Or.inl
        ⟨fourth.1,nnine,sone,vnine,bzero,uzero,
          fourth.2.2.1,fourth.2.2.2.1,fourth.2.2.2.2.1,fourth.2.2.2.2.2⟩)⟩
  · have nlower : 10≤n := by omega
    have nupper : n≤12 := by omega
    have remLow : (n+s)%10+10=n+s := by omega
    have remHigh : n%10+10=n := by omega
    have vform : v+20=2*n+s := by omega
    have vsmall : v≤5 := by omega
    have uzero : u=0 := by omega
    have remV : v%10=v := Nat.mod_eq_of_lt (by omega)
    rw [remV,uzero] at _step
    rcases _cases with first | second | third | fourth
    · omega
    · have nvalue : n=11 := by omega
      have sone : s=1 := by omega
      have vvalue : v=3 := by omega
      exact ⟨second.2.1,Or.inl
        ⟨second.1,nvalue,sone,vvalue,uzero,
          second.2.2.1,second.2.2.2.1,second.2.2.2.2.1,second.2.2.2.2.2⟩⟩
    · have nvalue : n=12 := by omega
      have szero : s=0 := by omega
      have vvalue : v=4 := by omega
      exact ⟨third.2.1,Or.inr (Or.inr
        ⟨third.1,nvalue,szero,vvalue,uzero,
          third.2.2.1,third.2.2.2.1,third.2.2.2.2.1,third.2.2.2.2.2⟩)⟩
    · omega

structure FourteenBackwardProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenThirdLapProfile A L H
  seam_one : L 28 4=1
  high208 : H 20 8=1
  high236 : H 23 6=0
  high246 : H 24 6=1
  range218 : 9≤A 21 8 ∧ A 21 8≤11+L 26 4
  coefficient256 : A 25 6=9
  inlet256 : L 25 6+L 26 4=1
  coefficient266 : A 26 6=9+9*L 26 4
  inlet227 : L 22 7=0
  modes : FourteenBackwardModes
    (L 26 4) (A 21 8) (L 21 8) (A 22 8) (L 22 8) (L 22 7)
    (A 23 7) (L 23 7) (A 24 7) (L 24 6)

/-- The earlier even row20 update removes only the provisional zero
second-seam branch. Every original profile and unforced carry survives. -/
theorem fourteen_backward_ports_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenThirdLapProfile A L H) :
    FourteenBackwardProfile A L H := by
  have be : L 26 4≤1 := p.original.third.left_bit_bounds.1
  have bg : L 28 4≤1 := p.original.third.left_bit_bounds.2
  have ordered : L 26 4≤L 28 4 := p.original.third.ordered_left_bits
  have a208 : A 20 8=11+L 26 4 := by
    simpa only [p.original.seam_bit] using p.original.coefficient208
  have high208 : H 20 8=(A 20 8+H 20 7)/10 :=
    r.high 20 (by decide) 8 (by decide) (by decide)
  have h208 : H 20 8=1 := by
    rw [a208,p.original.high207] at high208
    omega
  have bit208 := (r.bounds 20 (by decide) 8).2.1
  have even208 : A 21 8=(A 20 8+L 20 8)%10+(A 20 9+H 20 8)%10 :=
    r.even 20 (by decide) (by decide) 8 (by decide) (by decide)
  have rem208 : (11+L 26 4+L 20 8)%10=1+L 26 4+L 20 8 := by omega
  rw [a208,rem208] at even208
  have other208 : (A 20 9+H 20 8)%10<10 := Nat.mod_lt _ (by decide)
  have upper218 : A 21 8≤11+L 26 4 := by omega
  have lower218 : 9≤A 21 8 := p.original.range218.1
  have bit218 := (r.bounds 21 (by decide) 8).2.1
  have low217 : L 21 7=(A 21 8+L 21 8)/10 :=
    r.low 21 (by decide) 7 (by decide) (by decide)
  have odd218 : A 22 8=(A 21 8+L 21 8)%10+(A 21 8+H 21 7)%10 :=
    r.odd 21 (by decide) (by decide) 8 (by decide) (by decide)
  have bit228 := (r.bounds 22 (by decide) 8).2.1
  have bit227 := (r.bounds 22 (by decide) 7).2.1
  have low227 : L 22 7=(A 22 8+L 22 8)/10 :=
    r.low 22 (by decide) 7 (by decide) (by decide)
  have even227 : A 23 7=(A 22 7+L 22 7)%10+(A 22 8+H 22 7)%10 :=
    r.even 22 (by decide) (by decide) 7 (by decide) (by decide)
  have a227 : A 22 7=4+2*L 26 4 := by
    simpa only [p.original.seam_bit] using p.original.coefficient227
  have rem227 : (4+2*L 26 4+L 22 7)%10=4+2*L 26 4+L 22 7 :=
    Nat.mod_eq_of_lt (by omega)
  have step227 : A 23 7=4+2*L 26 4+L 22 7+A 22 8%10 := by
    simpa only [a227,p.original.high227,Nat.add_zero,rem227] using even227
  have lower237 : 4+2*L 26 4≤A 23 7 := by omega

  have a236 : A 23 6=6+2*L 26 4 := p.original.third.left_seam.2.1
  have high236 : H 23 6=(A 23 6+H 23 5)/10 :=
    r.high 23 (by decide) 6 (by decide) (by decide)
  have bit235 := (r.bounds 23 (by decide) 5).2.2
  have h236 : H 23 6=0 := by
    rw [a236] at high236
    omega
  have low236 : L 23 6=(A 23 7+L 23 7)/10 :=
    r.low 23 (by decide) 6 (by decide) (by decide)
  have odd237 : A 24 7=(A 23 7+L 23 7)%10+(A 23 7+H 23 6)%10 :=
    r.odd 23 (by decide) (by decide) 7 (by decide) (by decide)
  have a246 : A 24 6=12+5*L 26 4 := p.original.third.left_seam.1
  have high246 : H 24 6=(A 24 6+H 24 5)/10 :=
    r.high 24 (by decide) 6 (by decide) (by decide)
  have bit245 := (r.bounds 24 (by decide) 5).2.2
  have h246 : H 24 6=1 := by
    rw [a246] at high246
    omega
  have low246 : L 24 6=(A 24 7+L 24 7)/10 :=
    r.low 24 (by decide) 6 (by decide) (by decide)
  have even246 : A 25 6=(A 24 6+L 24 6)%10+(A 24 7+H 24 6)%10 :=
    r.even 24 (by decide) (by decide) 6 (by decide) (by decide)
  have selected := downstream_cases
    (L 26 4) (L 28 4) (A 23 7) (L 23 7) (A 24 7) (L 24 7)
    (L 24 6) (A 25 6) be bg ordered
    (r.bounds 23 (by decide) 7).2.1 (r.bounds 24 (by decide) 7).2.1
    (r.bounds 24 (by decide) 6).2.1 lower237
    (by simpa only [p.original.third.left_seam.2.2] using low236)
    (by simpa only [h236,Nat.add_zero] using odd237) low246
    (by simpa only [a246,h246] using even246) p.coefficient256
  have upstream := upstream_cases
    (L 26 4) (L 28 4) (A 21 8) (L 21 8) (A 22 8) (L 22 8)
    (L 22 7) (A 23 7) (L 23 7) (A 24 7) (L 24 6)
    be bit218 bit228 bit227 lower218 upper218
    (by simpa only [p.original.inlet217] using low217)
    (by simpa only [p.original.high217,Nat.add_zero] using odd218)
    low227 step227 selected
  have gone : L 28 4=1 := upstream.1
  have a256 : A 25 6=9 := by
    have form := p.coefficient256
    omega
  have a266 : A 26 6=9+9*L 26 4 := by
    have form := p.coefficient266
    omega
  have l227 : L 22 7=0 := by
    have modes := upstream.2
    rcases modes with first | second | third <;> omega
  exact {
    original := p
    seam_one := gone
    high208 := h208
    high236 := h236
    high246 := h246
    range218 := ⟨lower218,upper218⟩
    coefficient256 := a256
    inlet256 := p.inlet256
    coefficient266 := a266
    inlet227 := l227
    modes := upstream.2 }

theorem first228_m14_backward_ports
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
      FourteenBackwardProfile A L H := by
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
  have profiles := first228_m14_third_lap_profile
    Q hQ rotation t c hc heven ho values inlets low one fourteen
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    Query22C0LowModeResidueProfile.RetainedLowModeResidueProfile A L H ∧
    FourteenBackwardProfile A L H
  exact ⟨profiles.1,profiles.2.1,fourteen_backward_ports_core r profiles.2.2⟩

#print axioms UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts.fourteen_backward_ports_core
#print axioms UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts.first228_m14_backward_ports
end UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts
