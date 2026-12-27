import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstBitZero

/-! Generic M14 downstream transport from the preserved numerical source.
Only ancestry and namespace bindings change. All actual recurrence calculations
are recorded as exact reused proof regions; no row12 low-inlet is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFourteenTemporalSelection
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0GenericFourteenMiddleSeam
open Query22C0GenericFourteenFirstBitZero
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem eighth_predecessor
    (x h v : Nat)
    (_bx : x≤18) (_bh : h≤1) (_bv : v≤1)
    (_high : h=(x+v)/10)
    (_step : 5=(x+1)%10+(9+h)%10) : x=14 ∧ h=1 := by
  have hone : h=1 := by
    by_cases zero : h=0
    · rw [zero] at _step
      change 5=(x+1)%10+9 at _step
      omega
    · omega
  have lower : 9≤x := by
    rw [hone] at _high
    omega
  clear _high
  have nineOne : (9+1 : Nat)%10=0 := by decide
  rw [hone,nineOne,Nat.add_zero] at _step
  have remX : (x+1)%10+9=x := by omega
  exact ⟨by omega,hone⟩

private theorem selected_temporal_family
    (a e z f k m u x : Nat)
    (_be : e≤1) (_bf : f≤1) (_bu : u≤1) (_bx : x≤18)
    (_modes : FourteenTemporalModes a e z f k m u x)
    (_port : 9=(x+1)%10) :
    a=12 ∧ e=1 ∧ z=6 ∧ k=0 ∧ m=13 ∧ u=1 ∧ x=8 := by
  unfold FourteenTemporalModes at _modes
  rcases _modes with first | middle | last
  · rcases first with ⟨_a,_e,_z,_k,_m,_u,xzero⟩
    rw [xzero] at _port
    omega
  · rcases middle with ⟨lower,upper,zform,kzero,mform,xform⟩
    have xupper : x≤12 := by omega
    have xeight : x=8 := by omega
    have atwelve : a=12 := by omega
    have eone : e=1 := by omega
    have uone : u=1 := by omega
    exact ⟨atwelve,eone,by omega,kzero,by omega,uone,xeight⟩
  · rcases last with ⟨_a,_e,_z,_kf,_m,xform⟩
    have xrange : 13≤x ∧ x≤16 := by constructor <;> omega
    omega

structure FourteenSelectedTemporalProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenFirstBitZeroProfile A L H
  coefficient188 : A 18 8=14
  high188 : H 18 8=1
  high189 : H 18 9=1
  coefficient1511 : A 15 11=12
  inlet1511 : L 15 11=1
  coefficient1611 : A 16 11=6
  inlet1610 : L 16 10=0
  coefficient1710 : A 17 10=13
  inlet1710 : L 17 10=1
  coefficient1810 : A 18 10=8

/-- The retained ninth coefficient and next eighth coefficient select
the middle temporal family without adding a deeper spatial law. -/
theorem fourteen_temporal_selection_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenFirstBitZeroProfile A L H) :
    FourteenSelectedTemporalProfile A L H := by
  have temporal := p.original.original.original.original
  have a189 : A 18 9=9 := temporal.original.correlated.2.2.2.1
  have a198 : A 19 8=5 := temporal.original.correlated.2.2.2.2.1
  have one188 : L 18 8=1 := p.original.original.retained.second_bit
  have high188 : H 18 8=(A 18 8+H 18 7)/10 :=
    r.high 18 (by decide) 8 (by decide) (by decide)
  have even188 : A 19 8=(A 18 8+L 18 8)%10+(A 18 9+H 18 8)%10 :=
    r.even 18 (by decide) (by decide) 8 (by decide) (by decide)
  have eighth := eighth_predecessor
    (A 18 8) (H 18 8) (H 18 7)
    (r.bounds 18 (by decide) 8).1
    (r.bounds 18 (by decide) 8).2.2
    (r.bounds 18 (by decide) 7).2.2 high188
    (by simpa only [a198,one188,a189] using even188)
  have high189 : H 18 9=(A 18 9+H 18 8)/10 :=
    r.high 18 (by decide) 9 (by decide) (by decide)
  have h189 : H 18 9=1 := by
    simpa only [a189,eighth.2] using high189
  have even189 : A 19 9=(A 18 9+L 18 9)%10+(A 18 10+H 18 9)%10 :=
    r.even 18 (by decide) (by decide) 9 (by decide) (by decide)
  have nineOne : (9+1 : Nat)%10=0 := by decide
  have port : 9=(A 18 10+1)%10 := by
    simpa only [p.coefficient199,a189,p.inlet189,h189,nineOne,Nat.zero_add] using even189
  have selected := selected_temporal_family
    (A 15 11) (L 15 11) (A 16 11) (L 16 11)
    (L 16 10) (A 17 10) (L 17 10) (A 18 10)
    (r.bounds 15 (by decide) 11).2.1
    (r.bounds 16 (by decide) 11).2.1
    (r.bounds 17 (by decide) 10).2.1
    (r.bounds 18 (by decide) 10).1 temporal.modes port
  exact ⟨p,eighth.1,eighth.2,h189,selected.1,selected.2.1,selected.2.2.1,
    selected.2.2.2.1,selected.2.2.2.2.1,selected.2.2.2.2.2.1,
    selected.2.2.2.2.2.2⟩

#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenTemporalSelection.fourteen_temporal_selection_core
end UniformSixRelaxationProbe.Query22C0GenericFourteenTemporalSelection
