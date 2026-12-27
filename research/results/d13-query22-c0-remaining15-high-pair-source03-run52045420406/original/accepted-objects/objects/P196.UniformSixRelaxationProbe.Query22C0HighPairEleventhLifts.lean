import Query22C0HighPairEleventhScalar
import P196.UniformSixRelaxationProbe.Query22C0HighPairContinuation
import P196.UniformSixRelaxationProbe.Query22ShiftedTenthBoundary

/-! Same-array depth-eleven lifts for the four retained high C0 pairs.
The seven exact leaf scalar endpoints are reused without reproof. The
additional Boundary remains explicit. The x=15 arm of high-eight is
narrowed only by the public low10 long lift and the actual even row8 law.
No full shift24 window, hidden period, low11 law or depth12 update is used. -/
namespace UniformSixRelaxationProbe.Query22C0HighPairEleventhLifts
open Query22ThirdObservedLapTenthRules
open Query22C0HighPairContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem high_one (w q : Nat) (lo : 10≤w) (hi : w≤18)
    (eq : q=w/10) : q=1 := by
  omega

private theorem seventeen_sum_bound (b n a : Nat) (hb : b≤1)
    (eq : a=(17+b)%10+n%10) : a≤17 := by
  have first : (17+b)%10≤8 := by omega
  have second : n%10<10 := Nat.mod_lt n (by decide)
  omega

private theorem c0_ports {A L H : Nat → Nat → Nat}
    (p : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H) :
    H 9 10=0 ∧ H 10 9=0 ∧ A 10 10=2*A 9 10+L 9 10 := by
  rcases p with ⟨_B,_b,_e,_a810,_h810,_a99,_a109,_h99,h109,h910,
    _small,tenth,_residue,_lifts⟩
  exact ⟨h910,h109,tenth⟩

private structure LiftEquations (A L H : Nat → Nat → Nat) : Prop where
  high1010 : H 10 10=1
  low9 : L 9 10=(A 9 11+L 9 11)/10
  odd9 : A 10 11=(A 9 11+L 9 11)%10+(A 9 11)%10
  low10 : L 10 10=(A 10 11+L 10 11)/10
  even10 : A 11 10=(A 10 10+L 10 10)%10+(A 10 11+1)%10

private theorem lift_equations {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (large : 10≤A 10 10) : LiftEquations A L H := by
  obtain ⟨h910,h109,_tenth⟩ := c0_ports c0
  have high1010 : H 10 10=(A 10 10+H 10 9)/10 :=
    r.high 10 (by decide) 10 (by decide) (by decide)
  have h1010 : H 10 10=1 :=
    high_one (A 10 10) (H 10 10) large (r.bounds 10 (by decide) 10).1
      (by simpa only [h109,Nat.add_zero] using high1010)
  have odd911 : A 10 11=(A 9 11+L 9 11)%10+(A 9 11+H 9 10)%10 :=
    extra.odd11 9 (by decide) (by decide)
  have even1010 : A 11 10=(A 10 10+L 10 10)%10+(A 10 11+H 10 10)%10 :=
    r.even 10 (by decide) (by decide) 10 (by decide) (by decide)
  exact {
    high1010 := h1010
    low9 := extra.low10 9 (by decide)
    odd9 := by simpa only [h910,Nat.add_zero] using odd911
    low10 := extra.low10 10 (by decide)
    even10 := by simpa only [h1010] using even1010 }

/-- The high-five later modes retain every exact depth-twelve residue. -/
def FiveNextModes (A L : Nat → Nat → Nat) : Prop :=
  (A 11 11=13 ∧
    ((L 10 11=0 ∧ (A 10 12=4 ∨ A 10 12=14)) ∨
      (L 10 11=1 ∧ (A 10 12=3 ∨ A 10 12=13)))) ∨
  (A 11 11=18 ∧ L 10 11=1 ∧ (A 10 12=8 ∨ A 10 12=18))

def FiveLifts (A L : Nat → Nat → Nat) : Prop :=
  A 9 11=9 ∧ L 9 11=0 ∧ A 10 11=18 ∧ L 10 10=1 ∧
  Query22C0ZeroPairEleventhProfile.LaterEleventhProfile A L ∧ FiveNextModes A L

def SixLifts (A L : Nat → Nat → Nat) : Prop :=
  (A 9 11=10 ∧ L 9 11=1 ∧ A 10 11=1 ∧ L 10 10=0) ∨
  (A 9 11=15 ∧ L 9 11=0 ∧ A 10 11=10 ∧ L 10 10=1)

/-- The old x=5 and x=6 arms remain correlated with their own new lifts. -/
def SevenLifts (A L : Nat → Nat → Nat) : Prop :=
  (A 11 10=5 ∧ (A 9 11=9 ∨ A 9 11=14) ∧ L 9 11=1 ∧
    A 10 11=9 ∧ L 10 11=0 ∧ L 10 10=0) ∨
  (A 11 10=6 ∧
    ((A 9 11=10 ∧ L 9 11=0 ∧ A 10 11=0 ∧ L 10 10=0) ∨
      ((A 9 11=9 ∨ A 9 11=14) ∧ L 9 11=1 ∧
        A 10 11=9 ∧ L 10 11=1 ∧ L 10 10=1)))

/-- In the old x=15 arm the actual row8 boundary excludes only a=18.
There is no additional constraint on L 10 11 in this arm. -/
def EightLifts (A L : Nat → Nat → Nat) : Prop :=
  (A 11 10=10 ∧
    ((A 9 11=11 ∧ L 9 11=0 ∧ A 10 11=2 ∧ L 10 10=0) ∨
      (A 9 11=15 ∧ L 9 11=1 ∧ A 10 11=11 ∧ L 10 10=1))) ∨
  (A 11 10=15 ∧ A 9 11=13 ∧ L 9 11=1 ∧ A 10 11=7 ∧ L 10 10=0)

private theorem lift_five {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (az : A 9 10=5) (lf : L 9 10=0) (old : FiveProfile A L H) :
    FiveLifts A L := by
  have w : A 10 10=10 := by
    simpa only [az,lf] using (c0_ports c0).2.2
  have d := lift_equations r extra c0 (by rw [w]; decide)
  obtain ⟨a,l,m,g⟩ := Query22C0HighPairEleventhScalar.high_five_lift
    (A 9 11) (L 9 11) (A 10 11) (L 10 11) (L 10 10)
    (r.bounds 9 (by decide) 11).2.1 (r.bounds 10 (by decide) 11).1
    (r.bounds 10 (by decide) 11).2.1 (r.bounds 10 (by decide) 10).2.1
    (by simpa only [lf] using d.low9) d.odd9 d.low10
    (by simpa only [old.1,w] using d.even10)
  have middle : Query22C0ZeroPairEleventhProfile.SharedMiddlePorts A L H := by
    rcases old with ⟨_x,_l,_n,_k,_p,_l139,_a149,_l149,_a158,ports⟩
    exact ports
  have later := Query22C0ZeroPairEleventhProfile.shared_eleventh_modes_core r extra middle
  have possible : A 11 11=13 ∨ A 11 11=18 := by
    rcases later.modes with ⟨_k,u,_e,_v⟩ | ⟨_k,u,_e,_v⟩
    · exact Or.inl u
    · exact Or.inr u
  have high1011 : H 10 11=(A 10 11+H 10 10)/10 :=
    extra.high11 10 (by decide)
  have h1011 : H 10 11=1 := by
    simpa only [m,d.high1010] using high1011
  have even1011 : A 11 11=(A 10 11+L 10 11)%10+(A 10 12+H 10 11)%10 :=
    extra.even11 10 (by decide) (by decide)
  have next : FiveNextModes A L :=
    Query22C0HighPairEleventhScalar.high_five_next_modes
      (A 10 12) (L 10 11) (A 11 11)
      (r.bounds 10 (by decide) 12).1 (r.bounds 10 (by decide) 11).2.1 possible
      (by simpa only [m,h1011] using even1011)
  exact ⟨a,l,m,g,later,next⟩

private theorem lift_six {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (az : A 9 10=6) (lf : L 9 10=1) (old : SixProfile A L) :
    SixLifts A L := by
  have w : A 10 10=13 := by
    simpa only [az,lf] using (c0_ports c0).2.2
  have d := lift_equations r extra c0 (by rw [w]; decide)
  exact Query22C0HighPairEleventhScalar.high_six_lifts
    (A 9 11) (L 9 11) (A 10 11) (L 10 11) (L 10 10)
    (r.bounds 9 (by decide) 11).1 (r.bounds 9 (by decide) 11).2.1
    (r.bounds 10 (by decide) 11).1 (r.bounds 10 (by decide) 11).2.1
    (r.bounds 10 (by decide) 10).2.1
    (by simpa only [lf] using d.low9) d.odd9 d.low10
    (by simpa only [old.1,w] using d.even10)

private theorem lift_seven {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (az : A 9 10=7) (lf : L 9 10=1) (old : SevenProfile A L) :
    SevenLifts A L := by
  have w : A 10 10=15 := by
    simpa only [az,lf] using (c0_ports c0).2.2
  have d := lift_equations r extra c0 (by rw [w]; decide)
  rcases old with arm | arm
  · have result := Query22C0HighPairEleventhScalar.high_seven_low_lifts
      (A 9 11) (L 9 11) (A 10 11) (L 10 11) (L 10 10)
      (r.bounds 9 (by decide) 11).1 (r.bounds 9 (by decide) 11).2.1
      (r.bounds 10 (by decide) 11).1 (r.bounds 10 (by decide) 11).2.1
      (r.bounds 10 (by decide) 10).2.1
      (by simpa only [lf] using d.low9) d.odd9 d.low10
      (by simpa only [arm.1,w] using d.even10)
    exact Or.inl ⟨arm.1,result⟩
  · have result := Query22C0HighPairEleventhScalar.high_seven_high_lifts
      (A 9 11) (L 9 11) (A 10 11) (L 10 11) (L 10 10)
      (r.bounds 9 (by decide) 11).1 (r.bounds 9 (by decide) 11).2.1
      (r.bounds 10 (by decide) 11).1 (r.bounds 10 (by decide) 11).2.1
      (r.bounds 10 (by decide) 10).2.1
      (by simpa only [lf] using d.low9) d.odd9 d.low10
      (by simpa only [arm.1,w] using d.even10)
    exact Or.inr ⟨arm.1,result⟩

private theorem high_eight_upper {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (az : A 9 10=8) : A 9 11≤17 := by
  have long := Query22TenthRightCarryZeroBoundary.right_carry_zero_with_low_ten
    c0 (r.bounds 8 (by decide) 11).2.1 (extra.low10 8 (by decide))
  have seventeen : A 8 11=17 := by
    simpa only [az] using long
  have even811 : A 9 11=(A 8 11+L 8 11)%10+(A 8 12+H 8 11)%10 :=
    extra.even11 8 (by decide) (by decide)
  exact seventeen_sum_bound (L 8 11) (A 8 12+H 8 11) (A 9 11)
    (r.bounds 8 (by decide) 11).2.1
    (by simpa only [seventeen] using even811)

private theorem lift_eight {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (az : A 9 10=8) (lf : L 9 10=1) (old : EightProfile A L) :
    EightLifts A L := by
  have w : A 10 10=17 := by
    simpa only [az,lf] using (c0_ports c0).2.2
  have d := lift_equations r extra c0 (by rw [w]; decide)
  rcases old with arm | arm
  · have result := Query22C0HighPairEleventhScalar.high_eight_low_lifts
      (A 9 11) (L 9 11) (A 10 11) (L 10 11) (L 10 10)
      (r.bounds 9 (by decide) 11).1 (r.bounds 9 (by decide) 11).2.1
      (r.bounds 10 (by decide) 11).1 (r.bounds 10 (by decide) 11).2.1
      (r.bounds 10 (by decide) 10).2.1
      (by simpa only [lf] using d.low9) d.odd9 d.low10
      (by simpa only [arm.1,w] using d.even10)
    exact Or.inl ⟨arm.1,result⟩
  · have result := Query22C0HighPairEleventhScalar.high_eight_high_lifts
      (A 9 11) (L 9 11) (A 10 11) (L 10 11) (L 10 10)
      (r.bounds 9 (by decide) 11).1 (r.bounds 9 (by decide) 11).2.1
      (r.bounds 10 (by decide) 11).1 (r.bounds 10 (by decide) 11).2.1
      (r.bounds 10 (by decide) 10).2.1
      (by simpa only [lf] using d.low9) d.odd9 d.low10
      (by simpa only [arm.1,w] using d.even10)
    rcases result with retained | excluded
    · exact Or.inr ⟨arm.1,retained⟩
    · have upper : A 9 11≤17 := high_eight_upper r extra c0 az
      have impossible : (18 : Nat)≤17 := by simpa only [excluded.1] using upper
      exact False.elim ((by decide : ¬ ((18 : Nat)≤17)) impossible)

/-- Each original high-pair arm is retained together with its own lift. -/
def HighPairEleventhProfile (A L H : Nat → Nat → Nat) : Prop :=
  (A 9 10=5 ∧ L 9 10=0 ∧ FiveProfile A L H ∧ FiveLifts A L) ∨
  (A 9 10=6 ∧ L 9 10=1 ∧ SixProfile A L ∧ SixLifts A L) ∨
  (A 9 10=7 ∧ L 9 10=1 ∧ SevenProfile A L ∧ SevenLifts A L) ∨
  (A 9 10=8 ∧ L 9 10=1 ∧ EightProfile A L ∧ EightLifts A L)

/-- The explicit additional Boundary supplies the spatial eleventh layer.
All arrays and all correlated arms are identical to the input profiles. -/
theorem c0_high_pair_eleventh_lifts_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (profile : HighPairProfile A L H) : HighPairEleventhProfile A L H := by
  rcases profile with ⟨az,lf,old⟩ | ⟨az,lf,old⟩ | ⟨az,lf,old⟩ | ⟨az,lf,old⟩
  · exact Or.inl ⟨az,lf,old,lift_five r extra c0 az lf old⟩
  · exact Or.inr (Or.inl ⟨az,lf,old,lift_six r extra c0 az lf old⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨az,lf,old,lift_seven r extra c0 az lf old⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨az,lf,old,lift_eight r extra c0 az lf old⟩))

/-- Same observed arrays provide the earlier profiles; Boundary stays explicit. -/
theorem observed_c0_high_pair_eleventh_lifts {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (zero : L 9 9=0) (selected : HighPairCases A L)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H) :
    HighPairEleventhProfile A L H := by
  have c0 := Query22TenthRightCarryZeroBoundary.observed_right_carry_zero_boundary
    r values inlets zero
  have profile := observed_c0_high_pair_continuation r values inlets zero selected
  exact c0_high_pair_eleventh_lifts_core r extra c0 profile

#print axioms UniformSixRelaxationProbe.Query22C0HighPairEleventhLifts.c0_high_pair_eleventh_lifts_core
#print axioms UniformSixRelaxationProbe.Query22C0HighPairEleventhLifts.observed_c0_high_pair_eleventh_lifts
end UniformSixRelaxationProbe.Query22C0HighPairEleventhLifts
