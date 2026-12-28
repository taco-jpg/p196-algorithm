import P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge
import P196.UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile

/-! The actual M13 one-carry arm has a unique early coefficient chain
and fixed third-lap seventh/eighth ports. The generic partial-profile
sixth-depth theorem is reused directly. The complete zero-arm result,
original M13 profile and observations remain retained. -/
namespace UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0ThirteenSuccessor
open Query22C0ThirteenZeroLateBridge Query22C0SeventeenOneLateTailProfile
open Query22C0FourteenThirdLapProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem one_middle
    (q j k u b : Nat) (lower : 3≤q) (small : q+j≤9)
    (bitj : j≤1) (bitu : u≤1) (bitb : b≤1)
    (step19 : k=2*q+j) (low20 : b=(k+u)/10)
    (step20 : 9=(17+b)%10+(k+1)%10) :
    q=5 ∧ j=0 ∧ k=10 ∧ b=1 := by
  have range : 6≤k ∧ k≤18 := by constructor <;> omega
  have rem17 : (17+b)%10=7+b := by omega
  rw [rem17] at step20
  have lowerk : 10≤k := by
    by_cases nine : k=9
    · rw [nine] at step20
      omega
    · by_cases upperk : k≤8
      · have bzero : b=0 := by omega
        have remk : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
        rw [bzero,remk] at step20
        omega
      · omega
  have bone : b=1 := by omega
  have remk : (k+1)%10+10=k+1 := by omega
  have kten : k=10 := by omega
  have qfive : q=5 := by omega
  have jzero : j=0 := by omega
  exact ⟨qfive,jzero,kten,bone⟩

private theorem one_initial
    (v e z f k x u y g b : Nat)
    (lower : 3≤v) (small : v+e≤9)
    (bite : e≤1) (bitf : f≤1) (bitk : k≤1)
    (bitu : u≤1) (bitg : g≤1) (bitb : b≤1) (zbound : z≤18)
    (step15 : z=(v+e)%10+(v+1)%10)
    (low16 : k=(z+f)/10)
    (step16 : x=(4+k)%10+z%10)
    (low17 : 1=(x+u)/10)
    (step17 : y=(x+u)%10+(x+1)%10)
    (low18 : b=(y+g)/10)
    (step18 : 5=(3+b)%10+y%10) :
    v=7 ∧ e=0 ∧ z=15 ∧ k=1 ∧ x=10 ∧ u=1 ∧ y=2 ∧ b=0 := by
  have first15 : (v+e)%10=v+e := Nat.mod_eq_of_lt (by omega)
  rw [first15] at step15
  have zlower : 7≤z := by
    by_cases nine : v=9
    · have ezero : e=0 := by omega
      have znine : z=9 := by simpa only [nine,ezero] using step15
      omega
    · have rem : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
      rw [rem] at step15
      omega
  have rem4 : (4+k)%10=4+k := Nat.mod_eq_of_lt (by omega)
  rw [rem4] at step16
  have xrange : 9≤x ∧ x≤14 := by constructor <;> omega
  have ybound : y≤10 := by
    by_cases nine : x=9
    · have uone : u=1 := by omega
      have yzero : y=0 := by simpa only [nine,uone] using step17
      omega
    · have xlarge : 10≤x := by omega
      have remLow : (x+u)%10+10=x+u := by omega
      have remHigh : (x+1)%10+10=x+1 := by omega
      omega
  have rem3 : (3+b)%10=3+b := Nat.mod_eq_of_lt (by omega)
  rw [rem3] at step18
  have ytwo : y=2 := by
    by_cases ten : y=10
    · rw [ten] at step18
      omega
    · have remy : y%10=y := Nat.mod_eq_of_lt (by omega)
      rw [remy] at step18
      have ysmall : y≤2 := by omega
      have bzero : b=0 := by omega
      omega
  have bzero : b=0 := by omega
  have xlarge : 10≤x := by
    by_cases nine : x=9
    · have uone : u=1 := by omega
      rw [nine,uone] at step17
      omega
    · omega
  have remLow : (x+u)%10+10=x+u := by omega
  have remHigh : (x+1)%10+10=x+1 := by omega
  have xten : x=10 := by omega
  have uone : u=1 := by omega
  have zlarge : 10≤z := by
    by_cases smallz : z≤8
    · have kzero : k=0 := by omega
      have remz : z%10=z := Nat.mod_eq_of_lt (by omega)
      rw [kzero,remz] at step16
      omega
    · by_cases nine : z=9
      · rw [nine] at step16
        omega
      · omega
  have kone : k=1 := by omega
  have remz : z%10+10=z := by omega
  have zfifteen : z=15 := by omega
  have vsmall : v≤8 := by
    by_cases nine : v=9
    · have ezero : e=0 := by omega
      rw [nine,ezero] at step15
      omega
    · omega
  have remv : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
  rw [remv] at step15
  have vseven : v=7 := by omega
  have ezero : e=0 := by omega
  exact ⟨vseven,ezero,zfifteen,kone,xten,uone,ytwo,bzero⟩

def OneInitialRows (A L : Nat → Nat → Nat) : Prop :=
  A 15 11=7 ∧ L 15 11=0 ∧ A 16 11=15 ∧ L 16 10=1 ∧
  A 17 10=10 ∧ L 17 10=1 ∧ A 18 10=2 ∧ L 18 9=0

structure ThirteenOneLateProfile (A L H : Nat → Nat → Nat) : Prop where
  original : ThirteenAnchors A L H
  third : Query22ThirdLapPartialProfile.PartialProfile A L
  early : ShiftedEarlyProfile A L H
  sixth : PartialSixthPortProfile A L H
  one_mode : L 17 9=1
  right_bit : L 28 4=1
  initial : OneInitialRows A L
  coefficient189 : A 18 9=3
  coefficient198 : A 19 8=8
  inlet198 : L 19 8=0
  coefficient208 : A 20 8=17
  high198 : H 19 8=0
  high208 : H 20 8=1
  coefficient199 : A 19 9=5
  inlet199 : L 19 9=0
  coefficient209 : A 20 9=10
  inlet208 : L 20 8=1
  coefficient218 : A 21 8=9
  inlet218 : L 21 8=0
  high217 : H 21 7=0
  high218 : H 21 8=0
  coefficient227 : A 22 7=15
  inlet227 : L 22 7=1
  high227 : H 22 7=1
  coefficient228 : A 22 8=18
  coefficient237 : A 23 7=15
  inlet237 : L 23 7=0
  coefficient247 : A 24 7=10
  inlet246 : L 24 6=1

/-- Retain the unique one-carry branch using only actual-array laws.
The sixth-depth tail is supplied by the existing generic partial theorem. -/
theorem thirteen_one_late_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (early : ShiftedEarlyProfile A L H)
    (p : ThirteenAnchors A L H) (one : L 17 9=1) :
    ThirteenOneLateProfile A L H := by
  have selected : A 18 9=3 ∧ A 19 8=8 ∧ L 19 8=0 ∧
      A 21 7=7 ∧ L 21 7=0 ∧ L 26 4=1 := by
    rcases p.modes with left | right
    · have contrary : L 17 9=0 := left.1
      omega
    · exact right.2
  rcases selected with ⟨a189,a198,l198,a217,l217,l264⟩
  have l284 : L 28 4=1 := by
    have ordered := third.ordered_left_bits
    have bit := third.left_bit_bounds.2
    omega
  have sixth := partial_profile_sixth_port_core r third
  have a256 : A 25 6=9 := by
    have form := sixth.coefficient256
    omega
  have a236 : A 23 6=8 := by
    have form := third.left_seam.2.1
    omega
  have a246 : A 24 6=17 := by
    have form := third.left_seam.1
    omega
  have high198 : H 19 8=(A 19 8+H 19 7)/10 :=
    r.high 19 (by decide) 8 (by decide) (by decide)
  have h198 : H 19 8=0 := by
    simpa only [a198,early.high197] using high198
  have odd198 : A 20 8=(A 19 8+L 19 8)%10+(A 19 8+H 19 7)%10 :=
    r.odd 19 (by decide) (by decide) 8 (by decide) (by decide)
  have a208 : A 20 8=17 := by
    simpa only [a198,l198,early.high197] using odd198
  have bh207 := (r.bounds 20 (by decide) 7).2.2
  have high208 : H 20 8=(A 20 8+H 20 7)/10 :=
    r.high 20 (by decide) 8 (by decide) (by decide)
  have h208 : H 20 8=1 := by omega
  have bl208 := (r.bounds 20 (by decide) 8).2.1
  have even208 : A 21 8=(A 20 8+L 20 8)%10+(A 20 9+H 20 8)%10 :=
    r.even 20 (by decide) (by decide) 8 (by decide) (by decide)
  have rem208 : (17+L 20 8)%10=7+L 20 8 := by omega
  have lower218 : 7≤A 21 8 := by
    rw [a208,h208,rem208] at even208
    omega
  have low217 : L 21 7=(A 21 8+L 21 8)/10 :=
    r.low 21 (by decide) 7 (by decide) (by decide)
  have small218 : A 21 8+L 21 8≤9 := by omega
  have bh215 := (r.bounds 21 (by decide) 5).2.2
  have high216 : H 21 6=(A 21 6+H 21 5)/10 :=
    r.high 21 (by decide) 6 (by decide) (by decide)
  have h216 : H 21 6=1 := by
    have a216 := early.coefficient216
    omega
  have high217 : H 21 7=(A 21 7+H 21 6)/10 :=
    r.high 21 (by decide) 7 (by decide) (by decide)
  have h217 : H 21 7=0 := by
    simpa only [a217,h216] using high217
  have odd217 : A 22 7=(A 21 7+L 21 7)%10+(A 21 7+H 21 6)%10 :=
    r.odd 21 (by decide) (by decide) 7 (by decide) (by decide)
  have a227 : A 22 7=15 := by
    simpa only [a217,l217,h216] using odd217
  have odd218 : A 22 8=(A 21 8+L 21 8)%10+(A 21 8+H 21 7)%10 :=
    r.odd 21 (by decide) (by decide) 8 (by decide) (by decide)
  have rem218l : (A 21 8+L 21 8)%10=A 21 8+L 21 8 :=
    Nat.mod_eq_of_lt (by omega)
  have rem218 : A 21 8%10=A 21 8 := Nat.mod_eq_of_lt (by omega)
  have linear228 : A 22 8=2*A 21 8+L 21 8 := by
    rw [h217,Nat.add_zero,rem218l,rem218] at odd218
    omega
  have ba228 := (r.bounds 22 (by decide) 8).1
  have bl228 := (r.bounds 22 (by decide) 8).2.1
  have low227 : L 22 7=(A 22 8+L 22 8)/10 :=
    r.low 22 (by decide) 7 (by decide) (by decide)
  have l227 : L 22 7=1 := by omega
  have bh226 := (r.bounds 22 (by decide) 6).2.2
  have high227 : H 22 7=(A 22 7+H 22 6)/10 :=
    r.high 22 (by decide) 7 (by decide) (by decide)
  have h227 : H 22 7=1 := by omega
  have even227 : A 23 7=(A 22 7+L 22 7)%10+(A 22 8+H 22 7)%10 :=
    r.even 22 (by decide) (by decide) 7 (by decide) (by decide)
  have rem228 : (A 22 8+1)%10+10=A 22 8+1 := by omega
  have linear237 : A 23 7+3=A 22 8 := by
    rw [a227,l227,h227] at even227
    omega
  have range237 : 11≤A 23 7 ∧ A 23 7≤15 := by constructor <;> omega
  have bh235 := (r.bounds 23 (by decide) 5).2.2
  have high236 : H 23 6=(A 23 6+H 23 5)/10 :=
    r.high 23 (by decide) 6 (by decide) (by decide)
  have h236 : H 23 6=0 := by omega
  have bl237 := (r.bounds 23 (by decide) 7).2.1
  have odd237 : A 24 7=(A 23 7+L 23 7)%10+(A 23 7+H 23 6)%10 :=
    r.odd 23 (by decide) (by decide) 7 (by decide) (by decide)
  have rem237l : (A 23 7+L 23 7)%10+10=A 23 7+L 23 7 := by omega
  have rem237 : A 23 7%10+10=A 23 7 := by omega
  have linear247 : A 24 7+20=2*A 23 7+L 23 7 := by
    rw [h236,Nat.add_zero] at odd237
    omega
  have range247 : 2≤A 24 7 ∧ A 24 7≤11 := by constructor <;> omega
  have bl246 := (r.bounds 24 (by decide) 6).2.1
  have bl247 := (r.bounds 24 (by decide) 7).2.1
  have bh245 := (r.bounds 24 (by decide) 5).2.2
  have high246 : H 24 6=(A 24 6+H 24 5)/10 :=
    r.high 24 (by decide) 6 (by decide) (by decide)
  have h246 : H 24 6=1 := by omega
  have low246 : L 24 6=(A 24 7+L 24 7)/10 :=
    r.low 24 (by decide) 6 (by decide) (by decide)
  have even246 : A 25 6=(A 24 6+L 24 6)%10+(A 24 7+H 24 6)%10 :=
    r.even 24 (by decide) (by decide) 6 (by decide) (by decide)
  have rem246 : (17+L 24 6)%10=7+L 24 6 := by omega
  rw [a256,a246,h246,rem246] at even246
  have a247 : A 24 7=10 := by
    by_cases small247 : A 24 7<9
    · have lzero : L 24 6=0 := by omega
      have rem : (A 24 7+1)%10=A 24 7+1 := Nat.mod_eq_of_lt (by omega)
      rw [lzero,rem] at even246
      omega
    · by_cases nine : A 24 7=9
      · rw [nine] at even246
        omega
      · have large : 10≤A 24 7 := by omega
        have lone : L 24 6=1 := by omega
        have rem : (A 24 7+1)%10+10=A 24 7+1 := by omega
        omega
  have l246 : L 24 6=1 := by omega
  have a237 : A 23 7=15 := by omega
  have l237 : L 23 7=0 := by omega
  have a228 : A 22 8=18 := by omega
  have bl218 := (r.bounds 21 (by decide) 8).2.1
  have a218 : A 21 8=9 := by omega
  have l218 : L 21 8=0 := by omega
  have high218 : H 21 8=(A 21 8+H 21 7)/10 :=
    r.high 21 (by decide) 8 (by decide) (by decide)
  have h218 : H 21 8=0 := by
    simpa only [a218,h217] using high218
  have bl189 := (r.bounds 18 (by decide) 9).2.1
  have even189 : A 19 9=(A 18 9+L 18 9)%10+(A 18 10+H 18 9)%10 :=
    r.even 18 (by decide) (by decide) 9 (by decide) (by decide)
  have rem189 : (3+L 18 9)%10=3+L 18 9 := Nat.mod_eq_of_lt (by omega)
  have lower199 : 3≤A 19 9 := by
    rw [a189,p.high189,Nat.add_zero,rem189] at even189
    omega
  have low198 : L 19 8=(A 19 9+L 19 9)/10 :=
    r.low 19 (by decide) 8 (by decide) (by decide)
  have small199 : A 19 9+L 19 9≤9 := by omega
  have odd199 : A 20 9=(A 19 9+L 19 9)%10+(A 19 9+H 19 8)%10 :=
    r.odd 19 (by decide) (by decide) 9 (by decide) (by decide)
  have rem199l : (A 19 9+L 19 9)%10=A 19 9+L 19 9 :=
    Nat.mod_eq_of_lt (by omega)
  have rem199 : A 19 9%10=A 19 9 := Nat.mod_eq_of_lt (by omega)
  have linear209 : A 20 9=2*A 19 9+L 19 9 := by
    rw [h198,Nat.add_zero,rem199l,rem199] at odd199
    omega
  have low208 : L 20 8=(A 20 9+L 20 9)/10 :=
    r.low 20 (by decide) 8 (by decide) (by decide)
  have step20 : 9=(17+L 20 8)%10+(A 20 9+1)%10 := by
    simpa only [a218,a208,h208] using even208
  have middle := one_middle (A 19 9) (L 19 9) (A 20 9) (L 20 9) (L 20 8)
    lower199 small199 (r.bounds 19 (by decide) 9).2.1
    (r.bounds 20 (by decide) 9).2.1 bl208 linear209 low208 step20
  have step15 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+1)%10 := by
    simpa only [p.high1510] using extra.odd11 15 (by decide) (by decide)
  have low16 : L 16 10=(A 16 11+L 16 11)/10 := extra.low10 16 (by decide)
  have step16 : A 17 10=(4+L 16 10)%10+A 16 11%10 := by
    simpa only [p.coefficient1610,p.high1610,Nat.add_zero] using
      r.even 16 (by decide) (by decide) 10 (by decide) (by decide)
  have low17 : 1=(A 17 10+L 17 10)/10 := by
    simpa only [one] using r.low 17 (by decide) 9 (by decide) (by decide)
  have step17 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+1)%10 := by
    simpa only [p.high179] using
      r.odd 17 (by decide) (by decide) 10 (by decide) (by decide)
  have low18 : L 18 9=(A 18 10+L 18 10)/10 :=
    r.low 18 (by decide) 9 (by decide) (by decide)
  have step18 : 5=(3+L 18 9)%10+A 18 10%10 := by
    simpa only [middle.1,a189,p.high189,Nat.add_zero] using even189
  have initial : OneInitialRows A L :=
    one_initial (A 15 11) (L 15 11) (A 16 11) (L 16 11) (L 16 10)
      (A 17 10) (L 17 10) (A 18 10) (L 18 10) (L 18 9)
      p.lower1511 p.small1511 (r.bounds 15 (by decide) 11).2.1
      (r.bounds 16 (by decide) 11).2.1 (r.bounds 16 (by decide) 10).2.1
      (r.bounds 17 (by decide) 10).2.1 (r.bounds 18 (by decide) 10).2.1
      bl189 (r.bounds 16 (by decide) 11).1
      step15 low16 step16 low17 step17 low18 step18
  exact {
    original := p, third := third, early := early, sixth := sixth
    one_mode := one, right_bit := l284, initial := initial
    coefficient189 := a189, coefficient198 := a198, inlet198 := l198
    coefficient208 := a208, high198 := h198, high208 := h208
    coefficient199 := middle.1, inlet199 := middle.2.1
    coefficient209 := middle.2.2.1, inlet208 := middle.2.2.2
    coefficient218 := a218, inlet218 := l218, high217 := h217, high218 := h218
    coefficient227 := a227, inlet227 := l227, high227 := h227
    coefficient228 := a228, coefficient237 := a237, inlet237 := l237
    coefficient247 := a247, inlet246 := l246 }

structure RetainedThirteenLateProfile (A L H : Nat → Nat → Nat) : Prop where
  original : RetainedThirteenZeroLateProfile A L H
  one_late : A 14 11=13 → L 18 7=1 → L 18 8=0 → L 17 9=1 →
    ThirteenOneLateProfile A L H

/-- Keep the original physical caller and both complete M13 carry arms. -/
theorem first228_thirteen_late_profile
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+12≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d)))) :
    let A : Nat → Nat → Nat := fun i d =>
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))
    let L : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))
    let H : Nat → Nat → Nat := fun i d =>
      normalizeInlet rotation (Fields.high (edge228 Q) (t+i) (c-d))
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedThirteenLateProfile A L H := by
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
  have extra : Query22ShiftedTenthBoundary.Boundary A L H :=
    Query22ShiftedTenthBoundary.fields_eleventh_boundary
      E laws rotation t c (Nat.le_refl _) hc heven ho
  have old := first228_thirteen_zero_late Q hQ rotation t c hc heven ho values inlets
  have third := Query22ThirdLapPartialProfile.third_lap_partial_profile r.base values inlets
  have early := shifted_early_profile r values inlets
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    RetainedThirteenLateProfile A L H
  refine ⟨old.1, { original := old.2, one_late := ?_ }⟩
  intro thirteen first second one
  exact thirteen_one_late_core r extra third early
    (old.2.original.thirteen thirteen first second) one

#print axioms UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge.thirteen_one_late_core
#print axioms UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge.first228_thirteen_late_profile
end UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge
