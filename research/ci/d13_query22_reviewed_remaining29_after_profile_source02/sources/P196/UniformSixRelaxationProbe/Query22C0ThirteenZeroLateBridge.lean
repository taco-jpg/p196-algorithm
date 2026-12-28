import P196.UniformSixRelaxationProbe.Query22C0ThirteenSuccessor
import P196.UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile
import P196.UniformSixRelaxationProbe.NinePairAdjacentBoundary

/-! Necessary late rows of the actual M13 zero-carry arm.
The complete M13 and shared late profiles are retained. The accepted
physical adjacent obstruction selects the seven late branch, while the
two middle alternatives remain correlated. No low row12 mode, selected
external model, depth12 update law or converse realization is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0ThirteenSuccessor
open Query22C0SeventeenOneLateTailProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem middle_cases
    (q j k u b v : Nat) (qbound : q≤12)
    (bitj : j≤1) (bitu : u≤1) (bitb : b≤1)
    (low19 : 1=(q+j)/10)
    (step19 : k=(q+j)%10+q%10)
    (low20 : b=(k+u)/10)
    (step20 : v=(16+b)%10+(k+1)%10) (upper : v≤7) :
    (q=9 ∧ j=1 ∧ k=9 ∧ b=u ∧ v=6+u) ∨
    (q=10 ∧ j=0 ∧ k=0 ∧ b=0 ∧ v=7) := by
  have lower : 9≤q := by omega
  have rem16 : (16+b)%10=6+b := by omega
  rw [rem16] at step20
  by_cases nine : q=9
  · have jone : j=1 := by omega
    have knine : k=9 := by simpa only [nine,jone] using step19
    have bu : b=u := by omega
    have vv : v=6+u := by
      rw [knine] at step20
      omega
    exact Or.inl ⟨nine,jone,knine,bu,vv⟩
  · have qlower : 10≤q := by omega
    have remqj : (q+j)%10+10=q+j := by omega
    have remq : q%10+10=q := by omega
    have linear : k+20=2*q+j := by omega
    have ksmall : k≤5 := by omega
    have bzero : b=0 := by omega
    have remk : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
    rw [remk,bzero] at step20
    have kzero : k=0 := by omega
    have qten : q=10 := by omega
    have jzero : j=0 := by omega
    have vseven : v=7 := by omega
    exact Or.inr ⟨qten,jzero,kzero,bzero,vseven⟩

def ZeroMiddleModes (A L : Nat → Nat → Nat) : Prop :=
  (A 19 9=9 ∧ L 19 9=1 ∧ A 20 9=9 ∧ L 20 9=1 ∧ L 20 8=1) ∨
  (A 19 9=10 ∧ L 19 9=0 ∧ A 20 9=0 ∧ L 20 8=0)

structure ThirteenZeroLateProfile (A L H : Nat → Nat → Nat) : Prop where
  original : ThirteenAnchors A L H
  zero_mode : L 17 9=0
  late : LateRowsProfile A L H
  seven : LateSevenRows A L
  middle : ZeroMiddleModes A L
  coefficient189 : A 18 9=2
  coefficient198 : A 19 8=7
  inlet198 : L 19 8=1
  coefficient208 : A 20 8=16
  high198 : H 19 8=0
  high208 : H 20 8=1
  high217 : H 21 7=0
  high218 : H 21 8=0

/-- The physical assumption is isolated as the exact accepted adjacent pattern.
All other premises are complete existing profiles on the same arrays. -/
theorem thirteen_zero_late_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (early : ShiftedEarlyProfile A L H)
    (p : ThirteenAnchors A L H) (zero : L 17 9=0)
    (no_adjacent : ¬(A 20 9=9 ∧ L 20 8=0 ∧ H 20 8=1 ∧
      L 21 8=0 ∧ H 21 8=0)) : ThirteenZeroLateProfile A L H := by
  have selected : A 18 9=2 ∧ A 19 8=7 ∧ L 19 8=1 ∧
      A 21 7=6 ∧ L 21 7=0 ∧ L 26 4=0 := by
    rcases p.modes with left | right
    · exact left.2
    · have contrary : L 17 9=1 := right.1
      omega
  rcases selected with ⟨a189,a198,l198,a217,l217,l264⟩
  have high198 : H 19 8=(A 19 8+H 19 7)/10 :=
    r.high 19 (by decide) 8 (by decide) (by decide)
  have h198 : H 19 8=0 := by
    simpa only [a198,early.high197] using high198
  have odd198 : A 20 8=(A 19 8+L 19 8)%10+(A 19 8+H 19 7)%10 :=
    r.odd 19 (by decide) (by decide) 8 (by decide) (by decide)
  have a208 : A 20 8=16 := by
    simpa only [a198,l198,early.high197] using odd198
  have bh207 := (r.bounds 20 (by decide) 7).2.2
  have high208 : H 20 8=(A 20 8+H 20 7)/10 :=
    r.high 20 (by decide) 8 (by decide) (by decide)
  have h208 : H 20 8=1 := by omega
  have bl208 := (r.bounds 20 (by decide) 8).2.1
  have even208 : A 21 8=(A 20 8+L 20 8)%10+(A 20 9+H 20 8)%10 :=
    r.even 20 (by decide) (by decide) 8 (by decide) (by decide)
  have rem208 : (16+L 20 8)%10=6+L 20 8 := by omega
  have form218 : A 21 8=6+L 20 8+(A 20 9+1)%10 := by
    simpa only [a208,h208,rem208] using even208
  have lower218 : 6≤A 21 8 := by omega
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
  have a227 : A 22 7=13 := by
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
  have linear237 : A 23 7+5=A 22 8 := by
    rw [a227,l227,h227] at even227
    omega
  have l236 : L 23 6=0 := by
    have same := third.left_seam.2.2
    omega
  have low236 : L 23 6=(A 23 7+L 23 7)/10 :=
    r.low 23 (by decide) 6 (by decide) (by decide)
  have upper218 : A 21 8≤7 := by omega
  have late : LateRowsProfile A L H :=
    late_rows_core r third early a217 l217 ⟨by omega,by omega⟩
  have high218 : H 21 8=(A 21 8+H 21 7)/10 :=
    r.high 21 (by decide) 8 (by decide) (by decide)
  have h218 : H 21 8=0 := by omega
  have bl189 := (r.bounds 18 (by decide) 9).2.1
  have even189 : A 19 9=(A 18 9+L 18 9)%10+(A 18 10+H 18 9)%10 :=
    r.even 18 (by decide) (by decide) 9 (by decide) (by decide)
  have rem189 : (2+L 18 9)%10=2+L 18 9 := Nat.mod_eq_of_lt (by omega)
  have qbound : A 19 9≤12 := by
    rw [a189,p.high189,Nat.add_zero,rem189] at even189
    omega
  have low198 : L 19 8=(A 19 9+L 19 9)/10 :=
    r.low 19 (by decide) 8 (by decide) (by decide)
  have low19 : 1=(A 19 9+L 19 9)/10 := by simpa only [l198] using low198
  have odd199 : A 20 9=(A 19 9+L 19 9)%10+(A 19 9+H 19 8)%10 :=
    r.odd 19 (by decide) (by decide) 9 (by decide) (by decide)
  have step19 : A 20 9=(A 19 9+L 19 9)%10+A 19 9%10 := by
    simpa only [h198,Nat.add_zero] using odd199
  have low208 : L 20 8=(A 20 9+L 20 9)/10 :=
    r.low 20 (by decide) 8 (by decide) (by decide)
  have step20 : A 21 8=(16+L 20 8)%10+(A 20 9+1)%10 := by
    simpa only [a208,h208] using even208
  have alternatives := middle_cases (A 19 9) (L 19 9) (A 20 9) (L 20 9)
    (L 20 8) (A 21 8) qbound (r.bounds 19 (by decide) 9).2.1
    (r.bounds 20 (by decide) 9).2.1 bl208 low19 step19 low208 step20 upper218
  have reduced : ZeroMiddleModes A L ∧ A 21 8=7 := by
    rcases alternatives with nine | ten
    · rcases nine with ⟨q,j,k,bu,v⟩
      have uone : L 20 9=1 := by
        by_cases one : L 20 9=1
        · exact one
        · have bit := (r.bounds 20 (by decide) 9).2.1
          have uzero : L 20 9=0 := by omega
          have bzero : L 20 8=0 := by omega
          exact False.elim (no_adjacent ⟨k,bzero,h208,late.inlet218,h218⟩)
      have bone : L 20 8=1 := by omega
      have seven : A 21 8=7 := by omega
      exact ⟨Or.inl ⟨q,j,k,uone,bone⟩,seven⟩
    · rcases ten with ⟨q,j,k,b,v⟩
      exact ⟨Or.inr ⟨q,j,k,b⟩,v⟩
  have seven : LateSevenRows A L := by
    rcases late.branches with six | seven
    · have contrary : A 21 8=6 := six.1
      have actual : A 21 8=7 := reduced.2
      omega
    · exact seven
  exact {
    original := p, zero_mode := zero, late := late, seven := seven
    middle := reduced.1, coefficient189 := a189, coefficient198 := a198
    inlet198 := l198, coefficient208 := a208, high198 := h198
    high208 := h208, high217 := h217, high218 := h218 }

structure RetainedThirteenZeroLateProfile (A L H : Nat → Nat → Nat) : Prop where
  original : RetainedThirteenProfile A L H
  zero_late : A 14 11=13 → L 18 7=1 → L 18 8=0 → L 17 9=0 →
    ThirteenZeroLateProfile A L H

theorem observed_thirteen_zero_late {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L)
    (no_adjacent : ¬(A 20 9=9 ∧ L 20 8=0 ∧ H 20 8=1 ∧
      L 21 8=0 ∧ H 21 8=0)) :
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedThirteenZeroLateProfile A L H := by
  have old := observed_thirteen_profile r extra values inlets
  refine ⟨old.1, { original := old.2, zero_late := ?_ }⟩
  intro thirteen one second zero
  exact thirteen_zero_late_core r
    (Query22ThirdLapPartialProfile.third_lap_partial_profile r.base values inlets)
    (shifted_early_profile r values inlets)
    (old.2.thirteen thirteen one second) zero no_adjacent

theorem first228_thirteen_zero_late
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
      RetainedThirteenZeroLateProfile A L H := by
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
  have no_adjacent : ¬(A 20 9=9 ∧ L 20 8=0 ∧ H 20 8=1 ∧
      L 21 8=0 ∧ H 21 8=0) := by
    rintro ⟨a0,l0,h0,l1,h1⟩
    have margin : origin (t+20)≤c-9 := by
      have bound := ho (t+20) (by omega) (by omega)
      omega
    have nextColumn : c-9+1=c-8 := by
      have bound := ho (t+20) (by omega) (by omega)
      omega
    apply NinePairAdjacentBoundary.first228_no_normalized_adjacent_ports
      Q hQ rotation (t+20) (c-9) (by omega) margin (by omega)
    · exact a0
    · simpa only [L,nextColumn] using l0
    · simpa only [H,nextColumn] using h0
    · simpa only [L,nextColumn,Nat.add_assoc] using l1
    · simpa only [H,nextColumn,Nat.add_assoc] using h1
  exact observed_thirteen_zero_late r extra values inlets no_adjacent

#print axioms UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge.thirteen_zero_late_core
#print axioms UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge.observed_thirteen_zero_late
#print axioms UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge.first228_thirteen_zero_late
end UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge
