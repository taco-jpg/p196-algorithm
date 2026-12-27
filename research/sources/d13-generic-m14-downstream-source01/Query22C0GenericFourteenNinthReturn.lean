import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTerminalPorts
import P196.UniformSixRelaxationProbe.Query22NinthReturnArithmetic

/-! Generic M14 downstream transport from the preserved numerical source.
Only ancestry and namespace bindings change. All actual recurrence calculations
are recorded as exact reused proof regions; no row12 low-inlet is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0GenericFourteenTerminalPorts
open Query22NinthReturnArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure TwelveReturnPorts (A L H : Nat → Nat → Nat) : Prop where
  coefficient279 : A 27 9=6
  inlet279 : L 27 9=0
  inlet268 : L 26 8=1
  coefficient269 : A 26 9=16
  inlet269 : L 26 9=0
  coefficient2610 : A 26 10=9
  inlet2610 : L 26 10=0
  high2610 : H 26 10=1
  inlet298 : L 29 8=1
  coefficient308 : A 30 8=6
  inlet307 : L 30 7=0
  coefficient317 : A 31 7=9
  inlet317 : L 31 7=1

structure FourteenNinthReturnProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenTerminalProfile A L H
  high267 : H 26 7=0
  high268 : H 26 8=L 26 7
  coefficient269 : A 26 9=7+9*L 26 8
  high269 : H 26 9=L 26 8
  high257 : H 25 7=1
  high258 : H 25 8=1
  step259 : A 25 9+10*L 26 7=13+4*L 26 8
  inlet259 : L 25 9=L 26 8
  lower279 : 6≤A 27 9
  small279 : A 27 9+L 27 9≤9
  step279 : A 28 9=2*A 27 9+L 27 9
  high288 : H 28 8=1
  inlet288 : L 28 8=1
  same298 : A 29 8=A 28 9
  high297 : H 29 7=1
  high307 : H 30 7=0
  step298 : A 30 8+19=2*A 29 8+L 29 8
  lower317 : 10≤A 31 7+L 31 7
  cases : EighthFunnelCases A L
  twelve_ports : A 29 8=12 → TwelveReturnPorts A L H

theorem fourteen_ninth_return_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenTerminalProfile A L H) :
    FourteenNinthReturnProfile A L H := by
  have n := p.original
  have bg := (r.bounds 26 (by decide) 7).2.1
  have bk := (r.bounds 26 (by decide) 8).2.1
  have bq := (r.bounds 26 (by decide) 9).1
  have be := (r.bounds 26 (by decide) 9).2.1
  have bx := (r.bounds 25 (by decide) 9).1
  have bj := (r.bounds 25 (by decide) 9).2.1
  have bh266 := (r.bounds 26 (by decide) 6).2.2
  have bh256 := (r.bounds 25 (by decide) 6).2.2
  have bl279 := (r.bounds 27 (by decide) 9).2.1
  have ba289 := (r.bounds 28 (by decide) 9).1
  have bl289 := (r.bounds 28 (by decide) 9).2.1
  have bx298 := (r.bounds 29 (by decide) 8).1
  have be298 := (r.bounds 29 (by decide) 8).2.1
  have bd307 := (r.bounds 30 (by decide) 7).2.1
  have bf317 := (r.bounds 31 (by decide) 7).2.1
  have bl308 := (r.bounds 30 (by decide) 8).2.1
  have a268 : A 26 8=2+9*L 26 7 := by
    rcases n.eighth_modes with small | large
    · have a := small.2.2.1
      have g := small.2.2.2
      omega
    · have a := large.2.2.1
      have g := large.2.2.2
      omega
  have c25 : L 25 8+L 26 7=1 := by
    rcases n.eighth_modes with small | large
    · have e := small.2.1
      have g := small.2.2.2
      omega
    · have e := large.2.1
      have g := large.2.2.2
      omega
  have high267 : H 26 7=(A 26 7+H 26 6)/10 :=
    r.high 26 (by decide) 7 (by decide) (by decide)
  have h267 : H 26 7=0 := by rw [n.coefficient267] at high267; omega
  have high268 : H 26 8=(A 26 8+H 26 7)/10 :=
    r.high 26 (by decide) 8 (by decide) (by decide)
  have h268 : H 26 8=L 26 7 := by rw [a268,h267] at high268; omega
  have low268 : L 26 8=(A 26 9+L 26 9)/10 :=
    r.low 26 (by decide) 8 (by decide) (by decide)
  have even268 : A 27 8=(A 26 8+L 26 8)%10+(A 26 9+H 26 8)%10 :=
    r.even 26 (by decide) (by decide) 8 (by decide) (by decide)
  have a269 : A 26 9=7+9*L 26 8 :=
    row26_ninth (L 26 7) (L 26 8) (A 26 9) (L 26 9)
      bg bk bq be low268
      (by simpa only [p.coefficient278,a268,h268] using even268)
  have high269 : H 26 9=(A 26 9+H 26 8)/10 :=
    r.high 26 (by decide) 9 (by decide) (by decide)
  have h269 : H 26 9=L 26 8 := by rw [a269,h268] at high269; omega
  have high257 : H 25 7=(A 25 7+H 25 6)/10 :=
    r.high 25 (by decide) 7 (by decide) (by decide)
  have h257 : H 25 7=1 := by rw [n.coefficient257] at high257; omega
  have high258 : H 25 8=(A 25 8+H 25 7)/10 :=
    r.high 25 (by decide) 8 (by decide) (by decide)
  have h258 : H 25 8=1 := by
    rcases n.eighth_modes with small | large
    · have a := small.1
      rw [a,h257] at high258
      omega
    · have a := large.1
      rw [a,h257] at high258
      omega
  have low258 : L 25 8=(A 25 9+L 25 9)/10 :=
    r.low 25 (by decide) 8 (by decide) (by decide)
  have odd259 : A 26 9=(A 25 9+L 25 9)%10+(A 25 9+H 25 8)%10 :=
    r.odd 25 (by decide) (by decide) 9 (by decide) (by decide)
  have previous := row25_ninth
    (L 26 7) (L 26 8) (A 25 9) (L 25 9) (L 25 8)
    bg bk bx bj c25 low258
    (by simpa only [a269,h258] using odd259)
  have even269 : A 27 9=(A 26 9+L 26 9)%10+(A 26 10+H 26 9)%10 :=
    r.even 26 (by decide) (by decide) 9 (by decide) (by decide)
  have lower279 : 6≤A 27 9 := by
    have eq := even269
    rw [a269,h269] at eq
    have choices : L 26 8=0 ∨ L 26 8=1 := by omega
    rcases choices with zero | one <;> omega
  have low278 : L 27 8=(A 27 9+L 27 9)/10 :=
    r.low 27 (by decide) 8 (by decide) (by decide)
  have small279 : A 27 9+L 27 9≤9 := by
    rw [p.inlet278] at low278
    omega
  have odd279 : A 28 9=(A 27 9+L 27 9)%10+(A 27 9+H 27 8)%10 :=
    r.odd 27 (by decide) (by decide) 9 (by decide) (by decide)
  have rem279 : (A 27 9+L 27 9)%10=A 27 9+L 27 9 :=
    Nat.mod_eq_of_lt (by omega)
  have rem279a : A 27 9%10=A 27 9 := Nat.mod_eq_of_lt (by omega)
  have step279 : A 28 9=2*A 27 9+L 27 9 := by
    rw [p.high278,Nat.add_zero,rem279,rem279a] at odd279
    omega
  have lower289 : 12≤A 28 9 := by omega
  have high288 : H 28 8=(A 28 8+H 28 7)/10 :=
    r.high 28 (by decide) 8 (by decide) (by decide)
  have h288 : H 28 8=1 := by rw [p.coefficient288,p.high287] at high288; omega
  have low288 : L 28 8=(A 28 9+L 28 9)/10 :=
    r.low 28 (by decide) 8 (by decide) (by decide)
  have l288 : L 28 8=1 := by omega
  have even288 : A 29 8=(A 28 8+L 28 8)%10+(A 28 9+H 28 8)%10 :=
    r.even 28 (by decide) (by decide) 8 (by decide) (by decide)
  have same298 : A 29 8=A 28 9 := by
    rw [p.coefficient288,l288,h288] at even288
    omega
  have high297 : H 29 7=(A 29 7+H 29 6)/10 :=
    r.high 29 (by decide) 7 (by decide) (by decide)
  have h297 : H 29 7=1 := by
    rw [p.terminal.coefficient297,p.terminal.high296] at high297
    omega
  have low297 : L 29 7=(A 29 8+L 29 8)/10 :=
    r.low 29 (by decide) 7 (by decide) (by decide)
  have band298 : 1=(A 29 8+L 29 8)/10 := by
    simpa only [p.terminal.inlet297] using low297
  have odd298 : A 30 8=(A 29 8+L 29 8)%10+(A 29 8+H 29 7)%10 :=
    r.odd 29 (by decide) (by decide) 8 (by decide) (by decide)
  have high307 : H 30 7=(A 30 7+H 30 6)/10 :=
    r.high 30 (by decide) 7 (by decide) (by decide)
  have h307 : H 30 7=0 := by
    rw [p.terminal.coefficient307,p.terminal.high306] at high307
    omega
  have even307 : A 31 7=(A 30 7+L 30 7)%10+(A 30 8+H 30 7)%10 :=
    r.even 30 (by decide) (by decide) 7 (by decide) (by decide)
  have rem3 : (3+L 30 7)%10=3+L 30 7 := Nat.mod_eq_of_lt (by omega)
  have next307 : A 31 7=3+L 30 7+A 30 8%10 := by
    simpa only [p.terminal.coefficient307,h307,Nat.add_zero,rem3] using even307
  have low316 : L 31 6=(A 31 7+L 31 7)/10 :=
    r.low 31 (by decide) 6 (by decide) (by decide)
  have band317 : 1=(A 31 7+L 31 7)/10 := by
    simpa only [p.terminal.inlet316] using low316
  have lower317 : 10≤A 31 7+L 31 7 := by omega
  have result := eighth_funnel
    (A 29 8) (L 29 8) (L 30 7) (L 31 7) (A 30 8) (A 31 7)
    bx298 be298 bd307 bf317 band298
    (by simpa only [h297] using odd298) next307 band317
  have low307 : L 30 7=(A 30 8+L 30 8)/10 :=
    r.low 30 (by decide) 7 (by decide) (by decide)
  have low269 : L 26 9=(A 26 10+L 26 10)/10 :=
    r.low 26 (by decide) 9 (by decide) (by decide)
  have high2610 : H 26 10=(A 26 10+H 26 9)/10 :=
    r.high 26 (by decide) 10 (by decide) (by decide)
  have twelve : A 29 8=12 → TwelveReturnPorts A L H := by
    intro selected
    have a289 : A 28 9=12 := by omega
    have a279 : A 27 9=6 := by omega
    have l279 : L 27 9=0 := by omega
    have k1 : L 26 8=1 := by
      by_cases zero : L 26 8=0
      · have a7 : A 26 9=7 := by omega
        have eq := even269
        have rem7 : (7+L 26 9)%10=7+L 26 9 := Nat.mod_eq_of_lt (by omega)
        rw [a279,a7,h269,zero,Nat.add_zero,rem7] at eq
        omega
      · omega
    have a269sixteen : A 26 9=16 := by omega
    have eq := even269
    have rem16 : (16+L 26 9)%10=6+L 26 9 := by omega
    rw [a279,a269sixteen,h269,k1,rem16] at eq
    have l269 : L 26 9=0 := by omega
    have remNext : (A 26 10+1)%10=0 := by omega
    have small2610 : A 26 10+L 26 10≤9 := by
      rw [l269] at low269
      omega
    have a2610 : A 26 10=9 := by omega
    have l2610 : L 26 10=0 := by omega
    have h2610 : H 26 10=1 := by
      rw [a2610,h269,k1] at high2610
      omega
    have form : A 30 8+19=24+L 29 8 := by
      have exactStep := result.1
      rw [selected] at exactStep
      omega
    have small308 : A 30 8≤6 := by omega
    have l307 : L 30 7=0 := by omega
    have rem308 : A 30 8%10=A 30 8 := Nat.mod_eq_of_lt (by omega)
    have next := next307
    rw [l307,rem308] at next
    have a308 : A 30 8=6 := by omega
    have l298 : L 29 8=1 := by omega
    have a317 : A 31 7=9 := by omega
    have l317 : L 31 7=1 := by omega
    exact ⟨a279,l279,k1,a269sixteen,l269,a2610,l2610,h2610,
      l298,a308,l307,a317,l317⟩
  exact ⟨p,h267,h268,a269,h269,h257,h258,previous.1,previous.2,
    lower279,small279,step279,h288,l288,same298,h297,h307,
    result.1,lower317,result.2,twelve⟩

theorem generic_fourteen_ninth_return_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (p : Query22C0GenericFourteenMiddleSeam.RetainedFourteenMiddleProfile A L H) :
    FourteenNinthReturnProfile A L H := by
  have third := Query22C0GenericFourteenThirdLapProfile.fourteen_third_lap_core r p
  have backward := Query22C0GenericFourteenBackwardPorts.fourteen_backward_ports_core r third
  have first := Query22C0GenericFourteenFirstBitZero.fourteen_first_bit_zero_core r backward
  have temporal := Query22C0GenericFourteenTemporalSelection.fourteen_temporal_selection_core r first
  have ninth := Query22C0GenericFourteenNinthTail.fourteen_ninth_tail_core r temporal
  have terminal := Query22C0GenericFourteenTerminalPorts.fourteen_terminal_ports_core r ninth
  exact fourteen_ninth_return_core r terminal

theorem first228_one_first_fourteen_ninth_return
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+35 → origin u+13≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column (edge228 Q) (t+i) (c-d))))
    (inlets : Inlets
      (fun i d => normalizeInlet rotation (Fields.inlet (edge228 Q) (t+i) (c-d))))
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
      Query22C0OneOneSeamProjection.RetainedOneOneProfile A L H ∧
      FourteenNinthReturnProfile A L H := by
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
  have profiles := Query22C0GenericFourteenMiddleSeam.first228_one_first_fourteen_middle
    Q hQ rotation t c hc heven ho values inlets one fourteen
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    Query22C0OneOneSeamProjection.RetainedOneOneProfile A L H ∧
    FourteenNinthReturnProfile A L H
  exact ⟨profiles.1,profiles.2.1,generic_fourteen_ninth_return_core r profiles.2.2⟩

#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn.fourteen_ninth_return_core
#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn.generic_fourteen_ninth_return_core
#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn.first228_one_first_fourteen_ninth_return
end UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn
