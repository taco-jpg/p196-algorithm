import P196.UniformSixRelaxationProbe.Query22C0FourteenNinthTail
import P196.UniformSixRelaxationProbe.Query22PartialProfileTerminalSixthPorts

/-! The selected M14 ninth tail reaches the shared third-lap terminal
sixth ports. The complete earlier profile, including both eighth-depth
alternatives and its unselected inlet, remains attached. -/
namespace UniformSixRelaxationProbe.Query22C0FourteenTerminalPorts
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree FiniteNormalizedFieldReadouts
open Query22ThirdObservedLapTenthRules Query22C0FourteenNinthTail
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure FourteenTerminalProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenNinthTailProfile A L H
  terminal : Query22PartialProfileTerminalSixthPorts.TerminalPorts A L H
  high286 : H 28 6=0
  high287 : H 28 7=1
  inlet287 : L 28 7=1
  coefficient288 : A 28 8=18
  high277 : H 27 7=0
  coefficient278 : A 27 8=9
  inlet278 : L 27 8=0
  high278 : H 27 8=0

theorem fourteen_terminal_ports_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenNinthTailProfile A L H) :
    FourteenTerminalProfile A L H := by
  have b285 := (r.bounds 28 (by decide) 5).2.2
  have b287 := (r.bounds 28 (by decide) 7).2.1
  have b288 := (r.bounds 28 (by decide) 8).1
  have bl288 := (r.bounds 28 (by decide) 8).2.1
  have b276 := (r.bounds 27 (by decide) 6).2.2
  have b278 := (r.bounds 27 (by decide) 8).2.1
  have high286 : H 28 6=(A 28 6+H 28 5)/10 :=
    r.high 28 (by decide) 6 (by decide) (by decide)
  have h286 : H 28 6=0 := by rw [p.coefficient286] at high286; omega
  have high287 : H 28 7=(A 28 7+H 28 6)/10 :=
    r.high 28 (by decide) 7 (by decide) (by decide)
  have h287 : H 28 7=1 := by rw [p.coefficient287,h286] at high287; omega
  have even287 : A 29 7=(A 28 7+L 28 7)%10+(A 28 8+H 28 7)%10 :=
    r.even 28 (by decide) (by decide) 7 (by decide) (by decide)
  have low287 : L 28 7=(A 28 8+L 28 8)/10 :=
    r.low 28 (by decide) 7 (by decide) (by decide)
  have firstRem : (11+L 28 7)%10=1+L 28 7 := by omega
  have step : A 29 7=1+L 28 7+(A 28 8+1)%10 := by
    simpa only [p.coefficient287,h287,firstRem] using even287
  have nextRem : (A 28 8+1)%10<10 := Nat.mod_lt _ (by decide)
  have bound : A 29 7≤11 := by omega
  have terminal :=
    Query22PartialProfileTerminalSixthPorts.partial_profile_terminal_sixth_ports
      r p.original.original.original.original.original.third bound
  have a297 : A 29 7=11 := terminal.coefficient297
  have l287 : L 28 7=1 := by omega
  have a288 : A 28 8=18 := by omega
  have high277 : H 27 7=(A 27 7+H 27 6)/10 :=
    r.high 27 (by decide) 7 (by decide) (by decide)
  have h277 : H 27 7=0 := by rw [p.coefficient277] at high277; omega
  have low277 : L 27 7=(A 27 8+L 27 8)/10 :=
    r.low 27 (by decide) 7 (by decide) (by decide)
  have small : A 27 8+L 27 8<10 := by
    rw [p.inlet277] at low277
    omega
  have odd278 : A 28 8=(A 27 8+L 27 8)%10+(A 27 8+H 27 7)%10 :=
    r.odd 27 (by decide) (by decide) 8 (by decide) (by decide)
  have modLeft : (A 27 8+L 27 8)%10=A 27 8+L 27 8 :=
    Nat.mod_eq_of_lt small
  have modRight : A 27 8%10=A 27 8 :=
    Nat.mod_eq_of_lt (by omega)
  have sum : 18=2*A 27 8+L 27 8 := by
    have eq : 18=(A 27 8+L 27 8)+A 27 8 := by
      simpa only [a288,h277,Nat.add_zero,modLeft,modRight] using odd278
    omega
  have a278 : A 27 8=9 := by omega
  have l278 : L 27 8=0 := by omega
  have high278 : H 27 8=(A 27 8+H 27 7)/10 :=
    r.high 27 (by decide) 8 (by decide) (by decide)
  have h278 : H 27 8=0 := by rw [a278,h277] at high278; omega
  exact ⟨p,terminal,h286,h287,l287,a288,h277,a278,l278,h278⟩

theorem first228_m14_terminal_ports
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
      FourteenTerminalProfile A L H := by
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
  have profiles := first228_m14_ninth_tail
    Q hQ rotation t c hc heven ho values inlets low one fourteen
  change Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
    Query22C0LowModeResidueProfile.RetainedLowModeResidueProfile A L H ∧
    FourteenTerminalProfile A L H
  exact ⟨profiles.1,profiles.2.1,fourteen_terminal_ports_core r profiles.2.2⟩

#print axioms UniformSixRelaxationProbe.Query22C0FourteenTerminalPorts.fourteen_terminal_ports_core
#print axioms UniformSixRelaxationProbe.Query22C0FourteenTerminalPorts.first228_m14_terminal_ports
end UniformSixRelaxationProbe.Query22C0FourteenTerminalPorts
