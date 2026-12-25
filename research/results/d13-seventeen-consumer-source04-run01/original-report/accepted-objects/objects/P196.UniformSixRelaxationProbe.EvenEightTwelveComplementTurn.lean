import Lean
import P196.UniformSixRelaxationProbe.EvenEightTwelveLowZeroTurn
import P196.UniformSixRelaxationProbe.EvenEightTwelveComplementStencil

/-! Thin exclusion consumer of the public local complement stencil.
The original contradiction is imported from accepted Arithmetic03. A bounded
metadata resolver finds its unique exact module/user-name match during this
new compilation adds checked aliases of that theorem and its original premise
constructor. A public proposition view preserves the exact five shallow laws. -/
namespace UniformSixRelaxationProbe.EvenEightTwelveComplementTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open UniformSixRelaxationProbe.EvenEightTwelveComplementStencil

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- Resolve one imported theorem from the pinned source module.
Only the selected module's finite constant array is inspected. The new
declaration is a kernel-checked alias whose value is that constant. -/
open Lean Elab Command in
elab "bind_original_depth_impossible" : command => do
  let env ← getEnv
  let sourceModule : Name :=
    `P196.UniformSixRelaxationProbe.EvenEightTwelveLowZeroTurn
  let sourceUserName : Name :=
    `UniformSixRelaxationProbe.EvenEightTwelveLowZeroTurn.depth_impossible
  let aliasName : Name :=
    `UniformSixRelaxationProbe.EvenEightTwelveComplementTurn.importedOriginalDepthImpossible
  let some moduleIdx := env.getModuleIdx? sourceModule
    | throwError "required arithmetic module is not imported"
  let some moduleData := env.header.moduleData[moduleIdx.toNat]?
    | throwError "required arithmetic module data is absent"
  if moduleData.constants.size > 4096 then
    throwError "arithmetic module exceeds the 4096-constant metadata bound"
  let candidates := moduleData.constants.filter fun ci =>
    privateToUserName? ci.name == some sourceUserName
  let [info] := candidates.toList
    | throwError "expected one imported depth_impossible theorem; found {candidates.size}"
  unless env.getModuleIdxFor? info.name == some moduleIdx do
    throwError "matched declaration has the wrong original module"
  let .thmInfo original := info
    | throwError "matched declaration is not a theorem"
  if env.contains aliasName then
    throwError "the imported theorem alias already exists"
  if debug.skipKernelTC.get (← getOptions) then
    throwError "kernel checking must be enabled for the imported theorem alias"
  liftCoreM <| addDecl <| Declaration.thmDecl {
    name := aliasName
    levelParams := original.levelParams
    type := original.type
    value := mkConst original.name (original.levelParams.map Level.param)
  }
  logInfo m!"D13_IMPORTED_DEPTH module={sourceModule.toString} kernel={original.name.toString} alias={aliasName.toString}"
  logInfo m!"D13_IMPORTED_DEPTH_TYPE {original.type}"
  let constructorUserName : Name :=
    `UniformSixRelaxationProbe.EvenEightTwelveLowZeroTurn.Rules.mk
  let constructorAliasName : Name :=
    `UniformSixRelaxationProbe.EvenEightTwelveComplementTurn.importedRulesConstructor
  let constructorCandidates := moduleData.constants.filter fun ci =>
    privateToUserName? ci.name == some constructorUserName
  let [constructorInfo] := constructorCandidates.toList
    | throwError "expected one original Rules constructor"
  unless env.getModuleIdxFor? constructorInfo.name == some moduleIdx do
    throwError "Rules constructor has the wrong original module"
  let .ctorInfo originalConstructor := constructorInfo
    | throwError "matched Rules declaration is not a constructor"
  if env.contains constructorAliasName then
    throwError "the Rules constructor alias already exists"
  liftCoreM <| addDecl <| Declaration.defnDecl {
    name := constructorAliasName
    levelParams := originalConstructor.levelParams
    type := originalConstructor.type
    value := mkConst originalConstructor.name
      (originalConstructor.levelParams.map Level.param)
    hints := .abbrev
    safety := .safe
  }
  logInfo m!"D13_IMPORTED_RULES kernel={originalConstructor.name.toString} alias={constructorAliasName.toString}"

bind_original_depth_impossible

/-- Public view of the exact five shallow premises of the accepted theorem.
Only the proposition wrapper is exposed; its mathematical fields are unchanged. -/
structure ImportedRules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i≤8 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i≤8 → ∀ d, 1≤d → d≤4 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i≤8 → ∀ d, 1≤d → d≤4 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i≤8 → i%2=0 → ∀ d, 1≤d → d≤5 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i≤7 → i%2=1 → ∀ d, 1≤d → d≤5 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

/-- Apply the original accepted contradiction through its original constructor.
The constructor alias is a checked definition; the contradiction is not reproved. -/
theorem importedDepthImpossible
    (A L H : Nat → Nat → Nat) (r : ImportedRules A L H)
    (values : A 0 1=8 ∧ A 1 1=12 ∧ A 2 1=5 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0 ∧ A 7 1=7 ∧ A 8 1=15 ∧ A 9 1=5)
    (inlets : L 0 1=0 ∧ L 1 1=0 ∧ L 2 1=1 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0 ∧ L 7 1=1 ∧ L 8 1=0)
    (gap : (A 0 5=2 ∨ A 0 5=11) → A 1 5=11 → L 1 5=0 →
      A 2 5+8≤A 3 5) : False := by
  exact importedOriginalDepthImpossible A L H
    (@importedRulesConstructor A L H r.bounds r.low r.high r.even r.odd)
    values inlets gap

/-- The original contradiction is reused on complemented shared arrays.
Only this thin application depends on its imported private declaration name. -/
theorem complement_stencil_excluded
    (A L H : Nat → Nat → Nat) (r : DeepRules A L H)
    (values : A 0 1=10 ∧ A 1 1=6 ∧ A 2 1=13 ∧ A 3 1=9 ∧
      A 4 1=18 ∧ A 5 1=18 ∧ A 6 1=18 ∧ A 7 1=11 ∧ A 8 1=3 ∧ A 9 1=13)
    (inlets : L 0 1=1 ∧ L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=0 ∧
      L 4 1=1 ∧ L 5 1=1 ∧ L 6 1=1 ∧ L 7 1=0 ∧ L 8 1=1) : False := by
  have rb := complement_rules A L H r
  refine importedDepthImpossible
    (complementCoefficient A) (complementPort L) (complementPort H)
    ⟨rb.bounds,rb.low,rb.high,rb.even,rb.odd⟩ ?_ ?_ (depth_five_gap _ _ _ rb)
  · rcases values with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    exact ⟨congrArg (fun x : Nat => 18-x) h0,
      congrArg (fun x : Nat => 18-x) h1,
      congrArg (fun x : Nat => 18-x) h2,
      congrArg (fun x : Nat => 18-x) h3,
      congrArg (fun x : Nat => 18-x) h4,
      congrArg (fun x : Nat => 18-x) h5,
      congrArg (fun x : Nat => 18-x) h6,
      congrArg (fun x : Nat => 18-x) h7,
      congrArg (fun x : Nat => 18-x) h8,
      congrArg (fun x : Nat => 18-x) h9⟩
  · rcases inlets with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
    exact ⟨congrArg (fun x : Nat => 1-x) h0,
      congrArg (fun x : Nat => 1-x) h1,
      congrArg (fun x : Nat => 1-x) h2,
      congrArg (fun x : Nat => 1-x) h3,
      congrArg (fun x : Nat => 1-x) h4,
      congrArg (fun x : Nat => 1-x) h5,
      congrArg (fun x : Nat => 1-x) h6,
      congrArg (fun x : Nat => 1-x) h7,
      congrArg (fun x : Nat => 1-x) h8⟩

/-- Complementary ten-row exclusion on one actual field. Only source
times0..8 supply carry bounds; target9 may equal T, with its inlet free. -/
theorem no_even_ten_six_thirteen_nine_eighteen_eighteen_eighteen_eleven_three_thirteen {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+9≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+7≤c)
    (hz0 : Fields.column E t (c-1)=10)
    (hz1 : Fields.column E (t+1) (c-1)=6)
    (hz2 : Fields.column E (t+2) (c-1)=13)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=18)
    (hz5 : Fields.column E (t+5) (c-1)=18)
    (hz6 : Fields.column E (t+6) (c-1)=18)
    (hz7 : Fields.column E (t+7) (c-1)=11)
    (hz8 : Fields.column E (t+8) (c-1)=3)
    (hz9 : Fields.column E (t+9) (c-1)=13)
    (hlow0 : Fields.inlet E t (c-1)=1)
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0)
    (hlow3 : Fields.inlet E (t+3) (c-1)=0)
    (hlow4 : Fields.inlet E (t+4) (c-1)=1)
    (hlow5 : Fields.inlet E (t+5) (c-1)=1)
    (hlow6 : Fields.inlet E (t+6) (c-1)=1)
    (hlow7 : Fields.inlet E (t+7) (c-1)=0)
    (hlow8 : Fields.inlet E (t+8) (c-1)=1) : False := by
  exact complement_stencil_excluded
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (fields_deep_rules E h t c ht hc heven ho)
    ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,hz8,hz9⟩
    ⟨hlow0,hlow1,hlow2,hlow3,hlow4,hlow5,hlow6,hlow7,hlow8⟩

/-- The same finite exclusion for the original First228 stream. -/
theorem first228_no_even_ten_six_thirteen_nine_eighteen_eighteen_eighteen_eleven_three_thirteen
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+7≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=10)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=6)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=13)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=18)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=18)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=18)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=11)
    (hz8 : SpatialFourRigidity.column Q (t+8) (c-1)=3)
    (hz9 : SpatialFourRigidity.column Q (t+9) (c-1)=13)
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=1)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=1)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=0)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=1)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=1)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=1)
    (hlow7 : Fields.inlet (edge228 Q) (t+7) (c-1)=0)
    (hlow8 : Fields.inlet (edge228 Q) (t+8) (c-1)=1) : False := by
  exact no_even_ten_six_thirteen_nine_eighteen_eighteen_eighteen_eleven_three_thirteen
    (edge228 Q) (First228Fields.first228_column_laws Q h (t+9)) t c
    (Nat.le_refl _) hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6 hlow7 hlow8

#print axioms complement_stencil_excluded
#print axioms no_even_ten_six_thirteen_nine_eighteen_eighteen_eighteen_eleven_three_thirteen
#print axioms first228_no_even_ten_six_thirteen_nine_eighteen_eighteen_eighteen_eleven_three_thirteen
end UniformSixRelaxationProbe.EvenEightTwelveComplementTurn
