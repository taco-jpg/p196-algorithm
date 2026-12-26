import P196.UniformSixRelaxationProbe.FiniteInheritedEightAdmission

/-! Corrected literal classification of the thirty non-pilot original Query12
successor proposals. Four literal observations are admitted and eighteen
literal observations are rejected by the same inherited-eight predicate.
The original negative-only source and its failed native receipt are preserved.
These are exact literal propositions only: parentState/incoming bindings,
retained-target membership and the full5580-target certificate remain separate.
No monitor or graph is evaluated while preparing this source. -/
namespace UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev EightState := FiniteInheritedEightAdmission.State
abbrev Observation := FiniteInheritedEightAdmission.Observation

/-- Reuse the existing checker instance body without importing its unaccepted graph closure. -/
local instance allowedDecidable (q : EightState) (x : Observation) :
    Decidable (FiniteInheritedEightAdmission.Allowed q x) := by
  unfold FiniteInheritedEightAdmission.Allowed
    FiniteInheritedEightAdmission.firstAllowed
    FiniteInheritedEightAdmission.secondAllowed
    FiniteInheritedEightAdmission.twelveAllowed
    FiniteInheritedEightAdmission.binaryAllowed
    FiniteInheritedEightAdmission.tripleAllowed
    FiniteInheritedEightAdmission.ninthAllowed
    FiniteInheritedEightAdmission.highAllowed
    FiniteThreeColumnCodec.packedMonitorOK
    FiniteSingletonPrefixCodec.monitorOK
    FiniteInheritedNinthMaskCodec.monitorOK
    FiniteInheritedNinthMaskCodec.terminal
    FiniteFourteenStateEightWordMonitor.packedMonitorOK
    FiniteFourteenStateEightWordMonitor.monitorOK
  infer_instance

def incoming041 : Observation where
  phase := ⟨1, by decide⟩
  value := fun d =>
    if d.val=0 then (⟨0, by decide⟩ : Fin 19)
    else if d.val=1 then (⟨2, by decide⟩ : Fin 19)
    else (⟨4, by decide⟩ : Fin 19)
  low := fun d =>
    if d.val=0 then (⟨0, by decide⟩ : Fin 2)
    else if d.val=1 then (⟨(0+0)/10, by decide⟩ : Fin 2)
    else (⟨(2+(0+0)/10)/10, by decide⟩ : Fin 2)

def incoming042 : Observation where
  phase := ⟨1, by decide⟩
  value := fun d =>
    if d.val=0 then (⟨1, by decide⟩ : Fin 19)
    else if d.val=1 then (⟨2, by decide⟩ : Fin 19)
    else (⟨4, by decide⟩ : Fin 19)
  low := fun d =>
    if d.val=0 then (⟨0, by decide⟩ : Fin 2)
    else if d.val=1 then (⟨(1+0)/10, by decide⟩ : Fin 2)
    else (⟨(2+(1+0)/10)/10, by decide⟩ : Fin 2)

def incoming043 : Observation where
  phase := ⟨1, by decide⟩
  value := fun d =>
    if d.val=0 then (⟨2, by decide⟩ : Fin 19)
    else if d.val=1 then (⟨2, by decide⟩ : Fin 19)
    else (⟨4, by decide⟩ : Fin 19)
  low := fun d =>
    if d.val=0 then (⟨1, by decide⟩ : Fin 2)
    else if d.val=1 then (⟨(2+1)/10, by decide⟩ : Fin 2)
    else (⟨(2+(2+1)/10)/10, by decide⟩ : Fin 2)

def incoming045 : Observation where
  phase := ⟨1, by decide⟩
  value := fun d =>
    if d.val=0 then (⟨4, by decide⟩ : Fin 19)
    else if d.val=1 then (⟨4, by decide⟩ : Fin 19)
    else (⟨4, by decide⟩ : Fin 19)
  low := fun d =>
    if d.val=0 then (⟨0, by decide⟩ : Fin 2)
    else if d.val=1 then (⟨(4+0)/10, by decide⟩ : Fin 2)
    else (⟨(4+(4+0)/10)/10, by decide⟩ : Fin 2)

def incoming046 : Observation where
  phase := ⟨1, by decide⟩
  value := fun d =>
    if d.val=0 then (⟨6, by decide⟩ : Fin 19)
    else if d.val=1 then (⟨4, by decide⟩ : Fin 19)
    else (⟨4, by decide⟩ : Fin 19)
  low := fun d =>
    if d.val=0 then (⟨1, by decide⟩ : Fin 2)
    else if d.val=1 then (⟨(6+1)/10, by decide⟩ : Fin 2)
    else (⟨(4+(6+1)/10)/10, by decide⟩ : Fin 2)

def incoming099 : Observation where
  phase := ⟨3, by decide⟩
  value := fun d =>
    if d.val=0 then (⟨6, by decide⟩ : Fin 19)
    else if d.val=1 then (⟨12, by decide⟩ : Fin 19)
    else (⟨16, by decide⟩ : Fin 19)
  low := fun d =>
    if d.val=0 then (⟨1, by decide⟩ : Fin 2)
    else if d.val=1 then (⟨(6+1)/10, by decide⟩ : Fin 2)
    else (⟨(12+(6+1)/10)/10, by decide⟩ : Fin 2)

def incoming100 : Observation where
  phase := ⟨3, by decide⟩
  value := fun d =>
    if d.val=0 then (⟨7, by decide⟩ : Fin 19)
    else if d.val=1 then (⟨4, by decide⟩ : Fin 19)
    else (⟨12, by decide⟩ : Fin 19)
  low := fun d =>
    if d.val=0 then (⟨1, by decide⟩ : Fin 2)
    else if d.val=1 then (⟨(7+1)/10, by decide⟩ : Fin 2)
    else (⟨(4+(7+1)/10)/10, by decide⟩ : Fin 2)

def incoming102 : Observation where
  phase := ⟨3, by decide⟩
  value := fun d =>
    if d.val=0 then (⟨7, by decide⟩ : Fin 19)
    else if d.val=1 then (⟨12, by decide⟩ : Fin 19)
    else (⟨16, by decide⟩ : Fin 19)
  low := fun d =>
    if d.val=0 then (⟨1, by decide⟩ : Fin 2)
    else if d.val=1 then (⟨(7+1)/10, by decide⟩ : Fin 2)
    else (⟨(12+(7+1)/10)/10, by decide⟩ : Fin 2)

def incoming103 : Observation where
  phase := ⟨3, by decide⟩
  value := fun d =>
    if d.val=0 then (⟨8, by decide⟩ : Fin 19)
    else if d.val=1 then (⟨4, by decide⟩ : Fin 19)
    else (⟨12, by decide⟩ : Fin 19)
  low := fun d =>
    if d.val=0 then (⟨1, by decide⟩ : Fin 2)
    else if d.val=1 then (⟨(8+1)/10, by decide⟩ : Fin 2)
    else (⟨(4+(8+1)/10)/10, by decide⟩ : Fin 2)

def incoming105 : Observation where
  phase := ⟨3, by decide⟩
  value := fun d =>
    if d.val=0 then (⟨9, by decide⟩ : Fin 19)
    else if d.val=1 then (⟨12, by decide⟩ : Fin 19)
    else (⟨16, by decide⟩ : Fin 19)
  low := fun d =>
    if d.val=0 then (⟨0, by decide⟩ : Fin 2)
    else if d.val=1 then (⟨(9+0)/10, by decide⟩ : Fin 2)
    else (⟨(12+(9+0)/10)/10, by decide⟩ : Fin 2)

def incoming122 : Observation where
  phase := ⟨4, by decide⟩
  value := fun d =>
    if d.val=0 then (⟨12, by decide⟩ : Fin 19)
    else if d.val=1 then (⟨9, by decide⟩ : Fin 19)
    else (⟨5, by decide⟩ : Fin 19)
  low := fun d =>
    if d.val=0 then (⟨1, by decide⟩ : Fin 2)
    else if d.val=1 then (⟨(12+1)/10, by decide⟩ : Fin 2)
    else (⟨(9+(12+1)/10)/10, by decide⟩ : Fin 2)

/-- Original proposals: 1443/1443->2117, 1519/1519->2117. -/
def case000State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨0, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨5, by decide⟩
  triple := ⟨1, by decide⟩
  ninth := ⟨16, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case000_allowed :
    FiniteInheritedEightAdmission.Allowed case000State incoming041 := by
  decide

/-- Original proposals: 2293/2293->2475, 2294/2294->2478. -/
def case001State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨72, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨90, by decide⟩
  triple := ⟨0, by decide⟩
  ninth := ⟨16781312, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case001_allowed :
    FiniteInheritedEightAdmission.Allowed case001State incoming099 := by
  decide

/-- Original proposals: 2293/2293->2476, 2294/2294->2479. -/
def case002State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨72, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨90, by decide⟩
  triple := ⟨0, by decide⟩
  ninth := ⟨16781312, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case002_allowed :
    FiniteInheritedEightAdmission.Allowed case002State incoming102 := by
  decide

/-- Original proposals: 2293/2293->2477, 2294/2294->2480. -/
def case003State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨72, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨90, by decide⟩
  triple := ⟨0, by decide⟩
  ninth := ⟨16781312, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case003_allowed :
    FiniteInheritedEightAdmission.Allowed case003State incoming105 := by
  decide

/-- Original proposals: 2912/1302->1920. -/
def case004State : EightState where
  first := ⟨7, by decide⟩
  second := ⟨0, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨0, by decide⟩
  triple := ⟨1, by decide⟩
  ninth := ⟨0, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case004_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case004State incoming041 := by
  decide

/-- Original proposals: 2912/1302->1921. -/
def case005State : EightState where
  first := ⟨7, by decide⟩
  second := ⟨0, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨0, by decide⟩
  triple := ⟨1, by decide⟩
  ninth := ⟨0, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case005_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case005State incoming042 := by
  decide

/-- Original proposals: 2912/1302->1922. -/
def case006State : EightState where
  first := ⟨7, by decide⟩
  second := ⟨0, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨0, by decide⟩
  triple := ⟨1, by decide⟩
  ninth := ⟨0, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case006_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case006State incoming043 := by
  decide

/-- Original proposals: 2914/2379->2738. -/
def case007State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨71, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨81, by decide⟩
  triple := ⟨5, by decide⟩
  ninth := ⟨16777216, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case007_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case007State incoming100 := by
  decide

/-- Original proposals: 2914/2379->2739. -/
def case008State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨71, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨81, by decide⟩
  triple := ⟨5, by decide⟩
  ninth := ⟨16777216, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case008_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case008State incoming103 := by
  decide

/-- Original proposals: 2920/1177->1957. -/
def case009State : EightState where
  first := ⟨1, by decide⟩
  second := ⟨0, by decide⟩
  twelve := ⟨11, by decide⟩
  binary := ⟨0, by decide⟩
  triple := ⟨0, by decide⟩
  ninth := ⟨0, by decide⟩
  high := ⟨1, by decide⟩
  fourteen := ⟨211, by decide⟩

theorem case009_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case009State incoming045 := by
  decide

/-- Original proposals: 2924/2379->2738. -/
def case010State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨71, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨88, by decide⟩
  triple := ⟨5, by decide⟩
  ninth := ⟨16777216, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case010_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case010State incoming100 := by
  decide

/-- Original proposals: 2924/2379->2739. -/
def case011State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨71, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨88, by decide⟩
  triple := ⟨5, by decide⟩
  ninth := ⟨16777216, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case011_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case011State incoming103 := by
  decide

/-- Original proposals: 2926/2379->2738, 2927/2409->2738. -/
def case012State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨64, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨88, by decide⟩
  triple := ⟨5, by decide⟩
  ninth := ⟨16777216, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case012_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case012State incoming100 := by
  decide

/-- Original proposals: 2926/2379->2739, 2927/2409->2739. -/
def case013State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨64, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨88, by decide⟩
  triple := ⟨5, by decide⟩
  ninth := ⟨16777216, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case013_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case013State incoming103 := by
  decide

/-- Original proposals: 2931/1177->1958. -/
def case014State : EightState where
  first := ⟨1, by decide⟩
  second := ⟨0, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨0, by decide⟩
  triple := ⟨64, by decide⟩
  ninth := ⟨0, by decide⟩
  high := ⟨1, by decide⟩
  fourteen := ⟨211, by decide⟩

theorem case014_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case014State incoming046 := by
  decide

/-- Original proposals: 2932/1177->1957. -/
def case015State : EightState where
  first := ⟨1, by decide⟩
  second := ⟨0, by decide⟩
  twelve := ⟨11, by decide⟩
  binary := ⟨0, by decide⟩
  triple := ⟨64, by decide⟩
  ninth := ⟨0, by decide⟩
  high := ⟨1, by decide⟩
  fourteen := ⟨211, by decide⟩

theorem case015_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case015State incoming045 := by
  decide

/-- Original proposals: 2932/1177->1958. -/
def case016State : EightState where
  first := ⟨1, by decide⟩
  second := ⟨0, by decide⟩
  twelve := ⟨11, by decide⟩
  binary := ⟨0, by decide⟩
  triple := ⟨64, by decide⟩
  ninth := ⟨0, by decide⟩
  high := ⟨1, by decide⟩
  fourteen := ⟨211, by decide⟩

theorem case016_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case016State incoming046 := by
  decide

/-- Original proposals: 2936/2379->2738. -/
def case017State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨71, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨88, by decide⟩
  triple := ⟨5, by decide⟩
  ninth := ⟨16777280, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case017_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case017State incoming100 := by
  decide

/-- Original proposals: 2936/2379->2739. -/
def case018State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨71, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨88, by decide⟩
  triple := ⟨5, by decide⟩
  ninth := ⟨16777280, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case018_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case018State incoming103 := by
  decide

/-- Original proposals: 2938/2379->2738, 2939/2409->2738. -/
def case019State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨64, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨88, by decide⟩
  triple := ⟨5, by decide⟩
  ninth := ⟨16777280, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case019_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case019State incoming100 := by
  decide

/-- Original proposals: 2938/2379->2739, 2939/2409->2739. -/
def case020State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨64, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨88, by decide⟩
  triple := ⟨5, by decide⟩
  ninth := ⟨16777280, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case020_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case020State incoming103 := by
  decide

/-- Original proposals: 2941/2737->1. -/
def case021State : EightState where
  first := ⟨0, by decide⟩
  second := ⟨0, by decide⟩
  twelve := ⟨0, by decide⟩
  binary := ⟨0, by decide⟩
  triple := ⟨0, by decide⟩
  ninth := ⟨256, by decide⟩
  high := ⟨0, by decide⟩
  fourteen := ⟨0, by decide⟩

theorem case021_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed case021State incoming122 := by
  decide

#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case000_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case001_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case002_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case003_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case004_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case005_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case006_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case007_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case008_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case009_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case010_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case011_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case012_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case013_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case014_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case015_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case016_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case017_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case018_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case019_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case020_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification.case021_not_allowed
end UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification
