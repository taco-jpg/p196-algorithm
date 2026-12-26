import P196.UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.Definitions
import P196.UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotMonitorClassification

/-! Exact classification attachments: eight positive and twenty-two negative.
Original parent/target IDs and full simultaneous state bindings remain.
No physical exclusion, retained membership or full successor coverage follows.
The old negative-only source and original failed evidence are preserved. -/
namespace UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem parent1443_binding :
    OriginalSeedQuery12Tuple.parentState (⟨1443, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case000State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨1443, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case000State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent1519_binding :
    OriginalSeedQuery12Tuple.parentState (⟨1519, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case000State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨1519, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case000State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2293_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2293, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case001State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2293, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case001State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2294_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2294, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case001State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2294, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case001State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2912_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2912, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case004State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2912, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case004State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2914_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2914, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case007State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2914, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case007State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2920_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2920, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case009State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2920, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case009State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2924_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2924, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case010State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2924, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case010State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2926_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2926, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case012State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2926, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case012State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2927_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2927, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case012State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2927, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case012State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2931_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2931, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case014State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2931, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case014State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2932_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2932, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case015State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2932, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case015State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2936_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2936, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case017State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2936, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case017State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2938_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2938, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case019State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2938, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case019State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2939_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2939, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case019State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2939, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case019State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem parent2941_binding :
    OriginalSeedQuery12Tuple.parentState (⟨2941, by decide⟩ : SavedQuery13ProductCoverage.ParentId) =
      NonpilotMonitorClassification.case021State := by
  have h : FiniteInheritedEightEncoding.encode
      (OriginalSeedQuery12Tuple.parentState (⟨2941, by decide⟩ : SavedQuery13ProductCoverage.ParentId)) =
      FiniteInheritedEightEncoding.encode NonpilotMonitorClassification.case021State := by
    decide +kernel
  have hd := congrArg FiniteInheritedEightEncoding.decode h
  simpa only [FiniteInheritedEightEncoding.decode_encode] using hd

private theorem base041_binding :
    SavedQuery13ProductCoverage.observe ⟨41, by decide⟩ =
      NonpilotMonitorClassification.incoming041 := by
  rfl

private theorem base042_binding :
    SavedQuery13ProductCoverage.observe ⟨42, by decide⟩ =
      NonpilotMonitorClassification.incoming042 := by
  rfl

private theorem base043_binding :
    SavedQuery13ProductCoverage.observe ⟨43, by decide⟩ =
      NonpilotMonitorClassification.incoming043 := by
  rfl

private theorem base045_binding :
    SavedQuery13ProductCoverage.observe ⟨45, by decide⟩ =
      NonpilotMonitorClassification.incoming045 := by
  rfl

private theorem base046_binding :
    SavedQuery13ProductCoverage.observe ⟨46, by decide⟩ =
      NonpilotMonitorClassification.incoming046 := by
  rfl

private theorem base099_binding :
    SavedQuery13ProductCoverage.observe ⟨99, by decide⟩ =
      NonpilotMonitorClassification.incoming099 := by
  rfl

private theorem base100_binding :
    SavedQuery13ProductCoverage.observe ⟨100, by decide⟩ =
      NonpilotMonitorClassification.incoming100 := by
  rfl

private theorem base102_binding :
    SavedQuery13ProductCoverage.observe ⟨102, by decide⟩ =
      NonpilotMonitorClassification.incoming102 := by
  rfl

private theorem base103_binding :
    SavedQuery13ProductCoverage.observe ⟨103, by decide⟩ =
      NonpilotMonitorClassification.incoming103 := by
  rfl

private theorem base105_binding :
    SavedQuery13ProductCoverage.observe ⟨105, by decide⟩ =
      NonpilotMonitorClassification.incoming105 := by
  rfl

private theorem base122_binding :
    SavedQuery13ProductCoverage.observe ⟨122, by decide⟩ =
      NonpilotMonitorClassification.incoming122 := by
  rfl

private theorem target2117_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2117, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming041 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨2117, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨41, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base041_binding

private theorem target2475_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2475, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming099 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨2475, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨99, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base099_binding

private theorem target2478_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2478, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming099 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨2478, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨99, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base099_binding

private theorem target2476_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2476, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming102 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨2476, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨102, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base102_binding

private theorem target2479_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2479, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming102 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨2479, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨102, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base102_binding

private theorem target2477_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2477, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming105 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨2477, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨105, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base105_binding

private theorem target2480_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2480, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming105 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨2480, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨105, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base105_binding

private theorem target1920_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1920, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming041 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨1920, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨41, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base041_binding

private theorem target1921_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1921, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming042 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨1921, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨42, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base042_binding

private theorem target1922_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1922, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming043 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨1922, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨43, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base043_binding

private theorem target2738_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2738, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming100 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨2738, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨100, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base100_binding

private theorem target2739_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2739, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming103 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨2739, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨103, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base103_binding

private theorem target1957_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1957, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming045 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨1957, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨45, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base045_binding

private theorem target1958_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1958, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming046 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨1958, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨46, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base046_binding

private theorem target1_binding :
    SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e) =
      NonpilotMonitorClassification.incoming122 := by
  have h : (SavedFourHistoryTables.D.seed
      (⟨1, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e =
      ⟨122, by decide⟩ := by
    decide +kernel
  rw [h]
  exact base122_binding

/-- Original proposal 1443/1443 -> 2117; incoming base 41. -/
theorem parent1443_target2117_allowed :
    FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨1443, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2117, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent1443_binding, target2117_binding]
  exact NonpilotMonitorClassification.case000_allowed

/-- Original proposal 1519/1519 -> 2117; incoming base 41. -/
theorem parent1519_target2117_allowed :
    FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨1519, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2117, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent1519_binding, target2117_binding]
  exact NonpilotMonitorClassification.case000_allowed

/-- Original proposal 2293/2293 -> 2475; incoming base 99. -/
theorem parent2293_target2475_allowed :
    FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2293, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2475, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2293_binding, target2475_binding]
  exact NonpilotMonitorClassification.case001_allowed

/-- Original proposal 2294/2294 -> 2478; incoming base 99. -/
theorem parent2294_target2478_allowed :
    FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2294, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2478, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2294_binding, target2478_binding]
  exact NonpilotMonitorClassification.case001_allowed

/-- Original proposal 2293/2293 -> 2476; incoming base 102. -/
theorem parent2293_target2476_allowed :
    FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2293, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2476, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2293_binding, target2476_binding]
  exact NonpilotMonitorClassification.case002_allowed

/-- Original proposal 2294/2294 -> 2479; incoming base 102. -/
theorem parent2294_target2479_allowed :
    FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2294, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2479, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2294_binding, target2479_binding]
  exact NonpilotMonitorClassification.case002_allowed

/-- Original proposal 2293/2293 -> 2477; incoming base 105. -/
theorem parent2293_target2477_allowed :
    FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2293, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2477, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2293_binding, target2477_binding]
  exact NonpilotMonitorClassification.case003_allowed

/-- Original proposal 2294/2294 -> 2480; incoming base 105. -/
theorem parent2294_target2480_allowed :
    FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2294, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2480, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2294_binding, target2480_binding]
  exact NonpilotMonitorClassification.case003_allowed

/-- Original proposal 2912/1302 -> 1920; incoming base 41. -/
theorem parent2912_target1920_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2912, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1920, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2912_binding, target1920_binding]
  exact NonpilotMonitorClassification.case004_not_allowed

/-- Original proposal 2912/1302 -> 1921; incoming base 42. -/
theorem parent2912_target1921_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2912, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1921, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2912_binding, target1921_binding]
  exact NonpilotMonitorClassification.case005_not_allowed

/-- Original proposal 2912/1302 -> 1922; incoming base 43. -/
theorem parent2912_target1922_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2912, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1922, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2912_binding, target1922_binding]
  exact NonpilotMonitorClassification.case006_not_allowed

/-- Original proposal 2914/2379 -> 2738; incoming base 100. -/
theorem parent2914_target2738_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2914, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2738, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2914_binding, target2738_binding]
  exact NonpilotMonitorClassification.case007_not_allowed

/-- Original proposal 2914/2379 -> 2739; incoming base 103. -/
theorem parent2914_target2739_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2914, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2739, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2914_binding, target2739_binding]
  exact NonpilotMonitorClassification.case008_not_allowed

/-- Original proposal 2920/1177 -> 1957; incoming base 45. -/
theorem parent2920_target1957_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2920, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1957, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2920_binding, target1957_binding]
  exact NonpilotMonitorClassification.case009_not_allowed

/-- Original proposal 2924/2379 -> 2738; incoming base 100. -/
theorem parent2924_target2738_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2924, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2738, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2924_binding, target2738_binding]
  exact NonpilotMonitorClassification.case010_not_allowed

/-- Original proposal 2924/2379 -> 2739; incoming base 103. -/
theorem parent2924_target2739_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2924, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2739, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2924_binding, target2739_binding]
  exact NonpilotMonitorClassification.case011_not_allowed

/-- Original proposal 2926/2379 -> 2738; incoming base 100. -/
theorem parent2926_target2738_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2926, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2738, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2926_binding, target2738_binding]
  exact NonpilotMonitorClassification.case012_not_allowed

/-- Original proposal 2927/2409 -> 2738; incoming base 100. -/
theorem parent2927_target2738_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2927, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2738, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2927_binding, target2738_binding]
  exact NonpilotMonitorClassification.case012_not_allowed

/-- Original proposal 2926/2379 -> 2739; incoming base 103. -/
theorem parent2926_target2739_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2926, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2739, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2926_binding, target2739_binding]
  exact NonpilotMonitorClassification.case013_not_allowed

/-- Original proposal 2927/2409 -> 2739; incoming base 103. -/
theorem parent2927_target2739_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2927, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2739, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2927_binding, target2739_binding]
  exact NonpilotMonitorClassification.case013_not_allowed

/-- Original proposal 2931/1177 -> 1958; incoming base 46. -/
theorem parent2931_target1958_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2931, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1958, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2931_binding, target1958_binding]
  exact NonpilotMonitorClassification.case014_not_allowed

/-- Original proposal 2932/1177 -> 1957; incoming base 45. -/
theorem parent2932_target1957_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2932, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1957, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2932_binding, target1957_binding]
  exact NonpilotMonitorClassification.case015_not_allowed

/-- Original proposal 2932/1177 -> 1958; incoming base 46. -/
theorem parent2932_target1958_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2932, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1958, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2932_binding, target1958_binding]
  exact NonpilotMonitorClassification.case016_not_allowed

/-- Original proposal 2936/2379 -> 2738; incoming base 100. -/
theorem parent2936_target2738_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2936, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2738, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2936_binding, target2738_binding]
  exact NonpilotMonitorClassification.case017_not_allowed

/-- Original proposal 2936/2379 -> 2739; incoming base 103. -/
theorem parent2936_target2739_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2936, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2739, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2936_binding, target2739_binding]
  exact NonpilotMonitorClassification.case018_not_allowed

/-- Original proposal 2938/2379 -> 2738; incoming base 100. -/
theorem parent2938_target2738_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2938, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2738, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2938_binding, target2738_binding]
  exact NonpilotMonitorClassification.case019_not_allowed

/-- Original proposal 2939/2409 -> 2738; incoming base 100. -/
theorem parent2939_target2738_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2939, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2738, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2939_binding, target2738_binding]
  exact NonpilotMonitorClassification.case019_not_allowed

/-- Original proposal 2938/2379 -> 2739; incoming base 103. -/
theorem parent2938_target2739_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2938, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2739, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2938_binding, target2739_binding]
  exact NonpilotMonitorClassification.case020_not_allowed

/-- Original proposal 2939/2409 -> 2739; incoming base 103. -/
theorem parent2939_target2739_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2939, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨2739, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2939_binding, target2739_binding]
  exact NonpilotMonitorClassification.case020_not_allowed

/-- Original proposal 2941/2737 -> 1; incoming base 122. -/
theorem parent2941_target1_not_allowed :
    ¬FiniteInheritedEightAdmission.Allowed
      (OriginalSeedQuery12Tuple.parentState (⟨2941, by decide⟩ : SavedQuery13ProductCoverage.ParentId))
      (SavedQuery13ProductCoverage.observe
      ((SavedFourHistoryTables.D.seed (⟨1, by decide⟩ : OriginalSeedQuery12History.OriginalId)).word.e)) := by
  rw [parent2941_binding, target1_binding]
  exact NonpilotMonitorClassification.case021_not_allowed

#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent1443_target2117_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent1519_target2117_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2293_target2475_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2294_target2478_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2293_target2476_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2294_target2479_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2293_target2477_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2294_target2480_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2912_target1920_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2912_target1921_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2912_target1922_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2914_target2738_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2914_target2739_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2920_target1957_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2924_target2738_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2924_target2739_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2926_target2738_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2927_target2738_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2926_target2739_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2927_target2739_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2931_target1958_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2932_target1957_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2932_target1958_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2936_target2738_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2936_target2739_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2938_target2738_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2939_target2738_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2938_target2739_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2939_target2739_not_allowed
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings.parent2941_target1_not_allowed
end UniformSixRelaxationProbe.Query12ParentSuccessor.NonpilotClassificationBindings
