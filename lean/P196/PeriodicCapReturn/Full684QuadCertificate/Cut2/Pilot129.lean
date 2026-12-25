import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadBindings
import P196.PeriodicCapReturn.Full684QuadCertificate.SparseCoverage

/-! SOURCE-ONLY replacement proof of the exact original row129 equation.
Original pilotRows, pilotCertificate, checker, witnesses, fuel and options
are unchanged. Only proven lookup equations and stock List.all composition
are used to factor reduction. No numerical leaf has run or passed. -/
namespace PeriodicCapReturn.Full684QuadCertificate.Cut2
open ReadData ReadBindings
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def pilotRows : Nat → Array SparseEntry
  | 129 => Phase129.entries
  | 130 => Phase130.entries
  | _ => #[]

def pilotCertificate : Certificate :=
  sparseCertificate pilotRows periodEntries

private def pilotEntryCheck (e : SparseEntry) : Bool :=
  nodeAtB pilotCertificate 2 129
    (PeriodicCapReturn.Full684QuadCertificate.SparseCoverage.unpackedCode e.code)

private theorem source_label (A : List Nat) :
    pilotCertificate.label 129 A =
      (if A.length=4 then sourceLabel (packedCode A) else none) := by
  simp only [pilotCertificate,sparseCertificate,pilotRows,sourceLabel_eq]

private theorem target_label (A : List Nat) :
    pilotCertificate.label 130 A =
      (if A.length=4 then targetLabel (packedCode A) else none) := by
  simp only [pilotCertificate,sparseCertificate,pilotRows,targetLabel_eq]

private theorem period_value (r : Nat) :
    pilotCertificate.period r=periodValue r := by
  simp only [pilotCertificate,sparseCertificate,periodValue_eq]

private theorem next_phase : (129+1)%228=130 := rfl

private theorem checked_source_leaf_000 :
    source_leaf_000.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_001 :
    source_leaf_001.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_002 :
    source_leaf_002.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_003 :
    source_leaf_003.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_004 :
    source_leaf_004.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_005 :
    source_leaf_005.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_006 :
    source_leaf_006.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_007 :
    source_leaf_007.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_008 :
    source_leaf_008.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_009 :
    source_leaf_009.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_010 :
    source_leaf_010.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_011 :
    source_leaf_011.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_012 :
    source_leaf_012.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_013 :
    source_leaf_013.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_014 :
    source_leaf_014.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_015 :
    source_leaf_015.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_016 :
    source_leaf_016.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_017 :
    source_leaf_017.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_018 :
    source_leaf_018.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_019 :
    source_leaf_019.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_020 :
    source_leaf_020.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_021 :
    source_leaf_021.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_022 :
    source_leaf_022.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_023 :
    source_leaf_023.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_024 :
    source_leaf_024.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_025 :
    source_leaf_025.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_026 :
    source_leaf_026.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_027 :
    source_leaf_027.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_028 :
    source_leaf_028.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_029 :
    source_leaf_029.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_030 :
    source_leaf_030.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_031 :
    source_leaf_031.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_032 :
    source_leaf_032.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_033 :
    source_leaf_033.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_034 :
    source_leaf_034.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_035 :
    source_leaf_035.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_036 :
    source_leaf_036.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_037 :
    source_leaf_037.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_038 :
    source_leaf_038.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_039 :
    source_leaf_039.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_040 :
    source_leaf_040.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_041 :
    source_leaf_041.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_042 :
    source_leaf_042.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_043 :
    source_leaf_043.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_044 :
    source_leaf_044.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_045 :
    source_leaf_045.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_leaf_046 :
    source_leaf_046.toList.all pilotEntryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [pilotEntryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide

private theorem checked_source_node_000 :
    source_node_000.toList.all pilotEntryCheck=true := by
  change (source_leaf_000.toList ++ source_leaf_001.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_000,checked_source_leaf_001⟩

private theorem checked_source_node_001 :
    source_node_001.toList.all pilotEntryCheck=true := by
  change (source_leaf_003.toList ++ source_leaf_004.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_003,checked_source_leaf_004⟩

private theorem checked_source_node_002 :
    source_node_002.toList.all pilotEntryCheck=true := by
  change (source_leaf_002.toList ++ source_node_001.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_002,checked_source_node_001⟩

private theorem checked_source_node_003 :
    source_node_003.toList.all pilotEntryCheck=true := by
  change (source_node_000.toList ++ source_node_002.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_000,checked_source_node_002⟩

private theorem checked_source_node_004 :
    source_node_004.toList.all pilotEntryCheck=true := by
  change (source_leaf_006.toList ++ source_leaf_007.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_006,checked_source_leaf_007⟩

private theorem checked_source_node_005 :
    source_node_005.toList.all pilotEntryCheck=true := by
  change (source_leaf_005.toList ++ source_node_004.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_005,checked_source_node_004⟩

private theorem checked_source_node_006 :
    source_node_006.toList.all pilotEntryCheck=true := by
  change (source_leaf_009.toList ++ source_leaf_010.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_009,checked_source_leaf_010⟩

private theorem checked_source_node_007 :
    source_node_007.toList.all pilotEntryCheck=true := by
  change (source_leaf_008.toList ++ source_node_006.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_008,checked_source_node_006⟩

private theorem checked_source_node_008 :
    source_node_008.toList.all pilotEntryCheck=true := by
  change (source_node_005.toList ++ source_node_007.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_005,checked_source_node_007⟩

private theorem checked_source_node_009 :
    source_node_009.toList.all pilotEntryCheck=true := by
  change (source_node_003.toList ++ source_node_008.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_003,checked_source_node_008⟩

private theorem checked_source_node_010 :
    source_node_010.toList.all pilotEntryCheck=true := by
  change (source_leaf_012.toList ++ source_leaf_013.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_012,checked_source_leaf_013⟩

private theorem checked_source_node_011 :
    source_node_011.toList.all pilotEntryCheck=true := by
  change (source_leaf_011.toList ++ source_node_010.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_011,checked_source_node_010⟩

private theorem checked_source_node_012 :
    source_node_012.toList.all pilotEntryCheck=true := by
  change (source_leaf_015.toList ++ source_leaf_016.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_015,checked_source_leaf_016⟩

private theorem checked_source_node_013 :
    source_node_013.toList.all pilotEntryCheck=true := by
  change (source_leaf_014.toList ++ source_node_012.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_014,checked_source_node_012⟩

private theorem checked_source_node_014 :
    source_node_014.toList.all pilotEntryCheck=true := by
  change (source_node_011.toList ++ source_node_013.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_011,checked_source_node_013⟩

private theorem checked_source_node_015 :
    source_node_015.toList.all pilotEntryCheck=true := by
  change (source_leaf_018.toList ++ source_leaf_019.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_018,checked_source_leaf_019⟩

private theorem checked_source_node_016 :
    source_node_016.toList.all pilotEntryCheck=true := by
  change (source_leaf_017.toList ++ source_node_015.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_017,checked_source_node_015⟩

private theorem checked_source_node_017 :
    source_node_017.toList.all pilotEntryCheck=true := by
  change (source_leaf_021.toList ++ source_leaf_022.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_021,checked_source_leaf_022⟩

private theorem checked_source_node_018 :
    source_node_018.toList.all pilotEntryCheck=true := by
  change (source_leaf_020.toList ++ source_node_017.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_020,checked_source_node_017⟩

private theorem checked_source_node_019 :
    source_node_019.toList.all pilotEntryCheck=true := by
  change (source_node_016.toList ++ source_node_018.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_016,checked_source_node_018⟩

private theorem checked_source_node_020 :
    source_node_020.toList.all pilotEntryCheck=true := by
  change (source_node_014.toList ++ source_node_019.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_014,checked_source_node_019⟩

private theorem checked_source_node_021 :
    source_node_021.toList.all pilotEntryCheck=true := by
  change (source_node_009.toList ++ source_node_020.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_009,checked_source_node_020⟩

private theorem checked_source_node_022 :
    source_node_022.toList.all pilotEntryCheck=true := by
  change (source_leaf_024.toList ++ source_leaf_025.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_024,checked_source_leaf_025⟩

private theorem checked_source_node_023 :
    source_node_023.toList.all pilotEntryCheck=true := by
  change (source_leaf_023.toList ++ source_node_022.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_023,checked_source_node_022⟩

private theorem checked_source_node_024 :
    source_node_024.toList.all pilotEntryCheck=true := by
  change (source_leaf_027.toList ++ source_leaf_028.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_027,checked_source_leaf_028⟩

private theorem checked_source_node_025 :
    source_node_025.toList.all pilotEntryCheck=true := by
  change (source_leaf_026.toList ++ source_node_024.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_026,checked_source_node_024⟩

private theorem checked_source_node_026 :
    source_node_026.toList.all pilotEntryCheck=true := by
  change (source_node_023.toList ++ source_node_025.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_023,checked_source_node_025⟩

private theorem checked_source_node_027 :
    source_node_027.toList.all pilotEntryCheck=true := by
  change (source_leaf_030.toList ++ source_leaf_031.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_030,checked_source_leaf_031⟩

private theorem checked_source_node_028 :
    source_node_028.toList.all pilotEntryCheck=true := by
  change (source_leaf_029.toList ++ source_node_027.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_029,checked_source_node_027⟩

private theorem checked_source_node_029 :
    source_node_029.toList.all pilotEntryCheck=true := by
  change (source_leaf_033.toList ++ source_leaf_034.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_033,checked_source_leaf_034⟩

private theorem checked_source_node_030 :
    source_node_030.toList.all pilotEntryCheck=true := by
  change (source_leaf_032.toList ++ source_node_029.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_032,checked_source_node_029⟩

private theorem checked_source_node_031 :
    source_node_031.toList.all pilotEntryCheck=true := by
  change (source_node_028.toList ++ source_node_030.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_028,checked_source_node_030⟩

private theorem checked_source_node_032 :
    source_node_032.toList.all pilotEntryCheck=true := by
  change (source_node_026.toList ++ source_node_031.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_026,checked_source_node_031⟩

private theorem checked_source_node_033 :
    source_node_033.toList.all pilotEntryCheck=true := by
  change (source_leaf_036.toList ++ source_leaf_037.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_036,checked_source_leaf_037⟩

private theorem checked_source_node_034 :
    source_node_034.toList.all pilotEntryCheck=true := by
  change (source_leaf_035.toList ++ source_node_033.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_035,checked_source_node_033⟩

private theorem checked_source_node_035 :
    source_node_035.toList.all pilotEntryCheck=true := by
  change (source_leaf_039.toList ++ source_leaf_040.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_039,checked_source_leaf_040⟩

private theorem checked_source_node_036 :
    source_node_036.toList.all pilotEntryCheck=true := by
  change (source_leaf_038.toList ++ source_node_035.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_038,checked_source_node_035⟩

private theorem checked_source_node_037 :
    source_node_037.toList.all pilotEntryCheck=true := by
  change (source_node_034.toList ++ source_node_036.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_034,checked_source_node_036⟩

private theorem checked_source_node_038 :
    source_node_038.toList.all pilotEntryCheck=true := by
  change (source_leaf_042.toList ++ source_leaf_043.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_042,checked_source_leaf_043⟩

private theorem checked_source_node_039 :
    source_node_039.toList.all pilotEntryCheck=true := by
  change (source_leaf_041.toList ++ source_node_038.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_041,checked_source_node_038⟩

private theorem checked_source_node_040 :
    source_node_040.toList.all pilotEntryCheck=true := by
  change (source_leaf_045.toList ++ source_leaf_046.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_045,checked_source_leaf_046⟩

private theorem checked_source_node_041 :
    source_node_041.toList.all pilotEntryCheck=true := by
  change (source_leaf_044.toList ++ source_node_040.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_leaf_044,checked_source_node_040⟩

private theorem checked_source_node_042 :
    source_node_042.toList.all pilotEntryCheck=true := by
  change (source_node_039.toList ++ source_node_041.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_039,checked_source_node_041⟩

private theorem checked_source_node_043 :
    source_node_043.toList.all pilotEntryCheck=true := by
  change (source_node_037.toList ++ source_node_042.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_037,checked_source_node_042⟩

private theorem checked_source_node_044 :
    source_node_044.toList.all pilotEntryCheck=true := by
  change (source_node_032.toList ++ source_node_043.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_032,checked_source_node_043⟩

private theorem checked_source_node_045 :
    source_node_045.toList.all pilotEntryCheck=true := by
  change (source_node_021.toList ++ source_node_044.toList).all pilotEntryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨checked_source_node_021,checked_source_node_044⟩

private theorem sparse_row129_checked :
    PeriodicCapReturn.Full684QuadCertificate.SparseCoverage.sparseRowB
      pilotRows periodEntries 2 129=true := by
  change Phase129.entries.all pilotEntryCheck=true
  rw [← Array.all_toList]
  rw [← source_binding]
  exact checked_source_node_045

theorem row129_checked : rowB pilotCertificate 2 129=true := by
  exact PeriodicCapReturn.Full684QuadCertificate.SparseCoverage.rowB_of_sparseRowB
    pilotRows periodEntries 2 129 sparse_row129_checked

#print axioms row129_checked
end PeriodicCapReturn.Full684QuadCertificate.Cut2
