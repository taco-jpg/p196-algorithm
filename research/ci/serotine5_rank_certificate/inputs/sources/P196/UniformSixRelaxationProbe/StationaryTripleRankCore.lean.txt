import P196.UniformSixRelaxationProbe.StationaryTripleRankData

/-! Exact retained159 inverse and zero-rank certificates.
Only the supplied literal retained IDs are evaluated. -/
namespace UniformSixRelaxationProbe.StationaryTripleRankCore
open P196.PackedRankData P196.CertifiedKeptRank
open UniformSixRelaxationProbe.StationaryTripleRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def coreCheck (i : Nat) : Bool :=
  if h : i < coreCount then
    let j : Fin coreCount := ⟨i,h⟩
    inverseCheck kept candidate j && decide (rawRank (kept j)=0)
  else true

private theorem core_checks : rangeCheck coreCheck 0 coreCount=true := by
  decide +kernel

private theorem core_check (j : Fin coreCount) : coreCheck j.val=true :=
  ValidRange.fin coreCheck (rangeCheck_sound coreCheck 0 coreCount core_checks) j

theorem candidate_kept (j : Fin coreCount) : candidate (kept j)=some j := by
  have hc := core_check j
  simp only [coreCheck,dif_pos j.isLt] at hc
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1

theorem rawRank_kept (j : Fin coreCount) : rawRank (kept j)=0 := by
  have hc := core_check j
  simp only [coreCheck,dif_pos j.isLt] at hc
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2

theorem rank_kept (j : Fin coreCount) : rank (kept j)=0 := by
  simp [rank,certifiedRank,rawRank_kept j,checkedLookup,candidate_kept j]

#print axioms candidate_kept
#print axioms rawRank_kept
#print axioms rank_kept
end UniformSixRelaxationProbe.StationaryTripleRankCore
