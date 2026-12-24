import P196.UniformSixRelaxationProbe.StationaryTripleRankData

/-! The exact raw directional bound predicate and its certified-rank consumer.
Concrete interval certificates are supplied in separate modules. -/
namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData P196.CertifiedKeptRank
open UniformSixRelaxationProbe.StationaryTripleRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def rawBoundsCheck (i : Nat) : Bool :=
  let code := read 4 rankPages i
  if code % 2 == 1 then decide (code / 2 ≤ 6)
  else decide (code / 2 ≤ 2)

theorem rank_le_of_raw (i : Fin count) (b : Nat) (hb : 1≤b)
    (hr : rawRank i≤b) : rank i≤b := by
  by_cases hz : rawRank i=0
  · cases hc : checkedLookup kept candidate i with
    | none => simpa only [rank,certifiedRank,hz,ite_true,hc] using hb
    | some j =>
        simp only [rank,certifiedRank,hz,ite_true,hc]
        exact Nat.zero_le b
  · simpa only [rank,certifiedRank,hz,ite_false] using hr

theorem bounds_of_check (i : Fin count) (hc : rawBoundsCheck i.val=true) :
    (removedOut i=false → rank i≤2) ∧
    (removedOut i=true → rank i≤6) := by
  change (if removedOut i then decide (rawRank i≤6)
    else decide (rawRank i≤2))=true at hc
  cases ho : removedOut i with
  | false =>
      have hr : rawRank i≤2 := of_decide_eq_true (by simpa [ho] using hc)
      constructor
      · intro _
        exact rank_le_of_raw i 2 (by decide) hr
      · intro h
        simp only [ho,Bool.false_eq_true] at h
  | true =>
      have hr : rawRank i≤6 := of_decide_eq_true (by simpa [ho] using hc)
      constructor
      · intro h
        simp only [ho,Bool.true_eq_false] at h
      · intro _
        exact rank_le_of_raw i 6 (by decide) hr

#print axioms rank_le_of_raw
#print axioms bounds_of_check
end UniformSixRelaxationProbe.StationaryTripleRankBounds
