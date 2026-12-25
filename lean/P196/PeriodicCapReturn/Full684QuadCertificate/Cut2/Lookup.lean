import P196.PeriodicCapReturn.Full684QuadCertificate.Finite

/-! Sparse certificate lookup. This implementation is deliberately untrusted:
the complete root and physical-successor Boolean checks remain mandatory.
The finite fuel and explicit key equality make missing/malformed entries fail
closed; no lookup-correctness or graph-completeness axiom is introduced. -/
namespace PeriodicCapReturn.Full684QuadCertificate.Cut2
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

structure SparseEntry where
  code : Nat
  rank : Nat

structure PeriodEntry where
  rank : Nat
  value : Nat

/-- Search only a finite half-open interval; equality is checked before return. -/
def findLabel (xs : Array SparseEntry) (key : Nat) :
    Nat → Nat → Nat → Option Label
  | 0, _, _ => none
  | fuel+1, lo, hi =>
    if lo<hi then
      let mid := lo+(hi-lo)/2
      match xs[mid]? with
      | none => none
      | some e =>
        if key=e.code then some ⟨e.rank,0⟩
        else if key<e.code then findLabel xs key fuel lo mid
        else findLabel xs key fuel (mid+1) hi
    else none

/-- Every returned label has color zero by construction, independently of
array contents, sorting, or whether the finite fuel is enough to find a key. -/
theorem findLabel_color_zero (xs : Array SparseEntry) (key fuel lo hi : Nat)
    (l : Label) (h : findLabel xs key fuel lo hi=some l) : l.color=0 := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [findLabel] at h <;> cases h
  | succ fuel ih =>
    by_cases ht : lo<hi
    · cases hm : xs[lo+(hi-lo)/2]? with
      | none =>
        simp only [findLabel,if_pos ht,hm] at h <;> cases h
      | some e =>
        by_cases hk : key=e.code
        · have hh : (some ⟨e.rank,0⟩ : Option Label)=some l := by
            simpa only [findLabel,if_pos ht,hm,if_pos hk] using h
          exact (congrArg Label.color (Option.some.inj hh)).symm
        · by_cases hl : key<e.code
          · exact ih lo (lo+(hi-lo)/2) (by
              simpa only [findLabel,if_pos ht,hm,if_neg hk,if_pos hl] using h)
          · exact ih (lo+(hi-lo)/2+1) hi (by
              simpa only [findLabel,if_pos ht,hm,if_neg hk,if_neg hl] using h)
    · simp only [findLabel,if_neg ht] at h <;> cases h

def findPeriod (xs : Array PeriodEntry) (key : Nat) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, lo, hi =>
    if lo<hi then
      let mid := lo+(hi-lo)/2
      match xs[mid]? with
      | none => none
      | some e =>
        if key=e.rank then some e.value
        else if key<e.rank then findPeriod xs key fuel lo mid
        else findPeriod xs key fuel (mid+1) hi
    else none

/-- Nonroot ranks default to1; their zero colors obey ColorStep 1 0 0.
Every root still has to pass the original rootB divisibility guard. -/
def sparseCertificate (rows : Nat → Array SparseEntry)
    (periods : Array PeriodEntry) : Certificate where
  label := fun t A =>
    if A.length=4 then
      let row := rows t
      findLabel row (packedCode A) 32 0 row.size
    else none
  period := fun r => (findPeriod periods r 32 0 periods.size).getD 1

/-- A row check inspects only that row, its successor, and the period map.
This transports an accepted pilot equation without evaluating it a second time. -/
theorem rowB_congr_at (C D : Certificate) (s t : Nat)
    (hsource : ∀ A, C.label t A=D.label t A)
    (htarget : ∀ B, C.label ((t+1)%228) B=D.label ((t+1)%228) B)
    (hperiod : ∀ r, C.period r=D.period r) :
    rowB C s t=rowB D s t := by
  have hstep : ∀ l B, stepB C t l B=stepB D t l B := by
    intro l B
    simp only [stepB,htarget,hperiod]
  have hnode : ∀ A, nodeAtB C s t A=nodeAtB D s t A := by
    intro A
    simp only [nodeAtB,hsource,nodeB,hperiod,edgeCheckB,edgeTargetB,hstep]
  simp only [rowB,allStatesB,hnode]

#print axioms findLabel_color_zero
#print axioms rowB_congr_at
end PeriodicCapReturn.Full684QuadCertificate.Cut2
