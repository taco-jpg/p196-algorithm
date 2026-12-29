import HCUnitPumpWindow
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem orbit_add_exact (n a b : Nat) :
    Lychrel196.orbit n (a+b)=Lychrel196.orbit (Lychrel196.orbit n a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ,Lychrel196.orbit,Lychrel196.orbit,ih]

theorem actualState_iterPairs_exact (t : Nat) :
    Agent104.DFASafety.NativeCNF.Reverse.Renewal.actualState t =
      OverflowCarryNormalization.iterPairs seedCols 3 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Agent104.DFASafety.NativeCNF.Reverse.Renewal.actualState,
      OverflowCarryNormalization.iterPairs,ih]

/-- Transfer any canonical exact numeric iterate to the original
    actual folded word, avoiding exponential evaluation of the
    function-valued original actualState. Uses original numeric
    realization and canonical uniqueness, no new arithmetic semantics. -/
theorem actualWord_of_canonical_iterate (t L : Nat) (d : Nat → Nat)
    (hd : Canonical (Lychrel196.orbit 196 t) d L) :
    actualWord t=foldPrefix L (columnSum d L) := by
  let d0 := fun i : Nat => if i=0 then 6 else if i=1 then 9 else 1
  have hd0 : Canonical 196 d0 3 := by
    refine ⟨by decide,?_,by decide,by decide⟩
    intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases h with rfl|rfl|rfl <;> decide
  have hr0 : ∀ i, i<3 → columnSum d0 3 i=seedCols i := by
    intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases h with rfl|rfl|rfl <;> decide
  obtain ⟨e,he,hr⟩ := OverflowCarryNormalization.iterPairs_representation 196 d0 seedCols 3 t hd0 hr0
  rw [←actualState_iterPairs_exact t] at he hr
  have hW : (Agent104.DFASafety.NativeCNF.Reverse.Renewal.actualState t).1=L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd)
  rw [hW] at he hr
  have heq : ∀ i, i<L → e i=d i :=
    value_injective e d L he.2.1 hd.2.1 (he.2.2.2.trans hd.2.2.2.symm)
  unfold actualWord
  rw [hW]
  apply foldPrefix_congr
  intro i hi
  rw [←hr i hi]
  unfold columnSum reflected
  rw [heq i hi,heq (L-1-i) (by omega)]

#print axioms orbit_add_exact
#print axioms actualState_iterPairs_exact
#print axioms actualWord_of_canonical_iterate
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
