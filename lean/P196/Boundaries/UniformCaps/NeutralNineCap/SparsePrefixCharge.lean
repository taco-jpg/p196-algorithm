import P196.Boundaries.UniformCaps.NeutralNineCap.SparseRoot

/-! Public access to the already checked neutral-prefix formula in SparseRoot.
The pinned private declaration is reused directly, with no second induction
and no change to the frozen SparseRoot source or its existing receipts.
-/
namespace NeutralNineCap
open Agent2Exterior

set_option Elab.async false

-- Lean private names contain a numeric component that ordinary identifier
-- syntax cannot spell. This macro constructs that exact imported name; the
-- resulting proof is only an application of the existing checked theorem.
macro "sparseRootPrefixFormula" : term =>
  pure (Lean.mkIdent (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.P196.Boundaries.UniformCaps.NeutralNineCap.SparseRoot 0)
    "NeutralNineCap") "neutral_prefix_charge"))

theorem neutral_prefix_charge (n : Nat) :
    alternatingSum (List.replicate n 9)=if n%2=0 then 0 else 9 :=
  sparseRootPrefixFormula n

#print axioms neutral_prefix_charge
end NeutralNineCap
