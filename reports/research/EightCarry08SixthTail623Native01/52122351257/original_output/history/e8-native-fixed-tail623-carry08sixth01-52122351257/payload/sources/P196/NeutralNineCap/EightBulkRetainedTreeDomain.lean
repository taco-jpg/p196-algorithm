import P196.RetainedIntervalTree
import P196.NeutralNineCap.EightBulkCanonicalDomain

/-! Install a structurally inverted retained tree in the canonical
nineteen-fiber domain. No stored all-K inverse table is required.
This does not identify the tree with any prior packed retained data,
transport earlier finite certificates, or establish a rank check. -/
namespace NeutralNineCap.EightBulkRetainedTreeDomain

open P196.RetainedIntervalTree
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000

/-- The existing canonical decoder inverse consumes the tree's exact
structural inverse. No retained index is checked by a finite table. -/
theorem canonical_inverse {depth k : Nat} (D : Domain depth)
    (T : Tree D.count k) (i : Fin (19*k)) :
    liftLookup D (lookup T) (liftVertex D (select T) i)=some i :=
  liftLookup_vertex D (select T) (lookup T) (lookup_select T) i

/-- The same selected IDs and lookup must also be supplied to the
production certifiedRank. Complete actual successor checks remain
mandatory for that exact rank and this exact domain. -/
def domain {depth k : Nat} (D : Domain depth) (T : Tree D.count k) :
    Domain (depth+1) :=
  liftDomain D (select T) (lookup T) (lookup_select T)

#print axioms canonical_inverse
#print axioms domain
end NeutralNineCap.EightBulkRetainedTreeDomain
