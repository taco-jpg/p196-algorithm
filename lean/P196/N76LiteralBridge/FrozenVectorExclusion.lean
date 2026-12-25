import P196.N76LiteralBridge.FrozenVector
import P196.N228RootPrefix174.WholeExclusion

namespace N76LiteralBridge.FrozenVector

set_option Elab.async false
set_option maxHeartbeats 8000000

/-- The complete original width64 vector-row hypotheses and all eight owned
assignments are incompatible. This concerns the mathematical row interface;
it makes no claim about an interrupted search execution or Python semantics. -/
theorem owned_vector_impossible (v : List Nat)
    (hrows : VectorRows228 v) (hown : Owned174 v) : False := by
  obtain ⟨hfirst, T, _, hroot⟩ := owned_vector_first228_prefix v hrows hown
  exact N228RootPrefix174.first228_no_prefix174
    (word64 v) hfirst ⟨0, by decide⟩ T hroot

#print axioms owned_vector_impossible

end N76LiteralBridge.FrozenVector
