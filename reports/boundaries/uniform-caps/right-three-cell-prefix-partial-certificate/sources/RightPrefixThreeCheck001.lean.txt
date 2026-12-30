import P196.UniformCapGluing.RightPrefixThreeBoolReflection
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
/-- The full stationary kind1, checked through the exact Boolean reflection. -/
theorem check001 : KindChecked (kinds.getD 1 default) := by
  apply kindChecked_of_bool
  decide +kernel
#print axioms check001
end N76RightPrefixThree.Table
