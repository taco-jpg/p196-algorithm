import Init

/-! Symbolic arithmetic of the original root-third candidate-domain proof.

Resource split of source8026530e after its compiler reached the1200-second
wall limit with no diagnostic. The existing public statement is unchanged; this UNCOMPILED resource fallback replaces only its arithmetic proof;
three former private helpers use RootThirdInternal for cross-module reuse.
Compilation and official replay of this split remain pending. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace RootThirdInternal

private theorem finite_root_third_checked : ∀ w : Fin 19, ∀ k a c : Fin 2,
    let p := 6+(w.val+k.val)/10+w.val%10
    let z := (p+a.val)%10+p%10
    let y := 7+(z+c.val)/10+(z+1)%10
    (p+a.val)/10=1 → (y=12 ∨ y=16) →
      w.val∈[6,8,9,15,17] ∧ (w.val=9 → k.val=1) := by
  decide +kernel

theorem root_third_arithmetic (w k p a z c y : Nat)
    (hw : w≤18) (hk : k≤1) (ha : a≤1) (hc : c≤1)
    (hp : p=6+(w+k)/10+w%10)
    (hcarry : (p+a)/10=1)
    (hz : z=(p+a)%10+p%10)
    (hy : y=7+(z+c)/10+(z+1)%10)
    (hyc : y=12 ∨ y=16) :
    w∈[6,8,9,15,17] ∧ (w=9 → k=1) := by
  subst p
  subst z
  subst y
  exact finite_root_third_checked ⟨w,by omega⟩ ⟨k,by omega⟩
    ⟨a,by omega⟩ ⟨c,by omega⟩ hcarry hyc

end RootThirdInternal

#print axioms RootThirdInternal.root_third_arithmetic
end UniformCapLeftTailDynamics
