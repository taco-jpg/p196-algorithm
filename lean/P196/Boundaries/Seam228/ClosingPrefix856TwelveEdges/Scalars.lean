import Lean.Elab.Tactic.Omega

namespace N228ClosingPrefix856TwelveEdges.Finite
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem head67_seven_checked : ∀ a : Fin 19, ∀ k : Fin 2,
    (a.val+k.val)/10=1 →
    (a.val+1)%10+(a.val+k.val)%10=7 → a.val=13 := by
  decide +kernel

theorem head67_seven (a k : Nat) :
    (ha : a≤18) →
    (hk : k≤1) →
    (hg : (a+k)/10=1) →
    (hx : (a+1)%10+(a+k)%10=7) →
    (a=13) := fun _ha hk hg hx =>
  head67_seven_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hx

private theorem head66_thirteen_checked : ∀ a : Fin 19, ∀ k : Fin 2,
    (a.val+1)%10+(7+(a.val+k.val)/10)=13 → a.val=5 ∨ a.val=14 := by
  decide +kernel

theorem head66_thirteen (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hx : (a+1)%10+(7+(a+k)/10)=13) : a=5 ∨ a=14 :=
  head66_thirteen_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hx

private theorem head65_fourteen_checked : ∀ a : Fin 19, ∀ k : Fin 2,
    (a.val+k.val)/10=1 →
    a.val%10+(a.val+k.val)%10=14 → a.val=17 := by
  decide +kernel

theorem head65_fourteen (a k : Nat) :
    (ha : a≤18) →
    (hk : k≤1) →
    (hg : (a+k)/10=1) →
    (hx : a%10+(a+k)%10=14) →
    (a=17) := fun _ha hk hg hx =>
  head65_fourteen_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hx

private theorem head65_five_checked : ∀ a : Fin 19, ∀ k : Fin 2,
    (a.val+k.val)/10=1 →
    a.val%10+(a.val+k.val)%10=5 → a.val=12 ∧ k.val=1 := by
  decide +kernel

theorem head65_five (a k : Nat) :
    (ha : a≤18) →
    (hk : k≤1) →
    (hg : (a+k)/10=1) →
    (hx : a%10+(a+k)%10=5) →
    (a=12 ∧ k=1) := fun _ha hk hg hx =>
  head65_five_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hx

private theorem head64_twelve_checked : ∀ a : Fin 19, ∀ k : Fin 2,
    a.val%10+(3+(a.val+k.val)/10)=12 →
    (a.val=9 ∧ k.val=0) ∨ a.val=18 := by
  decide +kernel

theorem head64_twelve (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hx : a%10+(3+(a+k)/10)=12) :
    (a=9 ∧ k=0) ∨ a=18 :=
  head64_twelve_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hx

#print axioms head67_seven
#print axioms head66_thirteen
#print axioms head65_fourteen
#print axioms head65_five
#print axioms head64_twelve
end N228ClosingPrefix856TwelveEdges.Finite
