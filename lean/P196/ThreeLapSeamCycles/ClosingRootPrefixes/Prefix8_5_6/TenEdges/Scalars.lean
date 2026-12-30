import Lean.Elab.Tactic.Omega

namespace N228ClosingPrefix856TenEdges.Finite
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem inverse69_checked : ∀ a b : Fin 19, ∀ k : Fin 2,
    (a.val+(b.val+k.val)/10)/10=1 →
    (a.val+1)%10+(a.val+(b.val+k.val)/10)%10=4 →
    (b.val+(a.val+1)/10)%10+(b.val+k.val)%10=7 →
    a.val=11 ∧ b.val=13 := by
  decide +kernel

theorem inverse69_four_seven (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hg : (a+(b+k)/10)/10=1)
    (hx : (a+1)%10+(a+(b+k)/10)%10=4)
    (hy : (b+(a+1)/10)%10+(b+k)%10=7) : a=11 ∧ b=13 :=
  inverse69_checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ hg hx hy

private theorem inverse68_checked : ∀ b c : Fin 19, ∀ k : Fin 2,
    b.val%10+(7+(b.val+(c.val+k.val)/10)/10)%10=11 →
    (c.val+b.val/10)%10+(b.val+(c.val+k.val)/10)%10=13 →
    b.val=4 ∨ (b.val=13 ∧ c.val=18) := by
  decide +kernel

theorem inverse68_eleven_thirteen (b c k : Nat)
    (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hx : b%10+(7+(b+(c+k)/10)/10)%10=11)
    (hy : (c+b/10)%10+(b+(c+k)/10)%10=13) :
    b=4 ∨ (b=13 ∧ c=18) :=
  inverse68_checked ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ hx hy

private theorem inverse67_checked : ∀ a b : Fin 19, ∀ k : Fin 2,
    (a.val+(b.val+k.val)/10)/10=1 →
    (a.val+1)%10+(a.val+(b.val+k.val)/10)%10=7 →
    (b.val+(a.val+1)/10)%10+(b.val+k.val)%10=4 →
    a.val=13 ∧ b.val=1 := by
  decide +kernel

theorem inverse67_seven_four (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hg : (a+(b+k)/10)/10=1)
    (hx : (a+1)%10+(a+(b+k)/10)%10=7)
    (hy : (b+(a+1)/10)%10+(b+k)%10=4) : a=13 ∧ b=1 :=
  inverse67_checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ hg hx hy

private theorem impossible66_checked : ∀ a b : Fin 19, ∀ k : Fin 2,
    (a.val+1)%10+(7+(a.val+(b.val+k.val)/10)/10)=13 →
    (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=1 →
    False := by
  decide +kernel

theorem impossible66_thirteen_one (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hx : (a+1)%10+(7+(a+(b+k)/10)/10)=13)
    (hy : (b+(a+1)/10)%10+(a+(b+k)/10)%10=1) : False :=
  impossible66_checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ hx hy

#print axioms inverse69_four_seven
#print axioms inverse68_eleven_thirteen
#print axioms inverse67_seven_four
#print axioms impossible66_thirteen_one
end N228ClosingPrefix856TenEdges.Finite
