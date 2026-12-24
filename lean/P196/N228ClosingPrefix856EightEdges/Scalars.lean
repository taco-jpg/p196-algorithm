import Lean.Elab.Tactic.Omega

namespace N228ClosingPrefix856EightEdges.Finite
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem inverse71_checked : ∀ a b : Fin 19, ∀ k : Fin 2,
    (a.val+(b.val+k.val)/10)/10=1 →
    a.val%10+(a.val+(b.val+k.val)/10)%10=1 →
    (b.val+a.val/10)%10+(b.val+k.val)%10=4 →
    a.val=10 ∧ b.val=11 := by
  decide +kernel

theorem inverse71_one_four (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hg : (a+(b+k)/10)/10=1)
    (hx : a%10+(a+(b+k)/10)%10=1)
    (hy : (b+a/10)%10+(b+k)%10=4) : a=10 ∧ b=11 :=
  inverse71_checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ hg hx hy

private theorem inverse70_checked : ∀ a b : Fin 19, ∀ k : Fin 2,
    (a.val+1)%10+(5+(a.val+(b.val+k.val)/10)/10)=10 →
    (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=11 →
    (a.val=4 ∨ a.val=13) ∧ (b.val=7 ∨ b.val=16) := by
  decide +kernel

theorem inverse70_ten_eleven (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hx : (a+1)%10+(5+(a+(b+k)/10)/10)=10)
    (hy : (b+(a+1)/10)%10+(a+(b+k)/10)%10=11) :
    (a=4 ∨ a=13) ∧ (b=7 ∨ b=16) :=
  inverse70_checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ hx hy

private theorem inverse69_checked : ∀ a b : Fin 19, ∀ k : Fin 2,
    (a.val+(b.val+k.val)/10)/10=1 →
    ((a.val+1)%10+(a.val+(b.val+k.val)/10)%10=4 ∨
      (a.val+1)%10+(a.val+(b.val+k.val)/10)%10=13) →
    ((b.val+(a.val+1)/10)%10+(b.val+k.val)%10=7 ∨
      (b.val+(a.val+1)/10)%10+(b.val+k.val)%10=16) →
    ((a.val+1)%10+(a.val+(b.val+k.val)/10)%10=4 ∧
      (b.val+(a.val+1)/10)%10+(b.val+k.val)%10=7) ∨
      (a.val=11 ∧ b.val=17) ∨ (a.val=16 ∧ b.val=3) ∨
      (a.val=16 ∧ b.val=7) := by
  decide +kernel

theorem inverse69_pair (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hg : (a+(b+k)/10)/10=1)
    (hx : (a+1)%10+(a+(b+k)/10)%10=x)
    (hy : (b+(a+1)/10)%10+(b+k)%10=y)
    (hxs : x=4 ∨ x=13) (hys : y=7 ∨ y=16) :
    (x=4 ∧ y=7) ∨ (a=11 ∧ b=17) ∨ (a=16 ∧ b=3) ∨
      (a=16 ∧ b=7) := by
  have h := inverse69_checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩
  change (a+(b+k)/10)/10=1 →
    ((a+1)%10+(a+(b+k)/10)%10=4 ∨ (a+1)%10+(a+(b+k)/10)%10=13) →
    ((b+(a+1)/10)%10+(b+k)%10=7 ∨ (b+(a+1)/10)%10+(b+k)%10=16) →
    ((a+1)%10+(a+(b+k)/10)%10=4 ∧
      (b+(a+1)/10)%10+(b+k)%10=7) ∨
      (a=11 ∧ b=17) ∨ (a=16 ∧ b=3) ∨ (a=16 ∧ b=7) at h
  rw [hx,hy] at h
  exact h hg hxs hys

private theorem head68_checked : ∀ a : Fin 19, ∀ k : Fin 2,
    (a.val+k.val)/10=0 → (a.val+1)%10+9=17 → a.val=7 := by
  decide +kernel

theorem head68 (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hg : (a+k)/10=0) (hh : (a+1)%10+9=17) : a=7 :=
  head68_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hh

private theorem impossible68_checked : ∀ b c : Fin 19, ∀ k : Fin 2,
    ¬ ((b.val%10+(7+(b.val+(c.val+k.val)/10)/10)%10=11 ∧
        (c.val+b.val/10)%10+(b.val+(c.val+k.val)/10)%10=17) ∨
      (b.val%10+(7+(b.val+(c.val+k.val)/10)/10)%10=16 ∧
        (c.val+b.val/10)%10+(b.val+(c.val+k.val)/10)%10=3) ∨
      (b.val%10+(7+(b.val+(c.val+k.val)/10)/10)%10=16 ∧
        (c.val+b.val/10)%10+(b.val+(c.val+k.val)/10)%10=7)) := by
  decide +kernel

theorem impossible68_pair (b c k x y : Nat)
    (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hx : b%10+(7+(b+(c+k)/10)/10)%10=x)
    (hy : (c+b/10)%10+(b+(c+k)/10)%10=y)
    (hbad : (x=11 ∧ y=17) ∨ (x=16 ∧ y=3) ∨ (x=16 ∧ y=7)) : False := by
  have h := impossible68_checked ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩
  change ¬ ((b%10+(7+(b+(c+k)/10)/10)%10=11 ∧
      (c+b/10)%10+(b+(c+k)/10)%10=17) ∨
    (b%10+(7+(b+(c+k)/10)/10)%10=16 ∧
      (c+b/10)%10+(b+(c+k)/10)%10=3) ∨
    (b%10+(7+(b+(c+k)/10)/10)%10=16 ∧
      (c+b/10)%10+(b+(c+k)/10)%10=7)) at h
  rw [hx,hy] at h
  exact h hbad

#print axioms inverse71_one_four
#print axioms inverse70_ten_eleven
#print axioms inverse69_pair
#print axioms head68
#print axioms impossible68_pair
end N228ClosingPrefix856EightEdges.Finite
