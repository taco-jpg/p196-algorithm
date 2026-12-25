import Lean.Elab.Tactic.Omega

namespace N228ClosingPrefix856SixEdges.Finite
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem inverse73_checked : ∀ a b : Fin 19, ∀ k : Fin 2,
    (a.val+(b.val+k.val)/10)/10=1 →
    (a.val+1)%10+(a.val+(b.val+k.val)/10)%10=1 →
    (b.val+(a.val+1)/10)%10+(b.val+k.val)%10=12 →
    a.val=10 ∧ b.val=5 := by
  decide +kernel

theorem inverse73_one_twelve (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hg : (a+(b+k)/10)/10=1)
    (hx : (a+1)%10+(a+(b+k)/10)%10=1)
    (hy : (b+(a+1)/10)%10+(b+k)%10=12) :
    a=10 ∧ b=5 :=
  inverse73_checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ hg hx hy

private theorem inverse72_checked : ∀ a b : Fin 19, ∀ k : Fin 2,
    (a.val+1)%10+(8+(a.val+(b.val+k.val)/10)/10)=10 →
    (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=5 →
    (a.val=1 ∨ a.val=10) ∧ (b.val=4 ∨ b.val=13) := by
  decide +kernel

theorem inverse72_ten_five (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hx : (a+1)%10+(8+(a+(b+k)/10)/10)=10)
    (hy : (b+(a+1)/10)%10+(a+(b+k)/10)%10=5) :
    (a=1 ∨ a=10) ∧ (b=4 ∨ b=13) :=
  inverse72_checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ hx hy

private theorem inverse71_checked : ∀ a b : Fin 19, ∀ k : Fin 2,
    (a.val+(b.val+k.val)/10)/10=1 →
    (a.val%10+(a.val+(b.val+k.val)/10)%10=1 ∨
      a.val%10+(a.val+(b.val+k.val)/10)%10=10) →
    ((b.val+a.val/10)%10+(b.val+k.val)%10=4 ∨
      (b.val+a.val/10)%10+(b.val+k.val)%10=13) →
    (a.val%10+(a.val+(b.val+k.val)/10)%10=1 ∧
      (b.val+a.val/10)%10+(b.val+k.val)%10=4) ∨
      (a.val=10 ∧ b.val=16) ∨ (a.val=15 ∧ b.val=1) ∨
      (a.val=15 ∧ b.val=6) := by
  decide +kernel

theorem inverse71_pair (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hg : (a+(b+k)/10)/10=1)
    (hx : a%10+(a+(b+k)/10)%10=x)
    (hy : (b+a/10)%10+(b+k)%10=y)
    (hxs : x=1 ∨ x=10) (hys : y=4 ∨ y=13) :
    (x=1 ∧ y=4) ∨ (a=10 ∧ b=16) ∨ (a=15 ∧ b=1) ∨
      (a=15 ∧ b=6) := by
  have h := inverse71_checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩
  change (a+(b+k)/10)/10=1 →
    (a%10+(a+(b+k)/10)%10=1 ∨ a%10+(a+(b+k)/10)%10=10) →
    ((b+a/10)%10+(b+k)%10=4 ∨ (b+a/10)%10+(b+k)%10=13) →
    (a%10+(a+(b+k)/10)%10=1 ∧ (b+a/10)%10+(b+k)%10=4) ∨
      (a=10 ∧ b=16) ∨ (a=15 ∧ b=1) ∨ (a=15 ∧ b=6) at h
  rw [hx,hy] at h
  exact h hg hxs hys

private theorem impossible70_checked : ∀ a b : Fin 19, ∀ k : Fin 2,
    ¬ (((a.val+1)%10+(5+(a.val+(b.val+k.val)/10)/10)=10 ∧
        (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=16) ∨
      ((a.val+1)%10+(5+(a.val+(b.val+k.val)/10)/10)=15 ∧
        (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=1) ∨
      ((a.val+1)%10+(5+(a.val+(b.val+k.val)/10)/10)=15 ∧
        (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=6)) := by
  decide +kernel

theorem impossible70_pair (a b k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hx : (a+1)%10+(5+(a+(b+k)/10)/10)=x)
    (hy : (b+(a+1)/10)%10+(a+(b+k)/10)%10=y)
    (hbad : (x=10 ∧ y=16) ∨ (x=15 ∧ y=1) ∨ (x=15 ∧ y=6)) :
    False := by
  have h := impossible70_checked ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩
  change ¬ (((a+1)%10+(5+(a+(b+k)/10)/10)=10 ∧
      (b+(a+1)/10)%10+(a+(b+k)/10)%10=16) ∨
    ((a+1)%10+(5+(a+(b+k)/10)/10)=15 ∧
      (b+(a+1)/10)%10+(a+(b+k)/10)%10=1) ∨
    ((a+1)%10+(5+(a+(b+k)/10)/10)=15 ∧
      (b+(a+1)/10)%10+(a+(b+k)/10)%10=6)) at h
  rw [hx,hy] at h
  exact h hbad

#print axioms inverse73_one_twelve
#print axioms inverse72_ten_five
#print axioms inverse71_pair
#print axioms impossible70_pair
end N228ClosingPrefix856SixEdges.Finite
