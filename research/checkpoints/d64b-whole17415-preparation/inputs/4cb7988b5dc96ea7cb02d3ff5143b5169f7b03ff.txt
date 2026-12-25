import Lean.Elab.Tactic.Omega

namespace N228ClosingPrefix17415.EarlierFinite
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- One actual aligned odd cell, with its correlated incoming and remaining carries. -/
def oddCell (lo hi x r y : Nat) : Prop :=
  (x+r)/10=hi ∧ (x+lo)%10+(x+r)%10=y

private theorem odd_head_ten_checked : ∀ x : Fin 19, ∀ r : Fin 2,
    oddCell 1 1 x.val r.val 10 → x.val=14 ∧ r.val=1 := by
  unfold oddCell
  decide +kernel

theorem odd_head_ten (x r : Nat) (hx : x≤18) (hr : r≤1)
    (h : oddCell 1 1 x r 10) : x=14 ∧ r=1 := by
  exact odd_head_ten_checked ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem odd_second_restricted_checked :
    ∀ j : Fin 2, ∀ x : Fin 19, ∀ r : Fin 2,
      oddCell 1 1 x.val r.val (if j.val=0 then 7 else 16) →
        (x.val=13 ∧ r.val=0) ∨ (x.val=17 ∧ r.val=1) := by
  unfold oddCell
  decide +kernel

theorem odd_second_restricted (x r y : Nat) (hx : x≤18) (hr : r≤1)
    (hy : y=7 ∨ y=16) (h : oddCell 1 1 x r y) :
    (x=13 ∧ r=0) ∨ (x=17 ∧ r=1) := by
  rcases hy with rfl|rfl
  · exact odd_second_restricted_checked ⟨0,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h
  · exact odd_second_restricted_checked ⟨1,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem odd_third_small_checked :
    ∀ j : Fin 2, ∀ x : Fin 19, ∀ r : Fin 2,
      oddCell 1 0 x.val r.val (if j.val=0 then 5 else 14) →
        x.val=2 ∨ x.val=6 := by
  unfold oddCell
  decide +kernel

theorem odd_third_small (x r y : Nat) (hx : x≤18) (hr : r≤1)
    (hy : y=5 ∨ y=14) (h : oddCell 1 0 x r y) : x=2 ∨ x=6 := by
  rcases hy with rfl|rfl
  · exact odd_third_small_checked ⟨0,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h
  · exact odd_third_small_checked ⟨1,by decide⟩ ⟨x,by omega⟩ ⟨r,by omega⟩ h

private theorem even_head_fourteen_checked : ∀ x : Fin 19, ∀ r : Fin 2,
    (x.val+1)%10+8+(x.val+r.val)/10=14 → x.val=5 ∨ x.val=14 := by
  decide +kernel

theorem even_head_fourteen (x r : Nat) (hx : x≤18) (hr : r≤1)
    (h : (x+1)%10+(8+(x+r)/10)=14) : x=5 ∨ x=14 := by
  apply even_head_fourteen_checked ⟨x,by omega⟩ ⟨r,by omega⟩
  simpa only [Nat.add_assoc] using h

private theorem even_second_thirteen_checked :
    ∀ j : Fin 2, ∀ b : Fin 19, ∀ r : Fin 2,
      let a := if j.val=0 then 5 else 14
      (b.val+(a+1)/10)%10+(a+(b.val+r.val)/10)%10=13 →
        b.val=8 ∨ b.val=17 := by
  decide +kernel

theorem even_second_thirteen (a b r : Nat)
    (ha : a=5 ∨ a=14) (hb : b≤18) (hr : r≤1)
    (h : (b+(a+1)/10)%10+(a+(b+r)/10)%10=13) : b=8 ∨ b=17 := by
  rcases ha with rfl|rfl
  · exact even_second_thirteen_checked ⟨0,by decide⟩ ⟨b,by omega⟩ ⟨r,by omega⟩ h
  · exact even_second_thirteen_checked ⟨1,by decide⟩ ⟨b,by omega⟩ ⟨r,by omega⟩ h

theorem even_second_upper (a b r : Nat)
    (ha : a=5 ∨ a=14) (hb : b≤18) (hr : r≤1) :
    (b+(a+1)/10)%10+(a+(b+r)/10)%10≤15 := by
  have hbr : (b+r)/10≤1 := by omega
  have hm : (b+(a+1)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hcases : (b+r)/10=0 ∨ (b+r)/10=1 := by omega
  rcases ha with rfl|rfl <;> rcases hcases with hq|hq <;> simp [hq] <;> omega

theorem even_third_lower (a b c k : Nat)
    (hb : b=8 ∨ b=17) (hc : c≤18) (hk : k≤1) :
    7≤(c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10 := by
  have hck : (c+k)/10≤1 := by omega
  rcases hb with rfl|rfl <;> omega

#print axioms odd_head_ten
#print axioms odd_second_restricted
#print axioms odd_third_small
#print axioms even_head_fourteen
#print axioms even_second_thirteen
#print axioms even_second_upper
#print axioms even_third_lower
end N228ClosingPrefix17415.EarlierFinite
