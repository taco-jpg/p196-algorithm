import P196.W20ScalarT240.Terminal55SevenSeventhAlgebra

namespace W20ScalarT240.Terminal55SevenNine
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def low55 (z r : Nat) : Nat := (r+(z+1)/10)/10

theorem low55_prefix (m y z r l : Nat)
    (hm : m=9 ∨ m=14) (hy : y=11 ∨ y=13) (hl : l≤1) :
    (norm [7,6,7,m,y,z,r] l).2=low55 z r := by
  have bits : l=0 ∨ l=1 := by omega
  rcases hm with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases bits with rfl | rfl <;> rfl

theorem low56_prefix (v u l : Nat) (hv : v=3 ∨ v=7)
    (hu : u≤18) (hl : l≤1) :
    (norm [14,12,15,9,v,u,9] l).2=u/10 := by
  have bits : l=0 ∨ l=1 := by omega
  have literal : (norm [14,12,15,9,v,u,9] l).2=(9+u/10)/10 := by
    rcases hv with rfl | rfl <;> rcases bits with rfl | rfl <;> rfl
  rw [literal]
  omega

theorem source_nine (z r α : Nat) (hz : z≤18) (hr : r≤18) (ha : α≤1)
    (hs : Terminal55SevenSeventh.seventh56 z r α=9) :
    (r=4 ∨ r=9 ∨ r=14) ∧ (z+1)/10+α=1 := by
  unfold Terminal55SevenSeventh.seventh56 at hs
  omega

theorem zero_source (z r α : Nat) (hz : z≤18) (hr : r≤18) (ha : α≤1)
    (hs : Terminal55SevenSeventh.seventh56 z r α=9)
    (hu : Terminal55SevenSixth.sixth56 z ((r+α)/10)=0) :
    low55 z r=1 ∧ α=0 := by
  have selection := source_nine z r α hz hr ha hs
  unfold Terminal55SevenSixth.sixth56 at hu
  have remainder : (z+1)%10=0 := by omega
  have hz9 : z=9 := by omega
  have ha0 : α=0 := by
    have relation := selection.2
    rw [hz9] at relation
    omega
  rcases selection.1 with h4 | h9 | h14
  · rw [hz9,h4,ha0] at hu
    omega
  · rw [hz9,h9,ha0] at hu
    omega
  · have hlow : low55 z r=1 := by
      simpa only [hz9,h14] using (show low55 9 14=1 from rfl)
    exact ⟨hlow,ha0⟩

structure NinePorts (z u r α β γ : Nat) : Prop where
  ordinary : u≤9 → β=1 → γ=0
  dual : 10≤u → β=0 → γ=1
  high_dead : low55 z r=0 → α=1 → β=1 → γ=0
  low_dead : low55 z r=1 → α=0 → β=0 → γ=1

theorem zero_complement (z u r α β γ : Nat)
    (hz : z≤18) (hr : r≤18) (ha : α≤1) (hb : β≤1) (hg : γ≤1)
    (hs : Terminal55SevenSeventh.seventh56 z r α=9)
    (hu : u=Terminal55SevenSixth.sixth56 z ((r+α)/10))
    (ports : NinePorts z u r α β γ) (hzero : u=0) : β+γ=1 := by
  have hsource : Terminal55SevenSixth.sixth56 z ((r+α)/10)=0 := by
    rw [←hu,hzero]
  have low := zero_source z r α hz hr ha hs hsource
  by_cases hβ : β=0
  · have hγ := ports.low_dead low.1 low.2 hβ
    omega
  · have hβ1 : β=1 := by omega
    have hγ := ports.ordinary (by omega) hβ1
    omega

theorem ninth_fifth_carry (z u r k α β γ e : Nat)
    (hz : z≤18) (hu18 : u≤18) (hr : r≤18)
    (ha : α≤1) (hb : β≤1) (hg : γ≤1)
    (hs : Terminal55SevenSeventh.seventh56 z r α=9)
    (hu : u=Terminal55SevenSixth.sixth56 z ((r+α)/10))
    (hk : k=Terminal55SevenSeventh.sixth57 u 9 β)
    (he : (k+γ)/10=e) (ports : NinePorts z u r α β γ) :
    e=1 ↔ (u≤8 ∨ (u=9 ∧ β=0) ∨ (u=18 ∧ β=1 ∧ γ=1)) := by
  unfold Terminal55SevenSeventh.sixth57 at hk
  have carry : (9+β)/10=β := by omega
  rw [carry] at hk
  by_cases hzero : u=0
  · have complement := zero_complement z u r α β γ
      hz hr ha hb hg hs hu ports hzero
    omega
  · by_cases hlo : u≤9
    · by_cases hβ : β=1
      · have hγ := ports.ordinary hlo hβ
        omega
      · have hβ0 : β=0 := by omega
        omega
    · omega

def ThirteenNineBounds (u e : Nat) : Prop :=
  (u≤5 ∧ e=1) ∨ (10≤u ∧ u≤15 ∧ e=0)

def SeventeenNineBounds (u β γ e : Nat) : Prop :=
  (2≤u ∧ u≤8 ∧ e=1) ∨
  (u=9 ∧ β+e=1) ∨
  (12≤u ∧ u≤17 ∧ e=0) ∨
  (u=18 ∧ (e=1 ↔ β=1 ∧ γ=1))

def IncomingNineBounds (v u β γ e : Nat) : Prop :=
  (v=3 ∧ ThirteenNineBounds u e) ∨
  (v=7 ∧ SeventeenNineBounds u β γ e)

theorem incoming_nine_bounds (v u β γ e : Nat)
    (hb : β≤1) (he : e≤1)
    (old : Terminal55SevenSixth.IncomingBounds v u e)
    (carry : e=1 ↔ (u≤8 ∨ (u=9 ∧ β=0) ∨ (u=18 ∧ β=1 ∧ γ=1))) :
    IncomingNineBounds v u β γ e := by
  rcases old with ⟨rfl,old⟩ | ⟨rfl,old⟩
  · apply Or.inl
    refine ⟨rfl,?_⟩
    unfold Terminal55SevenSixth.ThirteenBounds at old
    unfold ThirteenNineBounds
    have edge := old.2
    by_cases hu6 : u=6
    · have he0 := edge (Or.inl hu6)
      omega
    · omega
  · apply Or.inr
    refine ⟨rfl,?_⟩
    unfold Terminal55SevenSixth.SeventeenBounds at old
    unfold SeventeenNineBounds
    have edge := old.2
    by_cases hu11 : u=11
    · have he1 := edge (Or.inr hu11)
      omega
    · omega

#print axioms source_nine
#print axioms zero_complement
#print axioms ninth_fifth_carry
#print axioms incoming_nine_bounds
end W20ScalarT240.Terminal55SevenNine
