import Lean
import P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra

namespace W20ScalarT240.Terminal53TwelveIncoming
open Terminal53IncomingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwelveIncomingCarry" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
    `W20ScalarT240.Terminal53IncomingBounds.carry_bounds)
private abbrev carry_bounds := p196TwelveIncomingCarry
elab "p196TwelveIncomingValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
    `W20ScalarT240.Terminal53IncomingBounds.take_value)
private abbrev take_value := p196TwelveIncomingValue
elab "p196TwelveIncomingLow" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
    `W20ScalarT240.Terminal53IncomingBounds.low3_bound)
private abbrev low3_bound := p196TwelveIncomingLow

private theorem twelve_source (u C : Nat) (hu : u≤18) (hC : C≤1)
    (h : u%10+6+(u+C)/10=12 ∨ (u+1)%10+5+(u+C)/10=12) :
    u=6 ∨ u=15 := by
  have hq : (u+C)/10=0 ∨ (u+C)/10=1 := by
    have hbound : (u+C)/10≤1 := by omega
    omega
  rcases h with h | h
  · have huq : u/10=0 ∨ u/10=1 := by omega
    rcases huq with huq | huq <;> rcases hq with hq | hq <;> omega
  · have huq : (u+1)/10=0 ∨ (u+1)/10=1 := by omega
    rcases huq with huq | huq <;> rcases hq with hq | hq <;> omega

theorem source_coordinates (s t u v d : Nat) (hsrc : Source52 s t)
    (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (hp : (row53 s t u v d).take 3=[12,14,12]) :
    ((t=6 ∧ low3 s t=0) ∨ (t=15 ∧ low3 s t=1)) ∧
      (u=6 ∨ u=15) := by
  obtain ⟨hC,hB⟩ := carry_bounds u v d hu hv hd
  have h2 := take_value _ [12,14,12] 3 1 (by decide) hp
  have h3 := take_value _ [12,14,12] 3 2 (by decide) hp
  rw [(coordinate_image s t u v d).1] at h2
  rw [(coordinate_image s t u v d).2.1] at h3
  have ports := second_fourteen s t (cut3 u v d) hsrc hB h2
  have selected : u=6 ∨ u=15 := by
    apply twelve_source u ((v+d)/10) hu hC
    rcases ports with ⟨ht,hL⟩ | ⟨ht,hL⟩
    · rw [third53,hL,ht] at h3
      have hm : (6+cut3 u v d)%10=6+cut3 u v d := by omega
      rw [hm] at h3
      exact Or.inl (by simpa only [cut3,Nat.add_zero,Nat.add_assoc] using h3)
    · rw [third53,hL,ht] at h3
      have hm : (15+cut3 u v d)%10=5+cut3 u v d := by omega
      rw [hm] at h3
      exact Or.inr (by simpa only [cut3,Nat.add_assoc] using h3)
  exact ⟨ports,selected⟩

theorem fourth_upper (s t u v d : Nat) (hsrc : Source52 s t)
    (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (hp : (row53 s t u v d).take 3=[12,14,12]) :
    (row53 s t u v d).getD 3 0≤16 := by
  have hC := (carry_bounds u v d hu hv hd).1
  have selected := (source_coordinates s t u v d hsrc hu hv hd hp).2
  have highBound : (u+(v+d)/10)%10≤7 := by
    rcases selected with rfl | rfl <;> omega
  have lowBound := Nat.mod_lt (v+(u+low3 s t)/10) (by decide : 0<10)
  rw [(coordinate_image s t u v d).2.2]
  unfold fourth53
  omega

theorem sixteen_ports (s t u v d : Nat) (hsrc : Source52 s t)
    (hu : u≤18) (hv : v≤18) (hd : d≤1)
    (hp : (row53 s t u v d).take 3=[12,14,12])
    (value : (row53 s t u v d).getD 3 0=16) :
    u=6 ∧ v=9 ∧ d=1 := by
  have hC := (carry_bounds u v d hu hv hd).1
  have hL := low3_bound s t hsrc
  have selected := (source_coordinates s t u v d hsrc hu hv hd hp).2
  rw [(coordinate_image s t u v d).2.2] at value
  unfold fourth53 at value
  rcases selected with rfl | rfl
  · have hlow : (6+low3 s t)/10=0 := by omega
    have hhigh : (6+(v+d)/10)%10=6+(v+d)/10 := by omega
    rw [hlow,hhigh,Nat.add_zero] at value
    have vnine : v=9 := by
      have vq : v/10=0 ∨ v/10=1 := by omega
      rcases vq with vq | vq <;> omega
    have done : d=1 := by omega
    exact ⟨rfl,vnine,done⟩
  · have highBound : (15+(v+d)/10)%10≤6 := by omega
    have lowBound := Nat.mod_lt (v+(15+low3 s t)/10) (by decide : 0<10)
    omega

#print axioms source_coordinates
#print axioms fourth_upper
#print axioms sixteen_ports
end W20ScalarT240.Terminal53TwelveIncoming
