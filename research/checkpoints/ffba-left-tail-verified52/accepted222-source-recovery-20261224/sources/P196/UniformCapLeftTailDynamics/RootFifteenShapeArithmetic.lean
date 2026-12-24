import P196.UniformCapLeftTailDynamics.FourthTail

/-! Small arithmetic components of the root-third-fifteen shape proof.
All inlet equations remain explicit. No finite cap table is computed. -/
namespace UniformCapLeftTailDynamics.RootFifteenShapeInternal
open N76UniformLeftTailTemporal UniformCapLeftTailTriples

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem opening_triple (v b q z x : Nat)
    (h : ThreeTailStep true false 2 v 15 6 2 b q z x) :
    v≤18 ∧ b≤1 ∧ z=12 ∧ x=8 ∧
      q=(15+(v+b)/10)%10+(v+1)%10 ∧ 5≤q ∧ q≤16 := by
  dsimp only [ThreeTailStep] at h
  rcases h with ⟨hv,hb,_,hp,hq⟩
  have hk : (v+b)/10≤1 := by omega
  have hc : (15+(v+b)/10)/10=1 := by omega
  change q=(15+(v+b)/10)%10+(v+1)%10 at hq
  have hqrange : 5≤q ∧ q≤16 := by
    have he := hq
    have hm : (15+(v+b)/10)%10=5+(v+b)/10 := by omega
    have hr : (v+1)%10<10 := Nat.mod_lt _ (by decide)
    rw [hm] at he
    omega
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,_,_,_,_,_,_,_,hx,hz⟩
  have hx' := hx rfl
  change x=(2+(6+(15+(v+b)/10)/10)/10)%10+6 at hx'
  change z=(6+(15+(v+b)/10)/10)%10+5 at hz
  rw [hc] at hx' hz
  change x=8 at hx'
  change z=12 at hz
  exact ⟨hv,hb,hz,hx',hq,hqrange.1,hqrange.2⟩

theorem fourth_nine (v b q : Nat) (hv0 : 1≤v) (hv18 : v≤18)
    (hb : b≤1)
    (hq : q=(15+(v+b)/10)%10+(v+1)%10)
    (hcases : q=5 ∨ q=6) : v=9 ∧ q=5+b := by
  have hk : (v+b)/10≤1 := by omega
  have hm : (15+(v+b)/10)%10=5+(v+b)/10 := by omega
  rw [hm] at hq
  have hr : (v+1)%10≤1 := by omega
  have hv : v=9 ∨ v=10 := by omega
  rcases hv with rfl | rfl
  · have hk9 : (9+b)/10=b := by omega
    change q=5+(9+b)/10 at hq
    rw [hk9] at hq
    exact ⟨rfl,hq⟩
  · have hk10 : (10+b)/10=1 := by omega
    change q=5+(10+b)/10+1 at hq
    rw [hk10] at hq
    omega

theorem low_branch (n v b : Nat)
    (hv : v=9+(n+1)%10) (hc : (v+b)/10=0) : v=9 ∧ b=0 := by
  have hlow : 9≤v := by omega
  have hsum : v+b≤9 := by omega
  omega

theorem high_branch (n a v b : Nat) (hn : n≤18) (ha : a≤1) (hb : b≤1)
    (hc0 : (n+a)/10=1) (hv : v=(n+1)%10)
    (hc1 : (v+b)/10=1) : n=18 ∧ v=9 ∧ b=1 := by
  have hvm : v<10 := by rw [hv]; exact Nat.mod_lt _ (by decide)
  have hv9 : v=9 := by omega
  have hb1 : b=1 := by omega
  have hn9 : 9≤n := by omega
  have hn18 : n=18 := by omega
  exact ⟨hn18,hv9,hb1⟩

#print axioms opening_triple
#print axioms fourth_nine
#print axioms low_branch
#print axioms high_branch
end UniformCapLeftTailDynamics.RootFifteenShapeInternal
