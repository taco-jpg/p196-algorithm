import P196.UniformCapLeftTailDynamics.RootEightOpeningArithmetic

/-! The actual root-eight opening retains the root fifth and its paired
next-row inlet. These scalar consequences use the previously established
pair alphabet and phase-five tuple, without a new finite census. -/
namespace UniformCapLeftTailDynamics.RootEightOpeningBranches
open RootEightOpeningArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def Branch (n b k w z : Nat) : Prop :=
  (((n,b)=(1,1) ∨ (n,b)=(6,0)) ∧ k=1 ∧ w=4 ∧ z=9) ∨
  (((n,b)=(2,0) ∨ (n,b)=(6,1)) ∧ w=5+k ∧ z=10+k) ∨
  (((n,b)=(2,1) ∨ (n,b)=(7,0)) ∧ k=0 ∧ w=7 ∧ z=12) ∨
  (((n,b)=(4,0) ∨ (n,b)=(8,1)) ∧ w=13+k ∧ z=9+k)

/-- Every scalar parameter is supplied by one actual retained row in
the physical adapter. In particular k is the true phase-three inlet. -/
theorem opening_branch
    (n b c k l v2 w3 w z : Nat)
    (hn : n≤8) (hc : c≤1) (hk : k≤1) (hl : l≤1)
    (hp : FourthPair n b)
    (h2 : v2=2*n+b)
    (h3 : w3=7+(v2+c)/10+(v2+1)%10)
    (h4 : w=(w3+k)%10+(w3+1)%10)
    (h5 : z=4+(w+l)/10+(w+1)%10)
    (hzlo : 9≤z) (hzhi : z≤12) : Branch n b k w z := by
  simp only [FourthPair,List.mem_cons,List.mem_nil_iff,or_false,
    Prod.mk.injEq] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp
  · rcases hp with ⟨rfl,rfl⟩
    have hv : v2=3 := by omega
    rw [hv] at h3
    have hw3 : w3=11 := by omega
    rw [hw3] at h4
    have hw : w=3+k := by omega
    have hz : z=8+k := by omega
    have hk1 : k=1 := by omega
    exact Or.inl ⟨Or.inl rfl,hk1,by omega,by omega⟩
  · rcases hp with ⟨rfl,rfl⟩
    have hv : v2=4 := by omega
    rw [hv] at h3
    have hw3 : w3=12 := by omega
    rw [hw3] at h4
    have hw : w=5+k := by omega
    have hz : z=10+k := by omega
    exact Or.inr (Or.inl ⟨Or.inl rfl,hw,hz⟩)
  · rcases hp with ⟨rfl,rfl⟩
    have hv : v2=5 := by omega
    rw [hv] at h3
    have hw3 : w3=13 := by omega
    rw [hw3] at h4
    have hw : w=7+k := by omega
    have hz : z=12+k := by omega
    have hk0 : k=0 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl,hk0,by omega,by omega⟩))
  · rcases hp with ⟨rfl,rfl⟩
    have hv : v2=8 := by omega
    rw [hv] at h3
    have hw3 : w3=16 := by omega
    rw [hw3] at h4
    have hw : w=13+k := by omega
    have hz : z=9+k := by omega
    exact Or.inr (Or.inr (Or.inr ⟨Or.inl rfl,hw,hz⟩))
  · rcases hp with ⟨rfl,rfl⟩
    have hv : v2=12 := by omega
    rw [hv] at h3
    have hw3 : w3=11 := by omega
    rw [hw3] at h4
    have hw : w=3+k := by omega
    have hz : z=8+k := by omega
    have hk1 : k=1 := by omega
    exact Or.inl ⟨Or.inr rfl,hk1,by omega,by omega⟩
  · rcases hp with ⟨rfl,rfl⟩
    have hv : v2=13 := by omega
    rw [hv] at h3
    have hw3 : w3=12 := by omega
    rw [hw3] at h4
    have hw : w=5+k := by omega
    have hz : z=10+k := by omega
    exact Or.inr (Or.inl ⟨Or.inr rfl,hw,hz⟩)
  · rcases hp with ⟨rfl,rfl⟩
    have hv : v2=14 := by omega
    rw [hv] at h3
    have hw3 : w3=13 := by omega
    rw [hw3] at h4
    have hw : w=7+k := by omega
    have hz : z=12+k := by omega
    have hk0 : k=0 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨Or.inr rfl,hk0,by omega,by omega⟩))
  · rcases hp with ⟨rfl,rfl⟩
    have hv : v2=17 := by omega
    rw [hv] at h3
    have hw3 : w3=16 := by omega
    rw [hw3] at h4
    have hw : w=13+k := by omega
    have hz : z=9+k := by omega
    exact Or.inr (Or.inr (Or.inr ⟨Or.inr rfl,hw,hz⟩))
  · rcases hp with ⟨rfl,rfl⟩
    omega

def NineBranch (n b k w : Nat) : Prop :=
  (((n,b)=(2,0) ∨ (n,b)=(6,1)) ∧ k=0 ∧ w=5) ∨
  (((n,b)=(2,1) ∨ (n,b)=(7,0)) ∧ k=0 ∧ w=7) ∨
  (((n,b)=(4,0) ∨ (n,b)=(8,1)) ∧ w=13+k)

/-- This conclusion requires the actual phase-four nine/one port.
The callback is supplied by the accepted full-word prefix theorem. -/
theorem opening_nine_branch (n b k w z : Nat)
    (hk : k≤1) (h : Branch n b k w z)
    (hcut : w≤8 → w=5 ∨ w=7) : NineBranch n b k w := by
  rcases h with h | h | h | h
  · have he := hcut (by omega)
    omega
  · have he := hcut (by omega)
    have hk0 : k=0 := by omega
    exact Or.inl ⟨h.1,hk0,by omega⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨h.1,h.2.1⟩)

#print axioms opening_branch
#print axioms opening_nine_branch
end UniformCapLeftTailDynamics.RootEightOpeningBranches
