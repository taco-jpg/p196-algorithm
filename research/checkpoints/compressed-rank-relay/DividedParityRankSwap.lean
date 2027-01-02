import SmallerEvenParityBridge

namespace Fusion196.DividedParityRankSwap
open Lychrel196
open Fusion196.ParityProductBridge
open Fusion196.SmallerEvenParityBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rank_params (k j : Nat) (hj:0<j) :
    R0 (k+1) (2*j-1)=H k j ∧ T0 (k+1)=Z k := by
  constructor
  · unfold R0
    rw [show 2*(k+1)+2+(2*j-1)=2*(k+1)+1+2*j by omega,h_pow]
  · rfl

theorem step_other (k j : Nat) (hj:0<j) :
    step (N0 (k+1) (2*j-1))=S k j := by
  obtain ⟨hR,hT⟩:=rank_params k j hj
  rw [step_n0]
  simp [S0,S,hR,hT,Nat.mul_comm,Nat.mul_left_comm]
  rw [show j*2-1=2*j-1 by omega,hR]
  ac_rfl

theorem other_div (k j : Nat) (hj:0<j) :
    N0 (k+1) (2*j-1)=((H k j-1)*(100*Z k-1))/11 := by
  obtain ⟨hR,hT⟩:=rank_params k j hj
  rw [n0_div]
  unfold K_even
  rw [hR,show 10^(2*(k+1)+2)=100*Z k by
    unfold Z
    rw [Nat.pow_add,Nat.mul_comm]]

/-- Actual swapped divided products at the same fixed total width:
the two original two-clock paths safely meet. -/
theorem divided_rank_swap (k j : Nat) (hj:0<j) :
    N k j=((10*H k j-1)*(10*Z k-1))/11 ∧
    N0 (k+1) (2*j-1)=((H k j-1)*(100*Z k-1))/11 ∧
    step (step (N k j))=step (step (N0 (k+1) (2*j-1))) ∧
    SafeComponent.Connected step Palindrome (N k j) (N0 (k+1) (2*j-1)) ∧
    ¬Palindrome (N k j) ∧ ¬Palindrome (X k j) ∧
    ¬Palindrome (N0 (k+1) (2*j-1)) ∧ ¬Palindrome (S k j) ∧
    ¬Palindrome (Y k j) := by
  have hA:SafeComponent.Connected step Palindrome (N k j) (X k j) := by
    rw [←step_n]
    exact SafeComponent.Connected.forward SafeComponent.Connected.refl (safe_n k j)
  have hY:SafeComponent.Connected step Palindrome (N k j) (Y k j) := by
    rw [←step_x]
    exact SafeComponent.Connected.forward hA (safe_x k j)
  have hS:SafeComponent.Connected step Palindrome (N k j) (S k j) := by
    apply SafeComponent.Connected.backward
    · rwa [step_s]
    · exact safe_s k j
  have hB:SafeComponent.Connected step Palindrome (N k j) (N0 (k+1) (2*j-1)) := by
    apply SafeComponent.Connected.backward
    · rwa [step_other k j hj]
    · exact safe_n0 _ _
  exact ⟨n_div k j,other_div k j hj,
    by rw [step_n,step_other k j hj,step_x,step_s],
    hB,safe_n k j,safe_x k j,safe_n0 _ _,safe_s k j,safe_y k j⟩

#print axioms divided_rank_swap
end Fusion196.DividedParityRankSwap
