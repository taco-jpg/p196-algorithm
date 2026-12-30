import Std
import Lean.Elab.Tactic.Omega

/-! Finite codes for literal terminal16 residual balances.
Code0 denotes signed balance-1; code11 denotes balance10.
They are distinct states and neither is identified with natural balance0.
This is the scalar/word language used by the B537 arbitrary-tail closure.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537TerminalCodeLanguage

def TerminalCodeStep (q x k : Nat) : Prop :=
  (x+2=q ∧ k=11) ∨
  (x=q+9 ∧ k=0) ∨
  (q≤x+1 ∧ x+1≤q+9 ∧ k=x+2-q)

def TerminalCodeRun : Nat → List Nat → Nat → Prop
  | q, [], z => q=z
  | q, x::U, z =>
      ∃ k, k≤11 ∧ TerminalCodeStep q x k ∧ TerminalCodeRun k U z

theorem terminal_code_cell_step
    (a i r p q x k : Nat)
    (ha : a≤18) (hi : i≤1) (hr : r≤1)
    (hBalance : p+i+1=q+(a+r)/10)
    (hHead : x=(a+i)%10+p)
    (hNext : k=(a+r)%10+(a+i)/10+1-r) :
    k≤11 ∧ TerminalCodeStep q x k := by
  by_cases hLow : a≤8
  · have hLeft : a+i<10 := by omega
    have hRight : a+r<10 := by omega
    rw [Nat.div_eq_of_lt hRight] at hBalance
    rw [Nat.mod_eq_of_lt hLeft] at hHead
    rw [Nat.mod_eq_of_lt hRight,Nat.div_eq_of_lt hLeft] at hNext
    have hk : k=a+1 := by omega
    refine ⟨by omega,Or.inr (Or.inr ?_)⟩
    exact ⟨by omega,by omega,by omega⟩
  · by_cases hHigh : 10≤a
    · have hLeft : (a+i)/10=1 := by omega
      have hRight : (a+r)/10=1 := by omega
      have hLeftMod : (a+i)%10+10=a+i := by omega
      have hRightMod : (a+r)%10+10=a+r := by omega
      rw [hRight] at hBalance
      rw [hLeft] at hNext
      have hk : k+8=a := by omega
      refine ⟨by omega,Or.inr (Or.inr ?_)⟩
      exact ⟨by omega,by omega,by omega⟩
    · have ha9 : a=9 := by omega
      rw [ha9] at hBalance hHead hNext
      have hiCases : i=0 ∨ i=1 := by omega
      have hrCases : r=0 ∨ r=1 := by omega
      rcases hiCases with rfl | rfl
      · rcases hrCases with rfl | rfl
        · simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
            Nat.add_zero,Nat.zero_add,Nat.sub_zero,Nat.reduceSub]
            at hBalance hHead hNext
          refine ⟨by omega,Or.inr (Or.inr ?_)⟩
          exact ⟨by omega,by omega,by omega⟩
        · simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
            Nat.add_zero,Nat.zero_add,Nat.sub_zero,Nat.reduceSub]
            at hBalance hHead hNext
          exact ⟨by omega,Or.inr (Or.inl ⟨by omega,hNext⟩)⟩
      · rcases hrCases with rfl | rfl
        · simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
            Nat.add_zero,Nat.zero_add,Nat.sub_zero,Nat.reduceSub]
            at hBalance hHead hNext
          exact ⟨by omega,Or.inl ⟨by omega,hNext⟩⟩
        · simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
            Nat.add_zero,Nat.zero_add,Nat.sub_zero,Nat.reduceSub]
            at hBalance hHead hNext
          refine ⟨by omega,Or.inr (Or.inr ?_)⟩
          exact ⟨by omega,by omega,by omega⟩

theorem terminal_code_ten_thirteen_finish
    (q k : Nat) (hTen : TerminalCodeStep q 10 k)
    (hThirteen : TerminalCodeStep k 13 9) : q=6 := by
  rcases hTen with hFirst | hSecond | hThird
  · rcases hThirteen with hA | hB | hC <;> omega
  · rcases hThirteen with hA | hB | hC <;> omega
  · rcases hThirteen with hA | hB | hC <;> omega

theorem terminal_code_drop_ten_thirteen
    (R : List Nat) (q : Nat)
    (hRun : TerminalCodeRun q (R++[10,13]) 9) :
    TerminalCodeRun q R 6 := by
  induction R generalizing q with
  | nil =>
    change ∃ k, k≤11 ∧ TerminalCodeStep q 10 k ∧
      ∃ z, z≤11 ∧ TerminalCodeStep k 13 z ∧ z=9 at hRun
    obtain ⟨k,_,hTen,z,_,hThirteen,hz⟩ := hRun
    rw [hz] at hThirteen
    exact terminal_code_ten_thirteen_finish q k hTen hThirteen
  | cons x R ih =>
    change ∃ k, k≤11 ∧ TerminalCodeStep q x k ∧
      TerminalCodeRun k (R++[10,13]) 9 at hRun
    obtain ⟨k,hk,hStep,hTail⟩ := hRun
    exact ⟨k,hk,hStep,ih k hTail⟩

#print axioms terminal_code_cell_step
#print axioms terminal_code_ten_thirteen_finish
#print axioms terminal_code_drop_ten_thirteen
end B537TerminalCodeLanguage
end UniformCapLeftTailDynamics
