import P196.W20ScalarT240.Terminal2FifteenFifthAlgebra

/-! The p=8 incoming port forces the accepted shifted trap at actual phase2 cut5. -/
namespace W20ScalarT240.Terminal2FifteenEight
open Terminal76Boundary Terminal2FifteenPorts Terminal2FifteenFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem eight_port_shape (b c d : Nat) (port : IncomingPort 8 b c d) :
    c=1 ∧ d=1 ∧ w4 (v3 8 b) c=9 ∧ t5 (w4 (v3 8 b) c) d=3 := by
  rcases port with three | six | eight
  · rcases three.2 with first | second | third
    · rcases first.1 with h | h <;> omega
    · rcases second.1 with h | h <;> omega
    · exact ⟨third.2.2.2.1,third.2.2.2.2,third.2.2.1,three.1⟩
  · rcases six.2.1 with h | h <;> omega
  · rcases eight.2.1 with h | h <;> omega

theorem eight_v3 (b : Nat) (hb : b≤1) : v3 8 b=14 := by
  unfold v3
  omega

theorem eight_fifth_gate (z a b c d : Nat)
    (hz : z≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (gate3 : (x3 8 z a+b)/10=1)
    (gate4 : (y4 14 (x3 8 z a) b+c)/10=1)
    (gate5 : ((y4 14 (x3 8 z a) b+1)%10+d)/10=1) :
    z=9 ∧ a=1 ∧ b=1 := by
  have xb : x3 8 z a≤18 := Terminal5FourteenThird.mod_sum_bound _ _
  have x18 : x3 8 z a=18 := by
    by_cases small : x3 8 z a≤17
    · have yb := middle_last_bound 14 (x3 8 z a) b (by decide) small hb gate3
      have last := final_last_bound (y4 14 (x3 8 z a) b) c yb hc gate4
      omega
    · omega
  have za : z=9 ∧ a=1 := by
    have quotient : (z+a)/10≤1 := by omega
    unfold x3 at x18
    omega
  have y : y4 14 (x3 8 z a) b=17+b := by
    rw [x18]
    unfold y4
    omega
  rw [y] at gate5
  have bone : b=1 := by omega
  exact ⟨za.1,za.2,bone⟩

#print axioms eight_port_shape
#print axioms eight_v3
#print axioms eight_fifth_gate
end W20ScalarT240.Terminal2FifteenEight
