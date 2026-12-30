import P196.W20ScalarT240.Terminal73WholeIncomingDefs

/-! The incoming fourth3 arm has fifth coefficient at most10.
It is incompatible with the sharper outgoing fifth lower bound11. -/
namespace W20ScalarT240.Terminal73ElevenThreeIncoming
open Terminal73WholeIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem three_predecessor_arithmetic (p l h k d : Nat)
    (hp : p=3 ∨ p=12) (lb : l≤1) (hb : h≤1) (kb : k≤1)
    (db : d≤18) (eh : h=(d+k)/10)
    (ec : 3=(d+(p+l)/10)%10+(p+h)%10) :
    (d+k)%10≤1 := by
  have qd : d/10=0 ∨ d/10=1 := by omega
  have qd1 : (d+1)/10=0 ∨ (d+1)/10=1 := by omega
  rcases hp with rfl | rfl
  · have pl : (3+l)/10=0 := by omega
    have ph : (3+h)%10=3+h := by omega
    rw [pl,Nat.add_zero,ph] at ec
    rcases qd with qd | qd <;> omega
  · have pl : (12+l)/10=1 := by omega
    have phq : (12+h)/10=1 := by omega
    have ph : (12+h)%10=2+h := by omega
    rw [pl,ph] at ec
    rcases qd1 with qd1 | qd1 <;> omega

theorem incoming_run_three_fifth_upper
    (base width : Nat) (A B C : List Nat) (s : Nat → State)
    (hr : Run base width A B C s) (hw : 6≤width)
    (predecessor : B.getD 3 0=3 ∨ B.getD 3 0=12)
    (four : C.getD 3 0=3) :
    C.getD 4 0≤10 := by
  rcases hr with ⟨_hw,_lenA,_lenB,_lenC,_prefixes,_initial,
    _terminal,_bounded,_first,columns⟩
  have col3 : Column (s 3) (s 4) (A.getD 3 0) (B.getD 3 0) (C.getD 2 0) :=
    columns 3 (by decide) (by omega)
  have col4 : Column (s 4) (s 5) (A.getD 4 0) (B.getD 4 0) (C.getD 3 0) :=
    columns 4 (by decide) (by omega)
  have col5 : Column (s 5) (s 6) (A.getD 5 0) (B.getD 5 0) (C.getD 4 0) :=
    columns 5 (by decide) (by omega)
  rcases col3 with ⟨bd3,bd4,_a3,_b3,_c2,_la3,_ha3,_ab3,
    lb3,_hb3,_bc3,_lc3,_hc3,prev4⟩
  rcases col4 with ⟨_bd4,bd5,_a4,b4b,_c3,_la4,_ha4,_ab4,
    _lb4,hb4,bc4,_lc4,_hc4,prev5⟩
  rcases col5 with ⟨_bd5,_bd6,_a5,_b5,_c4,_la5,_ha5,_ab5,
    _lb5,_hb5,bc5,_lc5,_hc5,_prev6⟩
  have low3b : (s 3).loB≤1 := bd3.2.2.1
  have high4b : (s 4).hiB≤1 := bd4.2.2.2.1
  have high5b : (s 5).hiB≤1 := bd5.2.2.2.1
  have equation : 3=(B.getD 4 0+(B.getD 3 0+(s 3).loB)/10)%10+
      (B.getD 3 0+(s 4).hiB)%10 := by
    rw [lb3,prev4] at bc4
    simpa only [four] using bc4
  have value := three_predecessor_arithmetic (B.getD 3 0)
    (s 3).loB (s 4).hiB (s 5).hiB (B.getD 4 0)
    predecessor low3b high4b high5b b4b hb4 equation
  have previous : (s 5).prevB≤1 := by
    rw [prev5]
    exact value
  have small : (B.getD 5 0+(s 5).loB)%10<10 := Nat.mod_lt _ (by decide)
  have boundedDigit : (B.getD 5 0+(s 5).loB)%10≤9 := Nat.le_of_lt_succ small
  calc
    C.getD 4 0 = (B.getD 5 0+(s 5).loB)%10+(s 5).prevB := bc5
    _ ≤ 9+1 := Nat.add_le_add boundedDigit previous
    _ = 10 := rfl

#print axioms three_predecessor_arithmetic
#print axioms incoming_run_three_fifth_upper
end W20ScalarT240.Terminal73ElevenThreeIncoming
