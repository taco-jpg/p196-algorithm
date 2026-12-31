import P196.Actual196C2BOneEarlierFifthSuccessorScalar

/-! Lift the SAME j=0/u=0 earlier-five chain using its successor guard.
The C5=7 scalar theorem is reused; the C5=8 branch is new.
No inverse relation or historical sixth-history construction is used. -/
namespace Actual196C2BOneEarlierFifthTerminalLift
open SevenColumn Actual196C2BOneEarlierFifthSuccessorScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem terminal_coefficient_cases
    (C B D R S c b d n v : Nat)
    (hc : c<2) (hb : b<2) (hd : d<2) (hn : n<2) (hv : v<2)
    (hCback : carry C c=0)
    (hB : B=lowDigit C 0+lowDigit C c)
    (hBback : carry B b=1)
    (hD : D=lowDigit B 1+lowDigit B b)
    (hDback : carry D d=1)
    (hR : R=lowDigit D 0+lowDigit D d)
    (hK : carry R n=v)
    (hS : S=lowDigit R 0+lowDigit 4 v)
    (hterminal : S=7 ∨ S=8) : C=7 ∨ C=8 := by
  have hc01 : c=0 ∨ c=1 := by omega
  have hb01 : b=0 ∨ b=1 := by omega
  have hd01 : d=0 ∨ d=1 := by omega
  have hn01 : n=0 ∨ n=1 := by omega
  have hv01 : v=0 ∨ v=1 := by omega
  rcases hc01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;>
    rcases hd01 with rfl | rfl <;>
    rcases hn01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;> 
    simp_all [SevenColumn.carry,SevenColumn.lowDigit] <;> omega

private theorem eight_successor_cases
    (B D R v S c b d n : Nat)
    (hc : c<2) (hb : b<2) (hd : d<2) (hn : n<2)
    (hB : B=lowDigit 8 0+lowDigit 8 c)
    (hD : D=lowDigit B 1+lowDigit B b)
    (hDback : carry D d=1)
    (hR : R=lowDigit D 0+lowDigit D d)
    (hK : carry R n=v)
    (hS : S=lowDigit R 0+lowDigit 4 v)
    (hterminal : S=7 ∨ S=8) :
    c=1 ∧ v=1 ∧ B=17 ∧ b=1 ∧ D=16 ∧ (R=12 ∨ R=13) := by
  have hc01 : c=0 ∨ c=1 := by omega
  have hb01 : b=0 ∨ b=1 := by omega
  have hd01 : d=0 ∨ d=1 := by omega
  have hn01 : n=0 ∨ n=1 := by omega
  rcases hc01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;>
    rcases hd01 with rfl | rfl <;>
    rcases hn01 with rfl | rfl <;> 
    simp_all [SevenColumn.carry,SevenColumn.lowDigit] <;> omega

theorem earlier_fifth_terminal_sixth_lift
    (C B D R S c b d n v : Nat)
    (hc : c<2) (hb : b<2) (hd : d<2) (hn : n<2) (hv : v<2)
    (hCback : carry C c=0)
    (hB : B=lowDigit C 0+lowDigit C c)
    (hBback : carry B b=1)
    (hD : D=lowDigit B 1+lowDigit B b)
    (hDback : carry D d=1)
    (hR : R=lowDigit D 0+lowDigit D d)
    (hK : carry R n=v)
    (hS : S=lowDigit R 0+lowDigit 4 v)
    (hterminal : S=7 ∨ S=8) :
    C=7+v ∧ c=1 ∧ carry C 0=0 ∧ carry R 0=v ∧
    ((v=0 ∧ (R=3 ∨ R=4)) ∨ (v=1 ∧ (R=12 ∨ R=13))) := by
  have hcases := terminal_coefficient_cases C B D R S c b d n v
    hc hb hd hn hv hCback hB hBback hD hDback hR hK hS hterminal
  rcases hcases with rfl | rfl
  · obtain ⟨hc1,hv0,hseven⟩ :=
      earlier_fifth_successor_cases c b d n B D R v S
        hc hb hd hn hB hD hDback hR hK hS hterminal
    rcases hseven with ⟨_hb0,_hd1,hR3,_hS7⟩ | ⟨_hb1,_hd0,hR4,_hS8⟩ <;>
      simp_all [SevenColumn.carry]
  · obtain ⟨hc1,hv1,_hB17,_hb1,_hD16,heights⟩ :=
      eight_successor_cases B D R v S c b d n
        hc hb hd hn hB hD hDback hR hK hS hterminal
    rcases heights with hR12 | hR13 <;> simp_all [SevenColumn.carry]

#print axioms earlier_fifth_terminal_sixth_lift
end Actual196C2BOneEarlierFifthTerminalLift
