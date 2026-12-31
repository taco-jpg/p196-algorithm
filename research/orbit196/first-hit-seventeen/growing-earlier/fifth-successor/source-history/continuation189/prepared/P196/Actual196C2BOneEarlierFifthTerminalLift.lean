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
  simp only [SevenColumn.carry] at hCback hBback hDback hK
  have hCc : C+c<10 := by omega
  have hCsmall : C<10 := by omega
  have hBlinear : B=2*C+c := by
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hB
    rw [Nat.mod_eq_of_lt hCsmall,Nat.mod_eq_of_lt hCc] at hB
    omega
  have hB18 : B≤18 := by omega
  have hD9 : 9≤D := by omega
  have hB10 : 10≤B := by
    by_cases hlarge : 10≤B
    · exact hlarge
    · have hB9 : B=9 := by omega
      have hb1 : b=1 := by omega
      have hD0 : D=0 := by
        simpa [SevenColumn.lowDigit,hB9,hb1] using hD
      omega
  have hqB1 : (B+1)/10=1 := by omega
  have hDlinear : D+19=2*B+b := by
    have e1 := Nat.mod_add_div (B+1) 10
    have e2 := Nat.mod_add_div (B+b) 10
    rw [hqB1] at e1
    rw [hBback] at e2
    simp only [SevenColumn.lowDigit] at hD
    omega
  have hD18 : D≤18 := by omega
  have hD10 : 10≤D := by
    by_cases hlarge : 10≤D
    · exact hlarge
    · have hD9eq : D=9 := by omega
      have hd1 : d=1 := by omega
      have hR9 : R=9 := by
        simpa [SevenColumn.lowDigit,hD9eq,hd1] using hR
      have hSlarge : 13≤S := by
        simp only [SevenColumn.lowDigit,Nat.add_zero] at hS
        omega
      omega
  have hqD : D/10=1 := by omega
  have hRlinear : R+20=2*D+d := by
    have e1 := Nat.mod_add_div D 10
    have e2 := Nat.mod_add_div (D+d) 10
    rw [hqD] at e1
    rw [hDback] at e2
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hR
    omega
  have hR17 : R≤17 := by omega
  have hC7 : 7≤C := by omega
  have hC8 : C≤8 := by
    by_cases hsmall : C≤8
    · exact hsmall
    · have hC9 : C=9 := by omega
      have hc0 : c=0 := by omega
      have hR14 : 14≤R := by omega
      have hv1 : v=1 := by omega
      have hqR : R/10=1 := by omega
      have eR := Nat.mod_add_div R 10
      rw [hqR] at eR
      have hfour : (4+v)%10=5 := by simp [hv1]
      simp only [SevenColumn.lowDigit,Nat.add_zero] at hS
      rw [hfour] at hS
      omega
  omega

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
  simp only [SevenColumn.carry] at hDback hK
  have h8c : (8+c)%10=8+c := Nat.mod_eq_of_lt (by omega)
  have hBlinear : B=16+c := by
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hB
    rw [h8c] at hB
    omega
  have hBbounds : 16≤B ∧ B≤17 := by omega
  have hqB1 : (B+1)/10=1 := by omega
  have hqBb : (B+b)/10=1 := by omega
  have hDlinear : D=13+2*c+b := by
    have e1 := Nat.mod_add_div (B+1) 10
    have e2 := Nat.mod_add_div (B+b) 10
    rw [hqB1] at e1
    rw [hqBb] at e2
    simp only [SevenColumn.lowDigit] at hD
    omega
  have hDbounds : 13≤D ∧ D≤16 := by omega
  have hqD : D/10=1 := by omega
  have hRlinear : R=6+4*c+2*b+d := by
    have e1 := Nat.mod_add_div D 10
    have e2 := Nat.mod_add_div (D+d) 10
    rw [hqD] at e1
    rw [hDback] at e2
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hR
    omega
  have hRbounds : 6≤R ∧ R≤13 := by omega
  have hv : v<2 := by omega
  have hfour : (4+v)%10=4+v := Nat.mod_eq_of_lt (by omega)
  simp only [SevenColumn.lowDigit,Nat.add_zero] at hS
  rw [hfour] at hS
  have hc1 : c=1 := by
    by_cases hc0 : c=0
    · have hRsmall : R<10 := by omega
      rw [Nat.mod_eq_of_lt hRsmall] at hS
      omega
    · omega
  have hR10 : 10≤R := by omega
  have hv1 : v=1 := by omega
  have hqR : R/10=1 := by omega
  have eR := Nat.mod_add_div R 10
  rw [hqR] at eR
  have hb1 : b=1 := by omega
  have hRcases : R=12 ∨ R=13 := by omega
  exact ⟨hc1,hv1,by omega,hb1,by omega,hRcases⟩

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
  rcases hcases with hC7 | hC8
  · have hB7 : B=lowDigit 7 0+lowDigit 7 c := by
      simpa only [hC7] using hB
    obtain ⟨hc1,hv0,hseven⟩ :=
      earlier_fifth_successor_cases c b d n B D R v S
        hc hb hd hn hB7 hD hDback hR hK hS hterminal
    have hRsmall : R=3 ∨ R=4 :=
      hseven.elim (fun h => Or.inl h.2.2.1)
        (fun h => Or.inr h.2.2.1)
    have hRcarry : carry R 0=v := by
      rcases hRsmall with hR3 | hR4
      · simpa only [hR3,hv0] using
          (show carry 3 0=0 from by decide +kernel)
      · simpa only [hR4,hv0] using
          (show carry 4 0=0 from by decide +kernel)
    refine ⟨?_,hc1,?_,hRcarry,Or.inl ⟨hv0,hRsmall⟩⟩
    · simpa only [hv0,Nat.add_zero] using hC7
    · simpa only [hC7] using
        (show carry 7 0=0 from by decide +kernel)
  · have hB8 : B=lowDigit 8 0+lowDigit 8 c := by
      simpa only [hC8] using hB
    obtain ⟨hc1,hv1,_hB17,_hb1,_hD16,hRlarge⟩ :=
      eight_successor_cases B D R v S c b d n
        hc hb hd hn hB8 hD hDback hR hK hS hterminal
    have hRcarry : carry R 0=v := by
      rcases hRlarge with hR12 | hR13
      · simpa only [hR12,hv1] using
          (show carry 12 0=1 from by decide +kernel)
      · simpa only [hR13,hv1] using
          (show carry 13 0=1 from by decide +kernel)
    refine ⟨?_,hc1,?_,hRcarry,Or.inr ⟨hv1,hRlarge⟩⟩
    · simpa only [hv1] using hC8
    · simpa only [hC8] using
        (show carry 8 0=0 from by decide +kernel)

#print axioms earlier_fifth_terminal_sixth_lift
end Actual196C2BOneEarlierFifthTerminalLift
