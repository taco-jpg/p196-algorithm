import P196.Foundations.LychrelDigitSums

namespace P196.Research.TwoDoubleGrowthPort
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem p_bound (x a p : Nat) (ha : a ≤ 1)
    (hp : p=(x+1)%10+(12+a)%10) : p ≤ 12 := by
  have hm := Nat.mod_lt (x+1) (by decide : 0<10)
  have hs : a=0 ∨ a=1 := by omega
  rcases hs with rfl | rfl <;> simp only [Nat.reduceAdd,Nat.reduceMod] at hp <;> omega

private theorem finite_ports : ∀ (p : Fin 13) (b : Fin 2),
    (p.val%10+(2+(p.val+b.val)/10)%10=4 → p.val=2 ∨ p.val=11) ∧
    (p.val%10+(2+(p.val+b.val)/10)%10=6 → p.val=4) ∧
    (p.val%10+(2+(p.val+b.val)/10)%10=9 → p.val=7) := by decide

private theorem ports (p b u : Nat) (hp : p ≤ 12) (hb : b ≤ 1)
    (hu : u=p%10+(2+(p+b)/10)%10) :
    (u=4 → p=2 ∨ p=11) ∧ (u=6 → p=4) ∧ (u=9 → p=7) := by
  have h := finite_ports ⟨p,Nat.lt_succ_of_le hp⟩ ⟨b,Nat.lt_succ_of_le hb⟩
  simpa only [← hu] using h

private theorem output_bounds (p y b v : Nat) (hb : b ≤ 1)
    (hv : v=(y+p/10)%10+(p+b)%10) :
    ((p=2 ∨ p=11) → v ≤ 12) ∧ (p=4 → 4 ≤ v) ∧ (p=7 → 7 ≤ v) := by
  have hm := Nat.mod_lt (y+p/10) (by decide : 0<10)
  have hs : b=0 ∨ b=1 := by omega
  constructor
  · intro hp
    rcases hp with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hv hm <;> omega
  constructor
  · intro hp; subst p
    rcases hs with rfl | rfl <;> simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hv <;> omega
  · intro hp; subst p
    rcases hs with rfl | rfl <;> simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hv <;> omega

theorem same_two_double_growth_port (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hWV : W=V+1) (hi : i+1<V)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ j, j<V+1 → nextColumns A V j=P j)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hAi : A i=12) (hAl : carry A (i+1)=1)
    (hPi : P i=2) (hPl : carry P (i+1)=0) :
    (U (i+1)=4 → (P (i+1)=2 ∨ P (i+1)=11) ∧ U (i+2)≤12) ∧
    (U (i+1)=6 → P (i+1)=4 ∧ 4≤U (i+2)) ∧
    (U (i+1)=9 → P (i+1)=7 ∧ 7≤U (i+2)) := by
  have hiW : i+1<W := by omega
  have hi2W : i+2<W := by omega
  have ab := row_bit A V (V-(i+1)) hA (Nat.sub_le V (i+1))
  have pb := row_bit P W (W-(i+2)) hP (Nat.sub_le W (i+2))
  have p1emit : P (i+1)=(A (i+1)+1)%10+(12+carry A (V-(i+1)))%10 := by
    simpa only [hAP (i+1) (Nat.lt.step hi),hAi,hAl] using row_grow A V i hA hi hGrowA
  have p1bound := p_bound _ _ _ ab p1emit
  have ph1 := row_high P W (i+1) hP hiW
  change carry P (W-(i+1))=(P (i+1)+carry P (W-(i+2)))/10 at ph1
  have u1emit : U (i+1)=P (i+1)%10+(2+(P (i+1)+carry P (W-(i+2)))/10)%10 := by
    rw [← ph1]
    simpa only [hPU (i+1) (Nat.lt.step hiW),hPi,hPl,Nat.add_zero] using row_grow P W i hP hiW hGrowP
  have pl2 : carry P (i+2)=P (i+1)/10 := by
    simpa only [hPl,Nat.add_zero] using row_low P (i+1)
  have u2emit : U (i+2)=(P (i+2)+P (i+1)/10)%10+(P (i+1)+carry P (W-(i+2)))%10 := by
    simpa only [hPU (i+2) (Nat.lt.step hi2W),pl2] using row_grow P W (i+1) hP hi2W hGrowP
  have hPorts := ports _ _ _ p1bound pb u1emit
  have hOut := output_bounds _ _ _ _ pb u2emit
  constructor
  · intro h; have hp := hPorts.1 h; exact ⟨hp,hOut.1 hp⟩
  constructor
  · intro h; have hp := hPorts.2.1 h; exact ⟨hp,hOut.2.1 hp⟩
  · intro h; have hp := hPorts.2.2 h; exact ⟨hp,hOut.2.2 hp⟩

#print axioms same_two_double_growth_port
end P196.Research.TwoDoubleGrowthPort
