import P196.DigitCarry.RunDynamics.BandBudgets.Returns

/-! The exact even-base corollary of REPORT220 Theorem4, obtained from
the already proved all-base bulk return arithmetic. -/

namespace PaperBandBudgets

open PaperBulkArithmetic

theorem double_denominator (h r : Nat) : denominator (2*h) (2*r)=h/Nat.gcd r h := by
  unfold denominator
  rw [Nat.gcd_mul_left,Nat.mul_div_mul_left h (Nat.gcd h r) (by decide : 0<2),Nat.gcd_comm]

theorem even_base_interior (b r : Nat) (hb : 2≤b) (he : b%2=0)
    (hr : 0<r) (hh : r<b-1) : Interior b (2*r) ∧ (b-1)%2=1 := by
  have ho : (b-1)%2=1 := by omega
  refine ⟨⟨by omega,?_,?_⟩,ho⟩
  · unfold modulus
    omega
  · omega

theorem even_base_phase (b r : Nat) (hb : 2≤b) (hr : r<b-1) :
    phase b (2*r)=2*((2*r)%(b-1)) := by
  have _ := hb
  by_cases hl : 2*r<b-1
  · rw [phase,if_pos hl,Nat.mod_eq_of_lt hl]
  · have hs : b-1≤2*r := by omega
    have hh : 2*r-(b-1)<b-1 := by omega
    have hm : (2*r)%(b-1)=2*r-(b-1) := by
      calc
        (2*r)%(b-1)=((b-1)+(2*r-(b-1)))%(b-1) := by rw [Nat.add_sub_of_le hs]
        _=2*r-(b-1) := by rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hh]
    rw [phase,if_neg hl,hm]

/-- The primitive period is exactly `ord_(h/gcd(r,h))(2)`, and every
return time is a multiple of it. The fixed endpoints are separate. -/
theorem even_base_exact_period (b r : Nat) (hb : 2≤b) (he : b%2=0)
    (hr : 0<r) (hh : r<b-1) :
    let p := orderTwo ((b-1)/Nat.gcd r (b-1))
    0<p ∧ Path b (2*r) (2*r) p ∧
      (∀ m, Path b (2*r) (2*r) m ↔ p∣m) ∧
      ∀ m, 0<m → Path b (2*r) (2*r) m → p≤m := by
  obtain ⟨hI,ho⟩ := even_base_interior b r hb he hr hh
  have hM : modulus b=2^1*(b-1) := rfl
  have hP : Periodic b (2*r) :=
    (periodic_iff_two_part b (2*r) 1 (b-1) hb hI hM ho).mpr ⟨r,rfl⟩
  have hd : denominator (modulus b) (2*r)=(b-1)/Nat.gcd r (b-1) := double_denominator (b-1) r
  have hp := primitive_labeled_period b (2*r) 1 (b-1) hb hI hM ho hP
  rw [hd] at hp
  refine ⟨hp.1,hp.2.1,?_,hp.2.2⟩
  intro m
  have hm := labeled_return_divisibility b (2*r) 1 (b-1) hb hI hM ho hP m
  rwa [hd] at hm

theorem even_base_fixed_endpoints (b : Nat) (hb : 2≤b) :
    phase b 0=0 ∧ phase b (2*(b-1))=2*(b-1) := by
  have h0 : 0<b-1 := by omega
  have h1 : ¬2*(b-1)<b-1 := by omega
  constructor
  · rw [phase,if_pos h0]
  · rw [phase,if_neg h1]
    congr 1
    omega

#print axioms PaperBandBudgets.even_base_phase
#print axioms PaperBandBudgets.even_base_exact_period
#print axioms PaperBandBudgets.even_base_fixed_endpoints

end PaperBandBudgets
