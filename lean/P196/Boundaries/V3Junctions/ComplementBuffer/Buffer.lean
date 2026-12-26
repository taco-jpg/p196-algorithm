import P196.Boundaries.V3Junctions.ComplementBuffer.Transport

/-! The concrete complementary V3 buffer and its actual odd boundary defect.
The buffer forces the required inlet after every bounded prefix. Exact word
preservation at an odd step still depends on that prefix's actual exit. -/
namespace V3ComplementBuffer.Buffer
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def buffer (t : Nat) : List Nat := dual (V t)
def oddTail (t c : Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 (buffer t) c).1
    (norm 10 (buffer t).reverse 1).1.reverse
def defect (t c : Nat) : List Nat :=
  ((buffer (t+1)).headD 0 - 1 + c) :: (buffer (t+1)).tail

private theorem buffer_reduce (t d : Nat) : buffer (t+d)=buffer (t%6+d) := by
  have h : (t+d)%6=(t%6+d)%6 := by omega
  simp only [buffer,V,h]

private theorem carry_reduce (t d : Nat) : rightCarry (t+d)=rightCarry (t%6+d) := by
  have h : (t+d)%6=(t%6+d)%6 := by omega
  simp only [rightCarry,h]

theorem buffer_exit_finite : ∀ t : Fin 6, ∀ c : Fin 2,
    (norm 10 (buffer t.val) c.val).2=1-rightCarry t.val := by decide +kernel

theorem buffer_forces_exit (t : Nat) (P : List Nat)
    (hP : ∀ v ∈ P, v≤18) :
    lowCarry t (P++buffer t)=1-rightCarry t := by
  have hc := norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le
  have hb := buffer_reduce t 0
  have hr := carry_reduce t 0
  simp only [Nat.add_zero] at hb hr
  unfold lowCarry
  rw [norm_append,hb,hr]
  exact buffer_exit_finite ⟨t%6,Nat.mod_lt _ (by decide)⟩
    ⟨(norm 10 P (mwcU 10 (B t) (U t))).2,Nat.lt_succ_of_le hc⟩

theorem buffer_opposition (t : Nat) (P R : List Nat)
    (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ R, v≤18) :
    lowCarry t ((P++buffer t)++dual R)+highCarry t R=1 :=
  actual_opposition t (P++buffer t) R hR (buffer_forces_exit t P hP)

private theorem odd_data : ∀ t : Fin 6, ∀ c d : Fin 2, t.val%2=1 →
    (norm 10 (buffer t.val).reverse 1).2=1 ∧
    oddTail t.val c.val=defect t.val c.val ∧
    (defect t.val c.val=buffer (t.val+1) ↔ c.val=1) ∧
    (norm 10 (defect t.val c.val) d.val).2=1-rightCarry (t.val+1) := by
  decide +kernel

private theorem odd_data_actual (t c d : Nat)
    (ht : t%2=1) (hc : c≤1) (hd : d≤1) :
    (norm 10 (buffer t).reverse 1).2=1 ∧ oddTail t c=defect t c ∧
    (defect t c=buffer (t+1) ↔ c=1) ∧
    (norm 10 (defect t c) d).2=1-rightCarry (t+1) := by
  have hb0 := buffer_reduce t 0
  simp only [Nat.add_zero] at hb0
  have hb1 := buffer_reduce t 1
  have hr1 := carry_reduce t 1
  have htm : (t%6)%2=1 := by omega
  have h := odd_data ⟨t%6,Nat.mod_lt _ (by decide)⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ ⟨d,Nat.lt_succ_of_le hd⟩ htm
  simpa only [oddTail,defect,hb0,hb1,hr1] using h

private theorem right_exit_zero (t : Nat) (R : List Nat)
    (ht : t%2=1) (hR : ∀ v ∈ R, v≤18)
    (hport : capPort t R=V (t+1)) : exitLow t R=0 := by
  have he : capIn t R≤1 := by unfold capIn; omega
  have hf := norm_carry_le_one 10 (by decide) R (capIn t R) hR he
  have hp : rightPort t (exitLow t R)=V (t+1) := by
    simpa only [capPort,ht,if_true,exitLow] using hport
  exact (odd_port_arithmetic t (exitLow t R) 0 ht hf (by decide)).2.mp hp

/-- Complete odd prefix update after a genuine V port. The one possibly
changed buffer coefficient is written in terms of the actual earlier carry. -/
theorem odd_buffer_transport (t : Nat) (P R : List Nat)
    (ht : t%2=1) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ R, v≤18)
    (hport : capPort t R=V (t+1)) :
    oddPrefix t (P++buffer t) R = leftOdd t P 1 ++ defect t (lowCarry t P) := by
  have hc := norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le
  change lowCarry t P≤1 at hc
  have hD := odd_data_actual t (lowCarry t P) 0 ht hc (by decide)
  have hf := right_exit_zero t R ht hR hport
  unfold oddPrefix
  rw [hf]
  simp only [Nat.sub_zero]
  unfold leftOdd
  simp only [List.reverse_append,norm_append,hD.1,List.reverse_append]
  rw [List.zipWith_append (by simp [norm_length])]
  change leftOdd t P 1 ++ oddTail t (lowCarry t P) = _
  rw [hD.2.1]
  rfl

/-- Exact full-buffer preservation, not merely preservation of its final
carry, is equivalent to the actual outside-prefix exit being one. -/
theorem odd_buffer_exact_iff (t : Nat) (P R : List Nat)
    (ht : t%2=1) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ R, v≤18)
    (hport : capPort t R=V (t+1)) :
    oddPrefix t (P++buffer t) R = leftOdd t P 1 ++ buffer (t+1) ↔ lowCarry t P=1 := by
  have hc := norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le
  change lowCarry t P≤1 at hc
  rw [odd_buffer_transport t P R ht hP hR hport,List.append_cancel_left_eq]
  exact (odd_data_actual t (lowCarry t P) 0 ht hc (by decide)).2.2.1

private theorem odd_bound (t d : Nat) (P : List Nat) : ∀ v ∈ leftOdd t P d, v≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P (mwcU 10 (B t) (U t)) v hv
    omega
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P.reverse d v (List.mem_reverse.mp hv)
    omega

/-- Even when the first buffer coefficient changes, its actual next exit
still matches the complementary V carry for this one step. -/
theorem odd_buffer_next_exit (t : Nat) (P R : List Nat)
    (ht : t%2=1) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ R, v≤18)
    (hport : capPort t R=V (t+1)) :
    lowCarry (t+1) (oddPrefix t (P++buffer t) R)=1-rightCarry (t+1) := by
  have hc := norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le
  change lowCarry t P≤1 at hc
  have hh := norm_carry_le_one 10 (by decide) (leftOdd t P 1) _ (odd_bound _ _ _)
    (background_hyp (t+1) (leftOdd t P 1) (odd_bound _ _ _)).cU_le
  rw [odd_buffer_transport t P R ht hP hR hport]
  unfold lowCarry
  rw [norm_append]
  exact (odd_data_actual t (lowCarry t P)
    (norm 10 (leftOdd t P 1) (mwcU 10 (B (t+1)) (U (t+1)))).2 ht hc hh).2.2.2

#print axioms buffer_exit_finite
#print axioms buffer_forces_exit
#print axioms buffer_opposition
#print axioms odd_buffer_transport
#print axioms odd_buffer_exact_iff
#print axioms odd_buffer_next_exit
end V3ComplementBuffer.Buffer
