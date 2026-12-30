import P196.Boundaries.UniformCaps.NeutralNineCap.EightBulkTail914

/-! The missing penultimate-one branch of the actual eight-band root.
The first suffix projection agrees symbolically with the checked
penultimate-ten projection away from coefficient9. RootTenGate's finite
certificates are reused unchanged; Tail914 supplies the exceptional case.
No finite table, cap census or modified returning family is introduced.
-/
namespace NeutralNineCap.EightBulkRootOne
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Both possible actual prefix carries are retained. -/
theorem opening_tail_one_eq_ten (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h9 : a≠9) :
    evenTail [a,1,4] c 1 0=evenTail [a,10,4] c 1 0 := by
  by_cases hs : a<9
  · have he : (a+c)/10=0 := by omega
    have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
    have hm1 : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,he,hm,hm1,Nat.add_comm]
  · have ha10 : 10≤a := by omega
    have he : (a+c)/10=1 := by omega
    have hm : (a+1)%10=a%10+1 := by omega
    simp [evenTail,digits,exitCarry,he,hm,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    omega

/-- Complete actual first-five-edge consumer, at arbitrary width.
The full source has arbitrary prefix P. No intermediate cap rows are
identified, and every propagated carry is that of the same physical row. -/
theorem returning_right_cap_full_root_one_options (k : Nat)
    (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hroot : word 0++R 0=P++[a,1,4]) :
    a∈[1,3,5,10,12,14] := by
  by_cases h9 : a=9
  · subst a
    exact False.elim
      ((EightBulkTail914.returning_right_cap_full_root_not_tail914
        k R hk h P) hroot)
  by_cases hgood : a∈[1,3,5,10,12,14]
  · exact hgood
  apply False.elim
  have h0 := existingEight914OpeningEdge k R hk h 0 (by decide)
  have h1 := existingEight914OpeningEdge k R hk h 1 (by decide)
  have h2 := existingEight914OpeningEdge k R hk h 2 (by decide)
  have h3 := existingEight914OpeningEdge k R hk h 3 (by decide)
  have h4 := existingEight914OpeningEdge k R hk h 4 (by decide)
  have hb0 : bounded (P++[a,1,4]) := by rw [←hroot]; exact h0.1
  have hab : a≤18 := hb0 a (by simp)
  let af : Fin 19 := ⟨a,by omega⟩
  have hw0 := existingEight914EvenWindow 0 (word 0++R 0) (word 1++R 1)
    (Or.inl rfl) h0
  rw [hroot] at hw0
  have hc0 : ∀ c : Fin 2, Good RootTenGate.bad1 5
      (evenTail [a,1,4] c.val 1 0) := by
    intro c
    rw [opening_tail_one_eq_ten a c.val hab (by omega) h9]
    exact RootTenGate.check0 af c hgood
  have ht1 := even_step P [a,1,4] (word 1++R 1) 1 1 0 9 5
    (by decide) hb0 (by simp) (by simpa using hw0) RootTenGate.bad1 hc0
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hc1 := RootTenGate.check1 S hS
  have hw1 := existingEight914OddWindow 1 (word 1++R 1) (word 2++R 2)
    (Or.inl rfl) h1
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by rw [←hX1]; exact h1.1
  have ht2 := odd_step P1 S (word 2++R 2) 0 5 (by decide) hb1
    (by simpa using hw1) RootTenGate.bad2 hc1.2
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := RootTenGate.check2 S hS
  have hw2 := existingEight914EvenWindow 2 (word 2++R 2) (word 3++R 3)
    (Or.inr (Or.inl rfl)) h2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by rw [←hX2]; exact h2.1
  have ht3 := even_step P2 S (word 3++R 3) 1 1 0 9 2
    (by decide) hb2 hc2.1 (by simpa using hw2) RootTenGate.bad3 hc2.2
  obtain ⟨S,hS,P3,hX3⟩ := ht3
  have hc3 := RootTenGate.check3 S hS
  have hw3 := existingEight914OddWindow 3 (word 3++R 3) (word 4++R 4)
    (Or.inr rfl) h3
  rw [hX3] at hw3
  have hb3 : bounded (P3++S) := by rw [←hX3]; exact h3.1
  have ht4 := odd_step P3 S (word 4++R 4) 0 2 (by decide) hb3
    (by simpa using hw3) RootTenGate.bad4 hc3.2
  obtain ⟨S,hS,P4,hX4⟩ := ht4
  have hc4 := RootTenGate.check4 S hS
  have hw4 := existingEight914EvenWindow 4 (word 4++R 4) (word 5++R 5)
    (Or.inr (Or.inr rfl)) h4
  rw [hX4] at hw4
  have hb4 : bounded (P4++S) := by rw [←hX4]; exact h4.1
  have ht5 := even_step P4 S (word 5++R 5) 1 0 4 9 5
    (by decide) hb4 hc4.1 (by simpa using hw4) RootTenGate.bad5 hc4.2
  obtain ⟨S,hS,_,_⟩ := ht5
  exact List.not_mem_nil hS

/-- The restriction for a suffix contained in the free cap. -/
theorem returning_right_cap_root_one_options (k : Nat)
    (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hroot : R 0=P++[a,1,4]) :
    a∈[1,3,5,10,12,14] := by
  apply returning_right_cap_full_root_one_options k R hk h (word 0++P) a
  rw [hroot,List.append_assoc]

/-- The two penultimate branches share one necessary third coefficient
alphabet. This is an arbitrary-width constraint, not a cap witness. -/
theorem returning_right_cap_root_third_options (k : Nat)
    (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a x : Nat) (hroot : R 0=P++[a,x,4]) :
    a∈[1,3,5,10,12,14] := by
  have hx := EightBulkTail.returning_right_cap_root_penultimate_options
    k R hk h (P++[a]) x 4
    (by simpa only [List.append_assoc,List.singleton_append] using hroot)
  rcases hx with rfl|rfl
  · exact returning_right_cap_root_one_options k R hk h P a hroot
  · exact EightBulkTail.returning_right_cap_root_ten_options k R hk h P a hroot

#print axioms opening_tail_one_eq_ten
#print axioms returning_right_cap_full_root_one_options
#print axioms returning_right_cap_root_one_options
#print axioms returning_right_cap_root_third_options
end NeutralNineCap.EightBulkRootOne
