import Std
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace W20ScalarT240.Terminal23EightTenElevenPriorFive
private theorem repair_index (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤31) :
    b+s<239 ∧ b+s<240 ∧ (b+s)%80≠45 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem repair_length_six (Q : List Nat) (width : Nat)
    (hlen : Q.length=width) (hw6 : 6≤width) : 6≤Q.length := by
  simpa only [hlen] using hw6

private theorem repair_bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  omega

private theorem repair_one_prior (q r z u k l p : Nat)
    (ht : (q=6 ∧ z=13 ∧ k=0) ∨ (q=15 ∧ z=17 ∧ k=1))
    (hf : (k=0 ∧ r=4 ∧ u=1 ∧ l=1) ∨
      (k=0 ∧ r=13 ∧ u=6 ∧ l=0) ∨
      (k=1 ∧ r=4 ∧ u=11 ∧ l=1) ∨
      (k=1 ∧ r=13 ∧ u=16 ∧ l=0))
    (hm : (z=13 ∧ p=3) ∨ (z=17 ∧ p=7)) (hu : u=1) : p=3 := by
  rcases ht with low | high <;>
    rcases hf with one | two | three | four <;>
    rcases hm with three | seven <;> omega

private theorem repair_fourth_histories (q r z u k l p : Nat)
    (ht : (q=6 ∧ z=13 ∧ k=0) ∨ (q=15 ∧ z=17 ∧ k=1))
    (hf : (k=0 ∧ r=4 ∧ u=1 ∧ l=1) ∨
      (k=0 ∧ r=13 ∧ u=6 ∧ l=0) ∨
      (k=1 ∧ r=4 ∧ u=11 ∧ l=1) ∨
      (k=1 ∧ r=13 ∧ u=16 ∧ l=0))
    (hm : (z=13 ∧ p=3) ∨ (z=17 ∧ p=7)) (hu : u≠1) :
    (q=6 ∧ r=13 ∧ z=13 ∧ u=6 ∧ k=0 ∧ l=0 ∧ p=3) ∨
      (q=15 ∧ r=4 ∧ z=17 ∧ u=11 ∧ k=1 ∧ l=1 ∧ p=7) ∨
      (q=15 ∧ r=13 ∧ z=17 ∧ u=16 ∧ k=1 ∧ l=0 ∧ p=7) := by
  rcases ht with low | high <;>
    rcases hf with one | two | three | four <;>
    rcases hm with three | seven <;> omega

private theorem repair_large_prior (q r z u k l p : Nat)
    (hh : (q=6 ∧ r=13 ∧ z=13 ∧ u=6 ∧ k=0 ∧ l=0 ∧ p=3) ∨
      (q=15 ∧ r=4 ∧ z=17 ∧ u=11 ∧ k=1 ∧ l=1 ∧ p=7) ∨
      (q=15 ∧ r=13 ∧ z=17 ∧ u=16 ∧ k=1 ∧ l=0 ∧ p=7)) (hu : u=11 ∨ u=16) : p=7 := by
  rcases hh with low | middle | high <;> rcases hu with eleven | sixteen <;> omega

private theorem repair_fifth_sixteen_upper (u s v k : Nat)
    (hh : (u=6 ∧ s=7 ∧ v=3 ∧ k=1) ∨
      (u=6 ∧ s=16 ∧ v=8 ∧ k=0) ∨
      (u=11 ∧ s=7 ∧ v=13 ∧ k=0) ∨
      (u=11 ∧ s=16 ∧ v=17 ∧ k=1) ∨
      (u=16 ∧ s=7 ∧ v=3 ∧ k=0) ∨
      (u=16 ∧ s=16 ∧ v=7 ∧ k=1)) (hu : u=16) : v≤7 := by
  rcases hh with one | two | three | four | five | six <;> omega

#print axioms repair_index
#print axioms repair_length_six
#print axioms repair_bit
#print axioms repair_one_prior
#print axioms repair_fourth_histories
#print axioms repair_large_prior
#print axioms repair_fifth_sixteen_upper
end W20ScalarT240.Terminal23EightTenElevenPriorFive

namespace W20ScalarT240.Terminal23EightTenNinePriorFive
private theorem repair_index (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤31) :
    b+s<239 ∧ b+s<240 ∧ (b+s)%80≠45 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem repair_length_six (Q : List Nat) (width : Nat)
    (hlen : Q.length=width) (hw6 : 6≤width) : 6≤Q.length := by
  simpa only [hlen] using hw6

private theorem repair_bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  omega

private theorem repair_one_prior (q r z u k l p : Nat)
    (ht : (q=6 ∧ z=13 ∧ k=0) ∨ (q=15 ∧ z=17 ∧ k=1))
    (hf : (k=0 ∧ r=4 ∧ u=1 ∧ l=1) ∨
      (k=0 ∧ r=13 ∧ u=6 ∧ l=0) ∨
      (k=1 ∧ r=4 ∧ u=11 ∧ l=1) ∨
      (k=1 ∧ r=13 ∧ u=16 ∧ l=0))
    (hm : (z=13 ∧ p=3) ∨ (z=17 ∧ p=7)) (hu : u=1) : p=3 := by
  rcases ht with low | high <;>
    rcases hf with one | two | three | four <;>
    rcases hm with three | seven <;> omega

private theorem repair_fourth_histories (q r z u k l p : Nat)
    (ht : (q=6 ∧ z=13 ∧ k=0) ∨ (q=15 ∧ z=17 ∧ k=1))
    (hf : (k=0 ∧ r=4 ∧ u=1 ∧ l=1) ∨
      (k=0 ∧ r=13 ∧ u=6 ∧ l=0) ∨
      (k=1 ∧ r=4 ∧ u=11 ∧ l=1) ∨
      (k=1 ∧ r=13 ∧ u=16 ∧ l=0))
    (hm : (z=13 ∧ p=3) ∨ (z=17 ∧ p=7)) (hu : u≠1) :
    (q=6 ∧ r=13 ∧ z=13 ∧ u=6 ∧ k=0 ∧ l=0 ∧ p=3) ∨
      (q=15 ∧ r=4 ∧ z=17 ∧ u=11 ∧ k=1 ∧ l=1 ∧ p=7) ∨
      (q=15 ∧ r=13 ∧ z=17 ∧ u=16 ∧ k=1 ∧ l=0 ∧ p=7) := by
  rcases ht with low | high <;>
    rcases hf with one | two | three | four <;>
    rcases hm with three | seven <;> omega

private theorem repair_large_prior (q r z u k l p : Nat)
    (hh : (q=6 ∧ r=13 ∧ z=13 ∧ u=6 ∧ k=0 ∧ l=0 ∧ p=3) ∨
      (q=15 ∧ r=4 ∧ z=17 ∧ u=11 ∧ k=1 ∧ l=1 ∧ p=7) ∨
      (q=15 ∧ r=13 ∧ z=17 ∧ u=16 ∧ k=1 ∧ l=0 ∧ p=7)) (hu : u=11 ∨ u=16) : p=7 := by
  rcases hh with low | middle | high <;> rcases hu with eleven | sixteen <;> omega

private theorem repair_fifth_sixteen_upper (u s v k : Nat)
    (hh : (u=6 ∧ s=5 ∧ v=2 ∧ k=1) ∨
      (u=6 ∧ s=14 ∧ v=7 ∧ k=0) ∨
      (u=11 ∧ s=5 ∧ v=12 ∧ k=0) ∨
      (u=11 ∧ s=14 ∧ v=16 ∧ k=1) ∨
      (u=16 ∧ s=5 ∧ v=2 ∧ k=0) ∨
      (u=16 ∧ s=14 ∧ v=6 ∧ k=1)) (hu : u=16) : v≤7 := by
  rcases hh with one | two | three | four | five | six <;> omega

#print axioms repair_index
#print axioms repair_length_six
#print axioms repair_bit
#print axioms repair_one_prior
#print axioms repair_fourth_histories
#print axioms repair_large_prior
#print axioms repair_fifth_sixteen_upper
end W20ScalarT240.Terminal23EightTenNinePriorFive

namespace W20ScalarT240.Terminal25TenFiveEarlier
private theorem repair_index (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤31) :
    b+s<239 ∧ b+s<240 ∧ (b+s)%80≠45 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem repair_length_six (Q : List Nat) (width : Nat)
    (hlen : Q.length=width) (hw6 : 6≤width) : 6≤Q.length := by
  simpa only [hlen] using hw6

private theorem repair_index_next (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤30) :
    (b+s+1)%240=b+(s+1) := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem repair_sixteen_upper_false (v : Nat)
    (hv : v=16) (hupper : v≤14) : False := by
  omega

private theorem repair_small_lower_false (v : Nat)
    (hv : v=1 ∨ v=6) (hlower : 8≤v) : False := by
  omega

private theorem repair_seven_quotient_zero (c : Nat)
    (hc : c≤1) : (7+c)/10=0 := by
  omega

#print axioms repair_index
#print axioms repair_length_six
#print axioms repair_index_next
#print axioms repair_sixteen_upper_false
#print axioms repair_small_lower_false
#print axioms repair_seven_quotient_zero
end W20ScalarT240.Terminal25TenFiveEarlier

namespace W20ScalarT240.Terminal25TenOneEarlier
private theorem repair_index (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤31) :
    b+s<239 ∧ b+s<240 ∧ (b+s)%80≠45 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem repair_length_six (Q : List Nat) (width : Nat)
    (hlen : Q.length=width) (hw6 : 6≤width) : 6≤Q.length := by
  simpa only [hlen] using hw6

private theorem repair_nine_from_lower (v : Nat)
    (hd : v=4 ∨ v=9) (hlower : 8≤v) : v=9 := by
  omega

#print axioms repair_index
#print axioms repair_length_six
#print axioms repair_nine_from_lower
end W20ScalarT240.Terminal25TenOneEarlier

namespace W20ScalarT240.Terminal31TenNineThirteenAForwardSixth
private theorem repair_index (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤31) :
    b+s<239 ∧ b+s<240 ∧ (b+s)%80≠45 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem repair_length_six (Q : List Nat) (width : Nat)
    (hlen : Q.length=width) (hw6 : 6≤width) : 6≤Q.length := by
  simpa only [hlen] using hw6

private theorem repair_width_six (width : Nat)
    (hw6 : 6≤width) (hnot : ¬7≤width) : width=6 := by
  omega

private theorem repair_tail27_false (z t : Nat)
    (hz : z=3 ∨ z=5 ∨ z=7)
    (ht : t=10 ∨ t=4 ∨ t=16) (he : z=t) : False := by
  omega

#print axioms repair_index
#print axioms repair_length_six
#print axioms repair_width_six
#print axioms repair_tail27_false
end W20ScalarT240.Terminal31TenNineThirteenAForwardSixth
