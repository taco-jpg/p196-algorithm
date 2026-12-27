import P196.NeutralNineCap.EightBulkNineIntervalExactProfile

/-!
SOURCE ONLY, UNCOMPILED.

Exceptional interior nines in the actual phase-six profile force two
extremal neighbors. The same odd phase-five edge then has only the exact
predecessor fibers proved below. This supplies actual phase-five exit
synchronization at such an interior nine. No interval occurrence,
endpoint synchronization, spatial period, or return exclusion is claimed.
-/
namespace NeutralNineCap.EightBulkNineIntervalExceptionalPredecessor

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkOddEighteenPredecessor
open NeutralNineCap.EightBulkNineIntervalExactProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem zero_nine_zero_scalar
    (a b c l h p q r s : Nat)
    (_ha : a<=18) (_hb : b<=18) (_hc : c<=18)
    (_hl : l<=1) (_hh : h<=1)
    (_lo0 : p=(a+l)/10) (_lo1 : r=(b+p)/10)
    (_hi1 : q=(b+s)/10) (_hi2 : s=(c+h)/10)
    (_e0 : (a+l)%10+(a+q)%10=0)
    (_e1 : (b+p)%10+(b+s)%10=9)
    (_e2 : (c+r)%10+(c+h)%10=0) :
    l=0 ∧ h=0 ∧ b=4 ∧ q=0 ∧ r=0 ∧
      ((a=0 ∧ c=10) ∨ (a=10 ∧ c=0)) := by
  have hp : p=0 ∨ p=1 := by omega
  have hs : s=0 ∨ s=1 := by omega
  rcases hp with hp | hp <;> rcases hs with hs | hs <;> omega

private theorem eighteen_nine_eighteen_scalar
    (a b c l h p q r s : Nat)
    (_ha : a<=18) (_hb : b<=18) (_hc : c<=18)
    (_hl : l<=1) (_hh : h<=1)
    (_lo0 : p=(a+l)/10) (_lo1 : r=(b+p)/10)
    (_hi1 : q=(b+s)/10) (_hi2 : s=(c+h)/10)
    (_e0 : (a+l)%10+(a+q)%10=18)
    (_e1 : (b+p)%10+(b+s)%10=9)
    (_e2 : (c+r)%10+(c+h)%10=18) :
    l=1 ∧ h=1 ∧ b=14 ∧ q=1 ∧ r=1 ∧
      ((a=8 ∧ c=18) ∨ (a=18 ∧ c=8)) := by
  have hp : p=0 ∨ p=1 := by omega
  have hs : s=0 ∨ s=1 := by omega
  rcases hp with hp | hp <;> rcases hs with hs | hs <;> omega

private theorem normalized_nine_neighbors
    (i d c a b : Nat) (_hi : 0<i) (_hd : d<=9) (_hc : c<=1)
    (middle : 9=(if i%2=0 then d else 9-d)+9*c)
    (before : a=(if (i-1)%2=0 then d else 9-d)+9*c)
    (after : b=(if (i+1)%2=0 then d else 9-d)+9*c) :
    (a=0 ∧ b=0) ∨ (a=18 ∧ b=18) := by
  by_cases even : i%2=0
  · have previous_odd : ¬(i-1)%2=0 := by omega
    have next_odd : ¬(i+1)%2=0 := by omega
    simp only [if_pos even] at middle
    simp only [if_neg previous_odd] at before
    simp only [if_neg next_odd] at after
    omega
  · have previous_even : (i-1)%2=0 := by omega
    have next_even : (i+1)%2=0 := by omega
    simp only [if_neg even] at middle
    simp only [if_pos previous_even] at before
    simp only [if_pos next_even] at after
    omega

/-- The normalized parameter need not be assumed interior. If an actual
phase-six coefficient is nine strictly inside the supplied interval,
the SAME phase-five exits coincide, and its predecessor coefficient is
four or fourteen. Every scan is attached to the same returning history. -/
theorem returning_phase_six_interior_nine_phase_five_sync
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18)
    (hnine : cell (fullRow k R 7) (8+r+1)=9) :
    ∀ i, 0<i → i<n →
      cell (fullRow k R 6) (8+r+i)=9 →
      highAt (fullRow k R 5) (rightFrameAt 5).highIn (8+r+i)=
        lowAt (fullRow k R 5) (rightFrameAt 5).lowIn (8+r+i+1) ∧
      (cell (fullRow k R 5) (8+r+i)=4 ∨
        cell (fullRow k R 5) (8+r+i)=14) := by
  have profile_result :=
    returning_phase_eight_eighteen_interval_nine_exact_profile
      k R hk h r n hn hmargin hrun hnine
  rcases profile_result.2 with ⟨d,hd,profile⟩
  intro i hi hin nine
  have previous := profile (i-1) (by omega)
  have middle := profile i (by omega)
  have following := profile (i+1) (by omega)
  have transparent := middle.2.2 nine
  let C := lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1)
  have edge6 : Accept (rightFrameAt 6) (fullRow k R 6) (fullRow k R 7) :=
    existingEighteenEdge k R hk h 6
  have cbit : C<=1 := by
    exact existingEighteenLowBound (fullRow k R 6) edge6.1
      (rightFrameAt 6).lowIn (8+r+i+1) (low_in_le 6)
  have previous_index : 8+r+(i-1)+1=8+r+i := by omega
  have following_index : 8+r+(i+1)=8+r+i+1 := by omega
  have following_carry :
      lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+(i+1)+1)=C := by
    rw [← following.1,following_index]
    exact transparent.2
  have previous_value :
      cell (fullRow k R 6) (8+r+(i-1))=
        (if (i-1)%2=0 then d else 9-d)+9*C := by
    rw [previous.2.1,previous_index,transparent.1]
  have middle_value : 9=(if i%2=0 then d else 9-d)+9*C := by
    simpa only [C,nine] using middle.2.1
  have following_value :
      cell (fullRow k R 6) (8+r+(i+1))=
        (if (i+1)%2=0 then d else 9-d)+9*C := by
    rw [following.2.1,following_carry]
  have neighbor_cases := normalized_nine_neighbors i d C
    (cell (fullRow k R 6) (8+r+(i-1)))
    (cell (fullRow k R 6) (8+r+(i+1)))
    hi hd cbit middle_value previous_value following_value
  let j := 8+r+i
  have left_index : 8+r+(i-1)=j-1 := by dsimp only [j]; omega
  have right_index : 8+r+(i+1)=j+1 := by dsimp only [j]; omega
  have neighbors :
      (cell (fullRow k R 6) (j-1)=0 ∧ cell (fullRow k R 6) (j+1)=0) ∨
      (cell (fullRow k R 6) (j-1)=18 ∧ cell (fullRow k R 6) (j+1)=18) := by
    simpa only [left_index,right_index] using neighbor_cases
  have central_nine : cell (fullRow k R 6) j=9 := by
    simpa only [j] using nine
  have edge5 : Accept (rightFrameAt 5) (fullRow k R 5) (fullRow k R 6) :=
    existingEighteenEdge k R hk h 5
  have hlen (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have hw : (word u).length=8 := (existingEighteenPorts u).1
    have hr := existingEighteenWidth k R hk h u
    simp only [fullRow,List.length_append,hw,hr]
  have jpositive : 0<j-1 := by dsimp only [j]; omega
  have jroom : j+1<8+(R 0).length := by dsimp only [j]; omega
  let A := fun t => cell (fullRow k R 5) t
  let L := fun t => lowAt (fullRow k R 5) (rightFrameAt 5).lowIn t
  let H := fun t => highAt (fullRow k R 5) (rightFrameAt 5).highIn t
  have lo0 : L j=(A (j-1)+L (j-1))/10 := by
    have step := existingEighteenLowSucc (fullRow k R 5)
      (rightFrameAt 5).lowIn (j-1) (by rw [hlen]; omega)
    have index : j-1+1=j := by omega
    simpa only [A,L,index] using step
  have lo1 : L (j+1)=(A j+L j)/10 := by
    exact existingEighteenLowSucc (fullRow k R 5)
      (rightFrameAt 5).lowIn j (by rw [hlen]; omega)
  have hi1 : H j=(A j+H (j+1))/10 := by
    exact existingEighteenHighSucc (fullRow k R 5)
      (rightFrameAt 5).highIn j (by rw [hlen]; omega)
  have hi2 : H (j+1)=(A (j+1)+H (j+2))/10 := by
    have step := existingEighteenHighSucc (fullRow k R 5)
      (rightFrameAt 5).highIn (j+1) (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using step
  have abound : ∀ t, A t<=18 :=
    fun t => existingEighteenCellBound _ edge5.1 t
  have lbound : L (j-1)<=1 :=
    existingEighteenLowBound _ edge5.1 _ (j-1) (low_in_le 5)
  have hbound : H (j+2)<=1 :=
    existingEighteenHighBound _ edge5.1 _ (j+2) (existingEighteenFrameHigh 5)
  have output : ∀ t, t=j-1 ∨ t=j ∨ t=j+1 →
      cell (fullRow k R 6) t=(A t+L t)%10+(A t+H (t+1))%10 := by
    intro t ht
    have range : j-1<=t ∧ t<=j+1 := by
      rcases ht with ht | ht | ht <;> omega
    have crop : (rightFrameAt 5).targetLeft.length=0 := rfl
    have step := right_cap_interior_step 5 t
      (fullRow k R 5) (fullRow k R 6) edge5 (by omega)
      (by rw [hlen]; omega) (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    rw [if_neg (show ¬5%2=0 from by decide),crop,Nat.sub_zero] at step
    simpa only [A,L,H,cell] using step
  have e1 : (A j+L j)%10+(A j+H (j+1))%10=9 :=
    (output j (Or.inr (Or.inl rfl))).symm.trans central_nine
  change H j=L (j+1) ∧ (A j=4 ∨ A j=14)
  rcases neighbors with zero | eighteen
  · have e0 : (A (j-1)+L (j-1))%10+(A (j-1)+H j)%10=0 := by
      have result := (output (j-1) (Or.inl rfl)).symm.trans zero.1
      have index : j-1+1=j := by omega
      simpa only [index] using result
    have e2 : (A (j+1)+L (j+1))%10+(A (j+1)+H (j+2))%10=0 := by
      simpa only [Nat.add_assoc] using
        (output (j+1) (Or.inr (Or.inr rfl))).symm.trans zero.2
    rcases zero_nine_zero_scalar (A (j-1)) (A j) (A (j+1))
      (L (j-1)) (H (j+2)) (L j) (H j) (L (j+1)) (H (j+1))
      (abound _) (abound _) (abound _) lbound hbound lo0 lo1 hi1 hi2 e0 e1 e2
      with ⟨_,_,value,hq,hr,_⟩
    exact ⟨hq.trans hr.symm,Or.inl value⟩
  · have e0 : (A (j-1)+L (j-1))%10+(A (j-1)+H j)%10=18 := by
      have result := (output (j-1) (Or.inl rfl)).symm.trans eighteen.1
      have index : j-1+1=j := by omega
      simpa only [index] using result
    have e2 : (A (j+1)+L (j+1))%10+(A (j+1)+H (j+2))%10=18 := by
      simpa only [Nat.add_assoc] using
        (output (j+1) (Or.inr (Or.inr rfl))).symm.trans eighteen.2
    rcases eighteen_nine_eighteen_scalar (A (j-1)) (A j) (A (j+1))
      (L (j-1)) (H (j+2)) (L j) (H j) (L (j+1)) (H (j+1))
      (abound _) (abound _) (abound _) lbound hbound lo0 lo1 hi1 hi2 e0 e1 e2
      with ⟨_,_,value,hq,hr,_⟩
    exact ⟨hq.trans hr.symm,Or.inr value⟩

#print axioms returning_phase_six_interior_nine_phase_five_sync

end NeutralNineCap.EightBulkNineIntervalExceptionalPredecessor
