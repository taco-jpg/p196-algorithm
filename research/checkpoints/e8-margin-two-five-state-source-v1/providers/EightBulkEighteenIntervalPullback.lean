import P196.NeutralNineCap.EightBulkEvenNineBalance

/-!
SOURCE ONLY, UNCOMPILED. This module reuses the frozen two-endpoint nine-scan
provider and adds only the supplied-interval consequences. Both pending
providers must be compiled in a compatible context before this module.
No interval occurrence, coefficient uniformity in the nine branch, or
unconditional return exclusion is asserted.
-/
namespace NeutralNineCap.EightBulkEighteenIntervalPullback

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkOddEighteenPredecessor
open NeutralNineCap.EightBulkEvenNineBalance

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000


/-!
Supplied-interval extension. Adjacent predecessor pairs refer to the SAME
physical coefficient at their overlap. No interval occurrence is supplied.
-/

private theorem interval_constant_of_adjacent_equal
    (A : Nat → Nat) (n : Nat)
    (pairs : ∀ i, i+1<n → A (i+1)=A i) :
    ∀ i, i<n → A i=A 0 := by
  intro i
  induction i with
  | zero =>
      intro _
      rfl
  | succ i ih =>
      intro hi
      exact (pairs i (by omega)).trans (ih (by omega))

private theorem odd_interval_overlap
    (A L H : Nat → Nat) (n : Nat) (hn : 2<=n)
    (pairs : ∀ i, i+1<n →
      (A i=9 ∧ A (i+1)=9 ∧ L i=0 ∧ H (i+2)=0) ∨
      (A i=18 ∧ A (i+1)=18 ∧ L i=1 ∧ H (i+2)=1)) :
    ((∀ i, i<n → A i=9) ∧ L 0=0 ∧ H n=0) ∨
    ((∀ i, i<n → A i=18) ∧ L 0=1 ∧ H n=1) := by
  have equal_next : ∀ i, i+1<n → A (i+1)=A i := by
    intro i hi
    rcases pairs i hi with nine | eighteen
    · exact nine.2.1.trans nine.1.symm
    · exact eighteen.2.1.trans eighteen.1.symm
  have uniform := interval_constant_of_adjacent_equal A n equal_next
  have end_index : n-2+2=n := by omega
  have first := pairs 0 (by omega)
  have last := pairs (n-2) (by omega)
  rw [end_index] at last
  rcases first with nine | eighteen
  · left
    refine ⟨fun i hi => (uniform i hi).trans nine.1,nine.2.2.1,?_⟩
    rcases last with last_nine | last_eighteen
    · exact last_nine.2.2.2
    · have value : A (n-2)=9 := (uniform (n-2) (by omega)).trans nine.1
      omega
  · right
    refine ⟨fun i hi => (uniform i hi).trans eighteen.1,eighteen.2.2.1,?_⟩
    rcases last with last_nine | last_eighteen
    · have value : A (n-2)=18 := (uniform (n-2) (by omega)).trans eighteen.1
      omega
    · exact last_eighteen.2.2.2

private theorem even_interval_overlap
    (A L H : Nat → Nat) (n : Nat) (hn : 3<=n)
    (fibers : ∀ i, i+1<n →
      (A i=9 ∧ A (i+1)=9 ∧ A (i+2)=9 ∧ L i=0 ∧ H (i+3)=0) ∨
      (A i=9 ∧ A (i+1)=8 ∧ A (i+2)=9 ∧ L i=1 ∧ H (i+3)=1) ∨
      (A i=18 ∧ A (i+1)=18 ∧ A (i+2)=18)) :
    ((∀ i, i<=n → A i=9) ∧ L 0=0 ∧ H (n+1)=0) ∨
    (∀ i, i<=n → A i=18) := by
  have pure_pairs : ∀ i, i+1<n →
      (A i=9 ∧ A (i+1)=9 ∧ A (i+2)=9 ∧ L i=0 ∧ H (i+3)=0) ∨
      (A i=18 ∧ A (i+1)=18 ∧ A (i+2)=18) := by
    intro i hi
    rcases fibers i hi with nine | middle | eighteen
    · exact Or.inl nine
    · exfalso
      by_cases hzero : i=0
      · subst i
        have middle_eight : A 1=8 := middle.2.1
        have neighbor : A 1=9 ∨ A 1=18 := by
          rcases fibers 1 (by omega) with nine1 | middle1 | eighteen1
          · exact Or.inl nine1.1
          · exact Or.inl middle1.1
          · exact Or.inr eighteen1.1
        rcases neighbor with nine1 | eighteen1 <;> omega
      · have previous_index : i-1+2=i+1 := by omega
        have neighbor : A (i+1)=9 ∨ A (i+1)=18 := by
          rcases fibers (i-1) (by omega) with nine0 | middle0 | eighteen0
          · left
            simpa only [previous_index] using nine0.2.2.1
          · left
            simpa only [previous_index] using middle0.2.2.1
          · right
            simpa only [previous_index] using eighteen0.2.2
        have middle_eight : A (i+1)=8 := middle.2.1
        rcases neighbor with nine0 | eighteen0 <;> omega
    · exact Or.inr eighteen
  have equal_next : ∀ i, i+1<n → A (i+1)=A i := by
    intro i hi
    rcases pure_pairs i hi with nine | eighteen
    · exact nine.2.1.trans nine.1.symm
    · exact eighteen.2.1.trans eighteen.1.symm
  have uniform := interval_constant_of_adjacent_equal A n equal_next
  have final_cell : n-2+2=n := by omega
  have final_scan : n-2+3=n+1 := by omega
  have first := pure_pairs 0 (by omega)
  have last := pure_pairs (n-2) (by omega)
  simp only [final_cell,final_scan] at last
  rcases first with nine | eighteen
  · left
    have ending : A n=9 ∧ H (n+1)=0 := by
      rcases last with last_nine | last_eighteen
      · exact ⟨last_nine.2.2.1,last_nine.2.2.2.2⟩
      · have value : A (n-2)=9 := (uniform (n-2) (by omega)).trans nine.1
        omega
    refine ⟨?_,nine.2.2.2.1,ending.2⟩
    intro i hi
    by_cases hinterior : i<n
    · exact (uniform i hinterior).trans nine.1
    · have heq : i=n := by omega
      simpa only [heq] using ending.1
  · right
    have ending : A n=18 := by
      rcases last with last_nine | last_eighteen
      · have value : A (n-2)=18 := (uniform (n-2) (by omega)).trans eighteen.1
        omega
      · exact last_eighteen.2.2
    intro i hi
    by_cases hinterior : i<n
    · exact (uniform i hinterior).trans eighteen.1
    · have heq : i=n := by omega
      simpa only [heq] using ending

private theorem actual_odd_seven_interval_pairs
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    ∀ i, i+1<n →
      (cell (fullRow k R 7) (8+r+1+i)=9 ∧
       cell (fullRow k R 7) (8+r+1+(i+1))=9 ∧
       lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1+i)=0 ∧
       highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+(i+2))=0) ∨
      (cell (fullRow k R 7) (8+r+1+i)=18 ∧
       cell (fullRow k R 7) (8+r+1+(i+1))=18 ∧
       lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1+i)=1 ∧
       highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+(i+2))=1) := by
  intro i hi
  have pair : cell (fullRow k R 8) (8+(r+i))=18 ∧
      cell (fullRow k R 8) (8+(r+i)+1)=18 := by
    constructor
    · simpa only [Nat.add_assoc] using hrun i (by omega)
    · simpa only [Nat.add_assoc] using hrun (i+1) hi
  have pullback := returning_phase_eight_eighteen_pair_predecessor
    k R hk h (r+i) (by omega) pair
  have index0 : 8+(r+i)+1=8+r+1+i := by omega
  have index1 : 8+(r+i)+2=8+r+1+(i+1) := by omega
  have index2 : 8+(r+i)+3=8+r+1+(i+2) := by omega
  simpa only [index0,index1,index2] using pullback

/-- A supplied actual phase-eight eighteen interval of length at least two
has one uniform phase-seven predecessor branch. Pair choices cannot change
at a shared actual coefficient. The crop offset and both actual outer
scans are retained. -/
theorem returning_phase_eight_eighteen_interval_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 2<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    ((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=9) ∧
     lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧
     highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=0) ∨
    ((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=18) ∧
     lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=1 ∧
     highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=1) := by
  exact odd_interval_overlap
    (fun i => cell (fullRow k R 7) (8+r+1+i))
    (fun i => lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1+i))
    (fun i => highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+i))
    n hn (actual_odd_seven_interval_pairs k R hk h r n hmargin hrun)

/-- A supplied eighteen interval of length at least three has a correlated
two-edge profile. The phase-seven nine branch obeys the actual phase-six
balance at every adjacent pair. In the eighteen branch, overlap eliminates
the isolated middle-eight triple, so the phase-six interval of length n+1
is uniformly nine or uniformly eighteen. No interval occurrence is asserted. -/
theorem returning_phase_eight_eighteen_interval_two_edge_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    (((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=9) ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=0) ∧
     (∀ i, i+1<n →
       cell (fullRow k R 6) (8+r+i)+
           9*highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i+2)=
         cell (fullRow k R 6) (8+r+i+2)+
           9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1))) ∨
    (((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=18) ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=1 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=1) ∧
     (((∀ i, i<=n → cell (fullRow k R 6) (8+r+i)=9) ∧
       lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r)=0 ∧
       highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+(n+1))=0) ∨
      (∀ i, i<=n → cell (fullRow k R 6) (8+r+i)=18))) := by
  have odd_pairs := actual_odd_seven_interval_pairs k R hk h r n hmargin hrun
  rcases returning_phase_eight_eighteen_interval_predecessor
    k R hk h r n (by omega) hmargin hrun with nine | eighteen
  · left
    refine ⟨nine,?_⟩
    intro i hi
    have index0 : 8+(r+i)+1=8+r+1+i := by omega
    have index1 : 8+(r+i)+2=8+r+1+(i+1) := by omega
    have index2 : 8+(r+i)+3=8+r+1+(i+2) := by omega
    rcases odd_pairs i hi with pair_nine | pair_eighteen
    · have pair : cell (fullRow k R 7) (8+(r+i)+1)=9 ∧
          cell (fullRow k R 7) (8+(r+i)+2)=9 := by
        constructor
        · simpa only [index0] using pair_nine.1
        · simpa only [index1] using pair_nine.2.1
      have scans :
          lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+(r+i)+1)=0 ∧
          highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+(r+i)+3)=0 := by
        constructor
        · simpa only [index0] using pair_nine.2.2.1
        · simpa only [index2] using pair_nine.2.2.2
      have result := returning_phase_seven_nine_pair_balance
        k R hk h (r+i) (by omega) pair scans
      simpa only [Nat.add_assoc] using result
    · have value := nine.1 i (by omega)
      omega
  · right
    refine ⟨eighteen,?_⟩
    have fibers : ∀ i, i+1<n →
        (cell (fullRow k R 6) (8+r+i)=9 ∧
         cell (fullRow k R 6) (8+r+(i+1))=9 ∧
         cell (fullRow k R 6) (8+r+(i+2))=9 ∧
         lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i)=0 ∧
         highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+(i+3))=0) ∨
        (cell (fullRow k R 6) (8+r+i)=9 ∧
         cell (fullRow k R 6) (8+r+(i+1))=8 ∧
         cell (fullRow k R 6) (8+r+(i+2))=9 ∧
         lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i)=1 ∧
         highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+(i+3))=1) ∨
        (cell (fullRow k R 6) (8+r+i)=18 ∧
         cell (fullRow k R 6) (8+r+(i+1))=18 ∧
         cell (fullRow k R 6) (8+r+(i+2))=18) := by
      intro i hi
      have pair : cell (fullRow k R 8) (8+(r+i))=18 ∧
          cell (fullRow k R 8) (8+(r+i)+1)=18 := by
        constructor
        · simpa only [Nat.add_assoc] using hrun i (by omega)
        · simpa only [Nat.add_assoc] using hrun (i+1) hi
      have result := returning_phase_eight_eighteen_pair_two_edge_predecessor
        k R hk h (r+i) (by omega) pair
      rcases result with pair_nine | pair_eighteen
      · have index0 : 8+(r+i)+1=8+r+1+i := by omega
        have value : cell (fullRow k R 7) (8+(r+i)+1)=18 := by
          simpa only [index0] using eighteen.1 i (by omega)
        omega
      · simpa only [Nat.add_assoc] using pair_eighteen.2
    exact even_interval_overlap
      (fun i => cell (fullRow k R 6) (8+r+i))
      (fun i => lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i))
      (fun i => highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i))
      n hn fibers

#print axioms returning_phase_eight_eighteen_interval_predecessor
#print axioms returning_phase_eight_eighteen_interval_two_edge_profile

private theorem balance_mod_nine (a b l h : Nat)
    (balance : a+9*h=b+9*l) : a%9=b%9 := by
  omega

private theorem interval_stride_mod_nine
    (A : Nat → Nat) (n : Nat)
    (step : ∀ i, i+1<n → A i%9=A (i+2)%9) :
    ∀ start count, start+2*count<=n → A (start+2*count)%9=A start%9 := by
  intro start count
  induction count with
  | zero =>
      intro _
      rfl
  | succ count ih =>
      intro hbound
      have hi : start+2*count+1<n := by omega
      have adjacent := step (start+2*count) hi
      have end_index : start+2*Nat.succ count=start+2*count+2 := by omega
      have back : A (start+2*Nat.succ count)%9=A (start+2*count)%9 := by
        simpa only [end_index] using adjacent.symm
      exact back.trans (ih (by omega))

/-- In the explicitly observed nine predecessor branch, each of the two
spatial offset classes has one residue modulo nine. The low and high
boundary scans remain actual. Offset is a spatial index, not a selected
temporal parity, and the conclusion does not assert constant coefficients. -/
theorem returning_phase_eight_eighteen_interval_nine_residue
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18)
    (hnine : cell (fullRow k R 7) (8+r+1)=9) :
    (lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧
     highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=0) ∧
    (∀ offset count, offset<=1 → offset+2*count<=n →
      cell (fullRow k R 6) (8+r+(offset+2*count))%9=
        cell (fullRow k R 6) (8+r+offset)%9) := by
  rcases returning_phase_eight_eighteen_interval_two_edge_profile
    k R hk h r n hn hmargin hrun with nine | eighteen
  · refine ⟨nine.1.2,?_⟩
    intro offset count _hoffset hbound
    have step : ∀ i, i+1<n →
        cell (fullRow k R 6) (8+r+i)%9=
          cell (fullRow k R 6) (8+r+(i+2))%9 := by
      intro i hi
      have equation := nine.2 i hi
      have residue := balance_mod_nine _ _ _ _ equation
      simpa only [Nat.add_assoc] using residue
    exact interval_stride_mod_nine
      (fun i => cell (fullRow k R 6) (8+r+i)) n step offset count hbound
  · have value : cell (fullRow k R 7) (8+r+1)=18 := by
      simpa only [Nat.add_zero] using eighteen.1.1 0 (by omega)
    omega

#print axioms returning_phase_eight_eighteen_interval_nine_residue


end NeutralNineCap.EightBulkEighteenIntervalPullback
