import P196.Actual196FourteenSourceNineReturnSlice02
import P196.Prefix10171.Branch1279.PhysicalTransport

/-!
SOURCE_ONLY_NOT_NATIVE_ACCEPTED.
Both predecessors belong to the supplied actual row. The physical neutral-nine
alternatives remain explicit until the accepted actual three-twelve-small
obstruction removes the third-column value four. No later predecessor or
finite lookup is introduced.
-/

namespace FourteenEightEighteenNineTwoOlderIncoming

open DecimalDigits FoldedDecimal NormalizationBridge Lychrel196
  SevenColumnProjection Actual196FourteenSourceNineReturnSlice
  P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000

def FourteenEightEighteenNineIncomingData
    (q p : Nat → Nat) (L K : Nat) : Prop :=
  Admissible K p ∧ PhysicalStep p q K L ∧ 5 ≤ L ∧
  wordPrefix q 4 = [14,8,18,9] ∧
  carry p K = 0 ∧ K = L ∧ wordPrefix p 4 = [7,4,9,4] ∧
  carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
  carry p (K-1) = 0 ∧ carry p (K-2) = 0 ∧
  carry p (K-3) = 0 ∧ carry p (K-4) = 1

def SevenFourNineFourIncomingAlternativesData
    (q p : Nat → Nat) (L K : Nat) : Prop :=
  Admissible K p ∧ PhysicalStep p q K L ∧ 5 ≤ L ∧
  wordPrefix q 4 = [7,4,9,4] ∧
  carry p K = 0 ∧ K = L ∧ p 0 = 3 ∧ p 1 = 12 ∧
  carry p 1 = 0 ∧ carry p 2 = 1 ∧
  carry p (K-1) = 1 ∧ carry p (K-2) = 0 ∧ carry p (K-3) = 0 ∧
  ((wordPrefix p 4 = [3,12,4,2] ∧ carry p 3 = 0 ∧
      carry p 4 = 0 ∧ carry p (K-4) = 0) ∨
   (wordPrefix p 4 = [3,12,9,1] ∧ carry p 3 = 1 ∧
      carry p 4 = 0 ∧ carry p (K-4) = 1))

def SevenFourNineFourIncomingData
    (q p : Nat → Nat) (L K : Nat) : Prop :=
  SevenFourNineFourIncomingAlternativesData q p L K ∧
  wordPrefix p 4 = [3,12,9,1] ∧ carry p 3 = 1 ∧
  carry p 4 = 0 ∧ carry p (K-4) = 1

def ActualFourteenEightEighteenNineTwoOlderData
    (t L : Nat) (d : Nat → Nat) : Prop :=
  5 ≤ L ∧ Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 4 = [14,8,18,9] ∧ 3 ≤ t ∧
  ∃ (dz da : Nat → Nat) (Lz La : Nat),
    Canonical (orbit 196 (t-1)) dz Lz ∧
    Canonical (orbit 196 (t-2)) da La ∧
    Admissible Lz (columnSum dz Lz) ∧
    Admissible La (columnSum da La) ∧
    PhysicalStep (columnSum dz Lz) (columnSum d L) Lz L ∧
    PhysicalStep (columnSum da La) (columnSum dz Lz) La Lz ∧
    FourteenEightEighteenNineIncomingData
      (columnSum d L) (columnSum dz Lz) L Lz ∧
    SevenFourNineFourIncomingData
      (columnSum dz Lz) (columnSum da La) Lz La

private theorem even_zero_high
    (X H V : Nat) (hH : H ≤ 1)
    (hHigh : (X+H)/10 = 0)
    (hEmit : 2*V = X%10 + (X+H)%10) :
    X = V ∧ H = 0 ∧ X/10 = 0 := by
  omega

private theorem odd_zero_high
    (X H V : Nat) (hH : H ≤ 1)
    (hHigh : (X+H)/10 = 0)
    (hEmit : 2*V+1 = X%10 + (X+H)%10) :
    X = V ∧ H = 1 ∧ X/10 = 0 := by
  omega

private theorem four_high_one
    (X H : Nat) (hH : H ≤ 1)
    (hHigh : (X+H)/10 = 1)
    (hEmit : 4 = X%10 + (X+H)%10) :
    X = 12 ∧ H = 0 ∧ X/10 = 1 := by
  by_cases hX : X < 10 <;> omega

private theorem neutral_nine
    (X H : Nat) (hH : H ≤ 1)
    (hHigh : (X+H)/10 = 0)
    (hEmit : 9 = (X+1)%10 + (X+H)%10) :
    H = 0 ∧
      ((X = 4 ∧ (X+1)/10 = 0) ∨ (X = 9 ∧ (X+1)/10 = 1)) := by
  by_cases hX : X < 9
  · exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
  · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩

private theorem four_low_one
    (X H : Nat) (hH : H ≤ 1)
    (hHigh : (X+H)/10 = 0)
    (hEmit : 4 = (X+1)%10 + (X+H)%10) :
    X = 1 ∧ H = 1 ∧ (X+1)/10 = 0 := by
  by_cases hX : X < 9 <;> omega

/-- The supplied first predecessor is nongrowing, with every first-four port. -/
theorem physical_fourteen_eight_eighteen_nine_incoming
    (q p : Nat → Nat) (L K : Nat)
    (ha : Admissible K p) (edge : PhysicalStep p q K L)
    (width : 5 ≤ L) (front : wordPrefix q 4 = [14,8,18,9]) :
    FourteenEightEighteenNineIncomingData q p L K := by
  have digits : q 0 = 14 ∧ q 1 = 8 ∧ q 2 = 18 ∧ q 3 = 9 := by
    simpa only [prefix_four, List.cons.injEq, and_true] using front
  rcases digits with ⟨q0,q1,q2,q3⟩
  have head : nextColumns p K 0 = 14 :=
    (edge.2 0 (by omega)).symm.trans q0
  have ng : carry p K = 0 :=
    forward_head_gt_ten_nongrowing p K ha (by omega)
  have sameWidth : K = L := by
    simpa only [nextWidth, ng, if_pos rfl] using edge.1.symm
  have widthP : 5 ≤ K := by omega
  have bits := carry_bounded p K ha.2.2.1
  have low0 : carry p 0 = 0 := rfl
  have high0 : (p 0 + carry p (K-1))/10 = 0 := by
    have h := (folded_carry_transition p K 0 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_zero, ng] using h.symm
  have emit0 : 14 = p 0%10 + (p 0 + carry p (K-1))%10 := by
    simpa only [q0, low0, Nat.add_zero, Nat.sub_zero] using
      physical_nongrowth p q K L 0 edge ha ng (by omega)
  have port0 := even_zero_high (p 0) (carry p (K-1)) 7
    (bits (K-1) (by omega)) high0 emit0
  have low1 : carry p 1 = 0 := by
    change (p 0 + carry p 0)/10 = 0
    simpa only [low0, Nat.add_zero] using port0.2.2
  have high1 : (p 1 + carry p (K-2))/10 = 0 := by
    have h := (folded_carry_transition p K 1 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_sub, Nat.reduceAdd, port0.2.1] using h.symm
  have emit1 : 8 = p 1%10 + (p 1 + carry p (K-2))%10 := by
    simpa only [q1, low1, Nat.add_zero, Nat.sub_sub, Nat.reduceAdd] using
      physical_nongrowth p q K L 1 edge ha ng (by omega)
  have port1 := even_zero_high (p 1) (carry p (K-2)) 4
    (bits (K-2) (by omega)) high1 emit1
  have low2 : carry p 2 = 0 := by
    change (p 1 + carry p 1)/10 = 0
    simpa only [low1, Nat.add_zero] using port1.2.2
  have high2 : (p 2 + carry p (K-3))/10 = 0 := by
    have h := (folded_carry_transition p K 2 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_sub, Nat.reduceAdd, port1.2.1] using h.symm
  have emit2 : 18 = p 2%10 + (p 2 + carry p (K-3))%10 := by
    simpa only [q2, low2, Nat.add_zero, Nat.sub_sub, Nat.reduceAdd] using
      physical_nongrowth p q K L 2 edge ha ng (by omega)
  have port2 := even_zero_high (p 2) (carry p (K-3)) 9
    (bits (K-3) (by omega)) high2 emit2
  have low3 : carry p 3 = 0 := by
    change (p 2 + carry p 2)/10 = 0
    simpa only [low2, Nat.add_zero] using port2.2.2
  have high3 : (p 3 + carry p (K-4))/10 = 0 := by
    have h := (folded_carry_transition p K 3 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_sub, Nat.reduceAdd, port2.2.1] using h.symm
  have emit3 : 9 = p 3%10 + (p 3 + carry p (K-4))%10 := by
    simpa only [q3, low3, Nat.add_zero, Nat.sub_sub, Nat.reduceAdd] using
      physical_nongrowth p q K L 3 edge ha ng (by omega)
  have port3 := odd_zero_high (p 3) (carry p (K-4)) 4
    (bits (K-4) (by omega)) high3 emit3
  have low4 : carry p 4 = 0 := by
    change (p 3 + carry p 3)/10 = 0
    simpa only [low3, Nat.add_zero] using port3.2.2
  refine ⟨ha,edge,width,front,ng,sameWidth,?_,low1,low2,low3,low4,
    port0.2.1,port1.2.1,port2.2.1,port3.2.1⟩
  rw [prefix_four,port0.1,port1.1,port2.1,port3.1]

/-- The neutral-nine column retains both physical incoming alternatives. -/
theorem physical_seven_four_nine_four_incoming
    (q p : Nat → Nat) (L K : Nat)
    (ha : Admissible K p) (edge : PhysicalStep p q K L)
    (width : 5 ≤ L) (front : wordPrefix q 4 = [7,4,9,4]) :
    SevenFourNineFourIncomingAlternativesData q p L K := by
  have digits : q 0 = 7 ∧ q 1 = 4 ∧ q 2 = 9 ∧ q 3 = 4 := by
    simpa only [prefix_four, List.cons.injEq, and_true] using front
  rcases digits with ⟨q0,q1,q2,q3⟩
  have widthBound : L ≤ K+1 := by
    rw [edge.1]
    unfold nextWidth
    split <;> omega
  have initialWidth : 4 ≤ K := by omega
  have e0 : nextColumns p K 0 = 7 :=
    (edge.2 0 (by omega)).symm.trans q0
  have e1 : nextColumns p K 1 = 4 :=
    (edge.2 1 (by omega)).symm.trans q1
  have e2 : nextColumns p K 2 = 9 :=
    (edge.2 2 (by omega)).symm.trans q2
  have image3 : wordPrefix (nextColumns p K) 3 = [7,4,9] := by
    rw [prefix_three,e0,e1,e2]
  have ng : carry p K = 0 :=
    short_forward_nongrowing 7 [4,9] (by decide) (by decide)
      (seven_four_growing_impossible 9) p K ha
      (by change 3 ≤ K; omega) image3
  have sameWidth : K = L := by
    simpa only [nextWidth, ng, if_pos rfl] using edge.1.symm
  have widthP : 5 ≤ K := by omega
  have bits := carry_bounded p K ha.2.2.1
  have low0 : carry p 0 = 0 := rfl
  have high0 : (p 0 + carry p (K-1))/10 = 0 := by
    have h := (folded_carry_transition p K 0 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_zero, ng] using h.symm
  have emit0 : 7 = p 0%10 + (p 0 + carry p (K-1))%10 := by
    simpa only [q0, low0, Nat.add_zero, Nat.sub_zero] using
      physical_nongrowth p q K L 0 edge ha ng (by omega)
  have port0 := odd_zero_high (p 0) (carry p (K-1)) 3
    (bits (K-1) (by omega)) high0 emit0
  have low1 : carry p 1 = 0 := by
    change (p 0 + carry p 0)/10 = 0
    simpa only [low0, Nat.add_zero] using port0.2.2
  have high1 : (p 1 + carry p (K-2))/10 = 1 := by
    have h := (folded_carry_transition p K 1 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_sub, Nat.reduceAdd, port0.2.1] using h.symm
  have emit1 : 4 = p 1%10 + (p 1 + carry p (K-2))%10 := by
    simpa only [q1, low1, Nat.add_zero, Nat.sub_sub, Nat.reduceAdd] using
      physical_nongrowth p q K L 1 edge ha ng (by omega)
  have port1 := four_high_one (p 1) (carry p (K-2))
    (bits (K-2) (by omega)) high1 emit1
  have low2 : carry p 2 = 1 := by
    change (p 1 + carry p 1)/10 = 1
    simpa only [low1, Nat.add_zero] using port1.2.2
  have high2 : (p 2 + carry p (K-3))/10 = 0 := by
    have h := (folded_carry_transition p K 2 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_sub, Nat.reduceAdd, port1.2.1] using h.symm
  have emit2 : 9 = (p 2+1)%10 + (p 2 + carry p (K-3))%10 := by
    simpa only [q2, low2, Nat.sub_sub, Nat.reduceAdd] using
      physical_nongrowth p q K L 2 edge ha ng (by omega)
  have port2 := neutral_nine (p 2) (carry p (K-3))
    (bits (K-3) (by omega)) high2 emit2
  have high3 : (p 3 + carry p (K-4))/10 = 0 := by
    have h := (folded_carry_transition p K 3 (by omega) ha.2.2.2.1).2
    simpa only [Nat.sub_sub, Nat.reduceAdd, port2.1] using h.symm
  refine ⟨ha,edge,width,front,ng,sameWidth,port0.1,port1.1,
    low1,low2,port0.2.1,port1.2.1,port2.1,?_⟩
  rcases port2.2 with ⟨third,quotient⟩ | ⟨third,quotient⟩
  · have low3 : carry p 3 = 0 := by
      change (p 2 + carry p 2)/10 = 0
      simpa only [low2] using quotient
    have emit3 : 4 = p 3%10 + (p 3 + carry p (K-4))%10 := by
      simpa only [q3, low3, Nat.add_zero, Nat.sub_sub, Nat.reduceAdd] using
        physical_nongrowth p q K L 3 edge ha ng (by omega)
    have port3 := even_zero_high (p 3) (carry p (K-4)) 2
      (bits (K-4) (by omega)) high3 emit3
    have low4 : carry p 4 = 0 := by
      change (p 3 + carry p 3)/10 = 0
      simpa only [low3, Nat.add_zero] using port3.2.2
    refine Or.inl ⟨?_,low3,low4,port3.2.1⟩
    rw [prefix_four,port0.1,port1.1,third,port3.1]
  · have low3 : carry p 3 = 1 := by
      change (p 2 + carry p 2)/10 = 1
      simpa only [low2] using quotient
    have emit3 : 4 = (p 3+1)%10 + (p 3 + carry p (K-4))%10 := by
      simpa only [q3, low3, Nat.sub_sub, Nat.reduceAdd] using
        physical_nongrowth p q K L 3 edge ha ng (by omega)
    have port3 := four_low_one (p 3) (carry p (K-4))
      (bits (K-4) (by omega)) high3 emit3
    have low4 : carry p 4 = 0 := by
      change (p 3 + carry p 3)/10 = 0
      simpa only [low3] using port3.2.2
    refine Or.inr ⟨?_,low3,low4,port3.2.1⟩
    rw [prefix_four,port0.1,port1.1,third,port3.1]

/-- Choose each older actual row once; retain both canonical proofs, physical
edges and complete incoming packets. The accepted small-third cut selects nine. -/
theorem actual_fourteen_eight_eighteen_nine_two_older
    (t L : Nat) (d : Nat → Nat) (width : 5 ≤ L)
    (can : Canonical (orbit 196 t) d L)
    (front : wordPrefix (columnSum d L) 4 = [14,8,18,9]) :
    ActualFourteenEightEighteenNineTwoOlderData t L d := by
  have age : 3 ≤ t := actual_width_five_three t L d width can
  obtain ⟨dz,Lz,canZ⟩ :=
    canonical_exists (orbit 196 (t-1))
      (DecimalDigits.orbit_positive 196 (by decide) (t-1))
  have timeZ : t-1+1 = t := by omega
  have edgeZ : PhysicalStep (columnSum dz Lz) (columnSum d L) Lz L :=
    physical_step_of_orbit 196 (t-1) dz d Lz L canZ
      (by simpa only [timeZ] using can)
  have admZ : Admissible Lz (columnSum dz Lz) :=
    canonical_admissible _ _ _ canZ
  have dataZ := physical_fourteen_eight_eighteen_nine_incoming
    (columnSum d L) (columnSum dz Lz) L Lz admZ edgeZ width front
  have wholeZ := dataZ
  rcases dataZ with ⟨_,_,_,_,_,sameZ,frontZ,_,_,_,_,_,_,_,_⟩
  have widthZ : 5 ≤ Lz := by omega
  obtain ⟨da,La,canA⟩ :=
    canonical_exists (orbit 196 (t-2))
      (DecimalDigits.orbit_positive 196 (by decide) (t-2))
  have timeA : t-2+1 = t-1 := by omega
  have edgeA : PhysicalStep (columnSum da La) (columnSum dz Lz) La Lz :=
    physical_step_of_orbit 196 (t-2) da dz La Lz canA
      (by simpa only [timeA] using canZ)
  have admA : Admissible La (columnSum da La) :=
    canonical_admissible _ _ _ canA
  have dataA := physical_seven_four_nine_four_incoming
    (columnSum dz Lz) (columnSum da La) Lz La admA edgeA widthZ frontZ
  have wholeA := dataA
  rcases dataA with ⟨_,_,_,_,_,sameA,_,_,_,_,_,_,_,casesA⟩
  have selectedA : SevenFourNineFourIncomingData
      (columnSum dz Lz) (columnSum da La) Lz La := by
    refine ⟨wholeA,?_⟩
    rcases casesA with small | large
    · have small3 : wordPrefix (columnSum da La) 3 = [3,12,4] :=
        first_three_of_four (columnSum da La) 3 12 4 2 small.1
      exact (actual_three_twelve_small_impossible (t-2) La 4 da
        (by omega) (by decide) canA small3).elim
    · exact large
  exact ⟨width,can,front,age,dz,da,Lz,La,canZ,canA,admZ,admA,
    edgeZ,edgeA,wholeZ,selectedA⟩

end FourteenEightEighteenNineTwoOlderIncoming
