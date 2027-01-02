import P196.Direct196Nongrowth.TwoEntry1191PhysicalGuard
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore
import P196.Direct196Nongrowth.IncomingEntryFrontier

/-!
SOURCE_ONLY_UNCOMPILED.
Backward original-image obstruction for the SAME supplied1191 family.
The forward maps, full SourceGuard, canonical realization and residues are
owned by TwoEntry1191PhysicalGuard and are not reproved here.
The only new induction is on the genuine immediate predecessor's odd-column
carry. No first-ever-head11 or count-one substitution is used.
The final theorem retains every original G_K2 hypothesis and adds the exact
whole-family equality; this is not an exclusion of unrestricted G_K2.
-/
namespace Direct196Nongrowth.TwoEntry1191Predecessor

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntry1191PhysicalGuard
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.IncomingEntryFrontier

set_option autoImplicit false
set_option Elab.async false

/- Four literal private definition-access donors from selected74b288.
No original forward proof or physical family result is duplicated. -/
private theorem width_room (m : Nat) : 7≤physicalWidth m := by
  unfold physicalWidth
  omega

private theorem source_outer (m i : Nat)
    (atEnd : i=0 ∨ i=physicalWidth m-1) : sourceWord m i=11 := by
  simp only [sourceWord, if_pos atEnd]

private theorem source_second (m i : Nat)
    (atSecond : i=1 ∨ i=physicalWidth m-2) : sourceWord m i=9 := by
  have room := width_room m
  have notEnd : ¬ (i=0 ∨ i=physicalWidth m-1) := by omega
  simp only [sourceWord, if_neg notEnd, if_pos atSecond]

private theorem source_inner (m i : Nat)
    (left : 2≤i) (right : i<physicalWidth m-2) :
    sourceWord m i=(if i%2=0 then 1 else 8) := by
  have notEnd : ¬ (i=0 ∨ i=physicalWidth m-1) := by omega
  have notSecond : ¬ (i=1 ∨ i=physicalWidth m-2) := by omega
  simp only [sourceWord, if_neg notEnd, if_neg notSecond]

private theorem one_cell_ports
    (p lo hi nextLo nextHi : Nat)
    (bounded : p≤18) (loBit : lo≤1) (nextHiBit : nextHi≤1)
    (ordinary : nextLo=(p+lo)/10)
    (reflected : hi=(p+nextHi)/10)
    (emission : (p+lo)%10+(p+nextHi)%10=1) :
    nextLo=hi ∧ lo+nextHi=1 ∧ p=10*hi := by
  omega

private theorem eight_cell_inlets
    (p lo nextHi : Nat) (bounded : p≤18)
    (loBit : lo≤1) (nextHiBit : nextHi≤1)
    (emission : (p+lo)%10+(p+nextHi)%10=8) :
    lo=nextHi := by
  omega

private theorem nine_cell_cases
    (p nextHi : Nat) (bounded : p≤18) (nextHiBit : nextHi≤1)
    (reflected : (p+nextHi)/10=1)
    (emission : p%10+(p+nextHi)%10=9) :
    nextHi=1 ∧ (p=9 ∨ p=14) := by
  omega

/-- Exact immediate flat-predecessor alternatives, with actual quotients.
The coefficient9 predecessor alias is preserved, not discarded. -/
theorem flat_predecessor_prefix
    (m : Nat) (p : Nat → Nat)
    (admissible : Admissible (physicalWidth m) p)
    (flat : carry p (physicalWidth m)=0)
    (same : ∀ i, i<physicalWidth m →
      nextColumns p (physicalWidth m) i=sourceWord m i) :
    p 0=5 ∧ carry p 1=0 ∧ carry p (physicalWidth m-1)=1 ∧
    carry p (physicalWidth m-2)=1 ∧ carry p 3=1 ∧
    carry p (physicalWidth m-4)=1 ∧
    ((p 1=9 ∧ carry p 2=0 ∧ p 2=10 ∧
      carry p (physicalWidth m-3)=1 ∧ p 3=13) ∨
     (p 1=14 ∧ carry p 2=1 ∧ p 2=10 ∧
      carry p (physicalWidth m-3)=0 ∧ p 3=3)) := by
  let N := physicalWidth m
  have wide : 7≤N := width_room m
  have bounded (i : Nat) (room : i<N) : p i≤18 :=
    admissible.2.2.1 i room
  have bit (i : Nat) (room : i≤N) : carry p i≤1 :=
    carry_bounded p N admissible.2.2.1 i room
  have emit (i : Nat) (room : i<N) :
      (p i+carry p i)%10+(p i+carry p (N-1-i))%10=sourceWord m i :=
    (folded_emission_no_overflow p N i room admissible.2.2.2.1 flat).symm.trans
      (same i room)
  have zero : carry p 0=0 := rfl
  have q0 := source_outer m 0 (Or.inl rfl)
  have q1 := source_second m 1 (Or.inl rfl)
  have q2 : sourceWord m 2=1 := by
    simpa using source_inner m 2 (by omega) (by omega)
  have q3 : sourceWord m 3=8 := by
    simpa using source_inner m 3 (by omega) (by omega)
  have headRow :
      p 0%10+(p 0+carry p (N-1))%10=11 := by
    simpa only [Nat.sub_zero,zero,Nat.add_zero,q0] using emit 0 (by omega)
  have endQuotient : (p 0+carry p (N-1))/10=0 := by
    have h := (folded_carry_transition p N 0 (by omega)
      admissible.2.2.2.1).2
    simpa only [Nat.sub_zero,flat] using h.symm
  have headBound := bounded 0 (by omega)
  have highBit := bit (N-1) (by omega)
  have head : p 0=5 := by omega
  have high : carry p (N-1)=1 := by omega
  have low : carry p 1=0 := by
    change (p 0+0)/10=0
    rw [head]
  have secondRow :
      p 1%10+(p 1+carry p (N-2))%10=9 := by
    simpa only [show N-1-1=N-2 by omega,low,Nat.add_zero,q1]
      using emit 1 (by omega)
  have secondRise : (p 1+carry p (N-2))/10=1 := by
    have h := (folded_carry_transition p N 1 (by omega)
      admissible.2.2.2.1).2
    rw [show N-1-1=N-2 by omega,high] at h
    exact h.symm
  obtain ⟨highTwo,secondCases⟩ := nine_cell_cases
    (p 1) (carry p (N-2)) (bounded 1 (by omega))
    (bit (N-2) (by omega)) secondRise secondRow
  have lowTwoEquation : carry p 2=p 1/10 := by
    change (p 1+carry p 1)/10=p 1/10
    rw [low,Nat.add_zero]
  have thirdRow :
      (p 2+carry p 2)%10+(p 2+carry p (N-3))%10=1 := by
    simpa only [show N-1-2=N-3 by omega,q2] using emit 2 (by omega)
  have thirdLow : carry p 3=(p 2+carry p 2)/10 :=
    (folded_carry_transition p N 2 (by omega) admissible.2.2.2.1).1
  have thirdHigh : carry p (N-2)=(p 2+carry p (N-3))/10 := by
    simpa only [show N-1-2=N-3 by omega] using
      (folded_carry_transition p N 2 (by omega) admissible.2.2.2.1).2
  obtain ⟨thirdCarry,thirdBalance,thirdValue⟩ :=
    one_cell_ports (p 2) (carry p 2) (carry p (N-2))
      (carry p 3) (carry p (N-3)) (bounded 2 (by omega))
      (bit 2 (by omega)) (bit (N-3) (by omega))
      thirdLow thirdHigh thirdRow
  have start : carry p 3=1 := thirdCarry.trans highTwo
  have thirdTen : p 2=10 := by omega
  have fourthRow :
      (p 3+carry p 3)%10+(p 3+carry p (N-4))%10=8 := by
    simpa only [show N-1-3=N-4 by omega,q3] using emit 3 (by omega)
  have fourthPorts := eight_cell_inlets (p 3) (carry p 3)
    (carry p (N-4)) (bounded 3 (by omega)) (bit 3 (by omega))
    (bit (N-4) (by omega)) fourthRow
  have highFour : carry p (N-4)=1 := fourthPorts.symm.trans start
  have fourthHigh : carry p (N-3)=(p 3+carry p (N-4))/10 := by
    simpa only [show N-1-3=N-4 by omega] using
      (folded_carry_transition p N 3 (by omega) admissible.2.2.2.1).2
  have fourthBound := bounded 3 (by omega)
  refine ⟨head,low,high,highTwo,start,highFour,?_⟩
  rcases secondCases with nine | fourteen
  · have lowTwo : carry p 2=0 := by omega
    have highThree : carry p (N-3)=1 := by omega
    have fourth : p 3=13 := by omega
    exact Or.inl ⟨nine,lowTwo,thirdTen,highThree,fourth⟩
  · have lowTwo : carry p 2=1 := by omega
    have highThree : carry p (N-3)=0 := by omega
    have fourth : p 3=3 := by omega
    exact Or.inr ⟨fourteen,lowTwo,thirdTen,highThree,fourth⟩

/-- Each actual8/1 pair preserves the odd-column ordinary carry.
The bound includes m=0, where only the supplied column3 base is used. -/
theorem flat_predecessor_odd_carry
    (m : Nat) (p : Nat → Nat)
    (admissible : Admissible (physicalWidth m) p)
    (flat : carry p (physicalWidth m)=0)
    (same : ∀ i, i<physicalWidth m →
      nextColumns p (physicalWidth m) i=sourceWord m i) :
    ∀ j, j≤m → carry p (2*j+3)=1 := by
  let N := physicalWidth m
  have width : N=4*m+7 := rfl
  have initialProfile := flat_predecessor_prefix m p admissible flat same
  have start : carry p 3=1 := initialProfile.2.2.2.2.1
  have bit (i : Nat) (room : i≤N) : carry p i≤1 :=
    carry_bounded p N admissible.2.2.1 i room
  have emit (i : Nat) (room : i<N) :
      (p i+carry p i)%10+(p i+carry p (N-1-i))%10=sourceWord m i :=
    (folded_emission_no_overflow p N i room admissible.2.2.2.1 flat).symm.trans
      (same i room)
  intro j
  induction j with
  | zero =>
    intro _room
    simpa using start
  | succ j ih =>
    intro room
    have previous : carry p (2*j+3)=1 := ih (by omega)
    have oddTarget : sourceWord m (2*j+3)=8 := by
      rw [source_inner m (2*j+3) (by omega) (by omega),
        if_neg (by omega : ¬ (2*j+3)%2=0)]
    have oddRow :
        (p (2*j+3)+carry p (2*j+3))%10+
          (p (2*j+3)+carry p (N-1-(2*j+3)))%10=8 := by
      rw [←oddTarget]
      exact emit (2*j+3) (by omega)
    have shared := eight_cell_inlets (p (2*j+3)) (carry p (2*j+3))
      (carry p (N-1-(2*j+3))) (admissible.2.2.1 _ (by omega))
      (bit _ (by omega)) (bit _ (by omega)) oddRow
    have nextHigh : carry p (N-(2*j+4))=1 := by
      rw [show N-(2*j+4)=N-1-(2*j+3) by omega]
      exact shared.symm.trans previous
    have evenTarget : sourceWord m (2*j+4)=1 := by
      rw [source_inner m (2*j+4) (by omega) (by omega),
        if_pos (by omega : (2*j+4)%2=0)]
    have evenRow :
        (p (2*j+4)+carry p (2*j+4))%10+
          (p (2*j+4)+carry p (N-1-(2*j+4)))%10=1 := by
      rw [←evenTarget]
      exact emit (2*j+4) (by omega)
    have transitions := folded_carry_transition p N (2*j+4)
      (by omega) admissible.2.2.2.1
    have ports := one_cell_ports (p (2*j+4)) (carry p (2*j+4))
      (carry p (N-(2*j+4))) (carry p ((2*j+4)+1))
      (carry p (N-1-(2*j+4))) (admissible.2.2.1 _ (by omega))
      (bit _ (by omega)) (bit _ (by omega))
      transitions.1 transitions.2 evenRow
    have next : carry p ((2*j+4)+1)=1 := ports.1.trans nextHigh
    simpa only [show 2*(j+1)+3=(2*j+4)+1 by omega] using next

/-- The true predecessor center is even by Admissible. The actual carry1
and target center8 instead require center3 or13. -/
theorem no_admissible_flat_predecessor
    (m : Nat) (p : Nat → Nat)
    (admissible : Admissible (physicalWidth m) p)
    (flat : carry p (physicalWidth m)=0)
    (same : ∀ i, i<physicalWidth m →
      nextColumns p (physicalWidth m) i=sourceWord m i) : False := by
  let N := physicalWidth m
  have width : N=4*m+7 := rfl
  have centerRoom : 2*m+3<N := by omega
  have centerIndex : N-1-(2*m+3)=2*m+3 := by omega
  have inlet := flat_predecessor_odd_carry m p admissible flat same m
    (Nat.le_refl m)
  have target : sourceWord m (2*m+3)=8 := by
    rw [source_inner m (2*m+3) (by omega) (by omega),
      if_neg (by omega : ¬ (2*m+3)%2=0)]
  have emission := (folded_emission_no_overflow p N (2*m+3)
    centerRoom admissible.2.2.2.1 flat).symm.trans (same _ centerRoom)
  rw [centerIndex,inlet,target] at emission
  have even := admissible.2.2.2.2 (2*m+3) centerRoom (by omega)
  have bound := admissible.2.2.1 (2*m+3) centerRoom
  omega

/-- The original canonical_step_digits supplier retains BOTH actual width
modes. A growing predecessor cannot emit a canonical head11. -/
theorem no_canonical_predecessor
    (m n target K : Nat) (w z : Nat → Nat)
    (before : Canonical n w K)
    (after : Canonical target z (physicalWidth m))
    (stepEquation : step n=target)
    (columns : ∀ i, i<physicalWidth m →
      columnSum z (physicalWidth m) i=sourceWord m i) : False := by
  have incoming := canonical_step_digits n target K (physicalWidth m)
    w z before after stepEquation
  rcases incoming.digits with ⟨flat,width,_digits⟩ | ⟨growing,width,digits⟩
  · have sameWidth : K=physicalWidth m := width.symm
    subst K
    have admissible := NormalizationBridge.canonical_admissible n w
      (physicalWidth m) before
    have same : ∀ i, i<physicalWidth m →
        nextColumns (columnSum w (physicalWidth m)) (physicalWidth m) i=
          sourceWord m i := by
      intro i room
      exact (incoming.columns i room).trans (columns i room)
    exact no_admissible_flat_predecessor m (columnSum w (physicalWidth m))
      admissible flat same
  · have leading := digits K (by omega)
    have actualOne : extended (columnSum w K) K K=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rw [actualOne] at leading
    have unitsBound := after.2.1 0 after.1
    have head := (columns 0 after.1).trans (source_outer m 0 (Or.inl rfl))
    have lastIndex : physicalWidth m-1=K := by omega
    change z 0+z (physicalWidth m-1)=11 at head
    rw [lastIndex] at head
    omega

/-- The SAME actual predecessor is obtained at u-1 from orbit positivity.
No arbitrary numerical representative or earlier-head selection replaces it. -/
theorem no_positive_actual_family
    (m u : Nat) (g : Nat → Nat) (positive : 0<u)
    (canonical : Canonical (orbit 196 u) g (physicalWidth m))
    (columns : ∀ i, i<physicalWidth m →
      columnSum g (physicalWidth m) i=sourceWord m i) : False := by
  obtain ⟨w,K,previous⟩ := canonical_exists (orbit 196 (u-1))
    (orbit_positive 196 (by decide) (u-1))
  have clock : u-1+1=u := by omega
  have stepEquation : step (orbit 196 (u-1))=orbit 196 u := by
    calc
      step (orbit 196 (u-1)) = orbit 196 (u-1+1) := rfl
      _ = orbit 196 u := by rw [clock]
  exact no_canonical_predecessor m (orbit 196 (u-1)) (orbit 196 u)
    K w g previous canonical stepEquation columns

/-- Exact original G_K2 family-attachment query. Every raw hypothesis is
retained; the conclusion excludes only the supplied whole1191 family. -/
theorem same_supplied_G_K2_family_excluded
    (m t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u, u≤t → ¬ Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (flat : carry (columnSum d L) L=0)
    (low : ∀ i, i<L → columnSum d L i≤9)
    (incoming : Canonical (orbit 196 (t-2)) g W)
    (growing : carry (columnSum g W) W=1)
    (later : ∀ u, t-2<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (profile : IncomingEntryProfiledRun t L 2 W d e g)
    (width : W=physicalWidth m)
    (columns : ∀ i, i<W → columnSum g W i=sourceWord m i) : False := by
  have result : False := by
    subst W
    exact no_positive_actual_family m (t-2) g (by omega) incoming columns
  exact (fun (_retained :
      Canonical (orbit 196 t) d L ∧
      (∀ u, u≤t → ¬ Palindrome (orbit 196 u)) ∧
      Palindrome (orbit 196 (t+1)) ∧
      carry (columnSum d L) L=0 ∧
      (∀ i, i<L → columnSum d L i≤9) ∧
      carry (columnSum g W) W=1 ∧
      (∀ u, t-2<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
        Canonical (orbit 196 u) f K → carry (columnSum f K) K=0) ∧
      IncomingEntryProfiledRun t L 2 W d e g) => result)
    ⟨canonical,minimal,palindrome,flat,low,growing,later,profile⟩

#print axioms flat_predecessor_prefix
#print axioms flat_predecessor_odd_carry
#print axioms no_admissible_flat_predecessor
#print axioms no_canonical_predecessor
#print axioms no_positive_actual_family
#print axioms same_supplied_G_K2_family_excluded

end Direct196Nongrowth.TwoEntry1191Predecessor
