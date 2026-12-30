import P196.NeutralNineCap.AlternatingOverflowFiniteSixChanges

/-! Phase-independent finite windows on the same original history.
Reanchoring consumes at most one additional clock value. -/
namespace NeutralNineCap.FiniteAlternatingWindow
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowFiniteFirstThree
open NeutralNineCap.AlternatingOverflowFiniteSixChanges
open NeutralNineCap.AlternatingOverflowSixChanges
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Ninety-two actual alternating clock values, with either starting
phase, force a row with six distinct adjacent changes between times16
and25 inclusive. No assumption is made beyond the finite clock prefix. -/
theorem ninety_two_rotating_clocks_force_six_changes
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (r : Nat)
    (hclock : ∀ i,i<92→
      carry (iterPairs q L i).2 (iterPairs q L i).1=(i+r)%2) :
    ∃ t,16≤t ∧ t≤25 ∧
      SixChangeIndices (iterPairs q L t).1 (iterPairs q L t).2 := by
  let offset:=r%2
  let S:=iterPairs q L offset
  have ho : offset≤1 := by
    have h:=Nat.mod_lt r (by decide : 0<2)
    dsimp [offset]
    omega
  have hS : Admissible S.1 S.2 := CarryHistory.iterPairs_admissible q L offset hAd
  have hsclock : ∀ i,i<91→
      carry (iterPairs S.2 S.1 i).2 (iterPairs S.2 S.1 i).1=i%2 := by
    intro i hi
    change carry (iterPairs (iterPairs q L offset).2
      (iterPairs q L offset).1 i).2
      (iterPairs (iterPairs q L offset).2 (iterPairs q L offset).1 i).1=i%2
    rw [originalIterPairsShift]
    have hh:=hclock (offset+i) (by omega)
    have hp : (offset+i+r)%2=i%2 := by dsimp [offset];omega
    exact hh.trans hp
  obtain ⟨j,hj,hchanges⟩:=ninety_one_clocks_force_six_changes S.1 S.2 hS hsclock
  change SixChangeIndices
    (iterPairs (iterPairs q L offset).2 (iterPairs q L offset).1
      (2*((7+j)+1))).1
    (iterPairs (iterPairs q L offset).2 (iterPairs q L offset).1
      (2*((7+j)+1))).2 at hchanges
  rw [originalIterPairsShift] at hchanges
  exact ⟨offset+2*((7+j)+1),by omega,by omega,hchanges⟩

/-- The same phase-independent conclusion from any original starting
time s. The output row remains on that exact iterPairs history. -/
theorem ninety_two_clock_window_forces_six_changes
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (s r : Nat)
    (hclock : ∀ i,i<92→
      carry (iterPairs q L (s+i)).2 (iterPairs q L (s+i)).1=(i+r)%2) :
    ∃ t,16≤t ∧ t≤25 ∧
      SixChangeIndices (iterPairs q L (s+t)).1 (iterPairs q L (s+t)).2 := by
  let S:=iterPairs q L s
  have hS : Admissible S.1 S.2 := CarryHistory.iterPairs_admissible q L s hAd
  have hsclock : ∀ i,i<92→
      carry (iterPairs S.2 S.1 i).2 (iterPairs S.2 S.1 i).1=(i+r)%2 := by
    intro i hi
    change carry (iterPairs (iterPairs q L s).2 (iterPairs q L s).1 i).2
      (iterPairs (iterPairs q L s).2 (iterPairs q L s).1 i).1=(i+r)%2
    rw [originalIterPairsShift]
    exact hclock i hi
  obtain ⟨t,ht,h25,hchanges⟩:=
    ninety_two_rotating_clocks_force_six_changes S.1 S.2 hS r hsclock
  change SixChangeIndices
    (iterPairs (iterPairs q L s).2 (iterPairs q L s).1 t).1
    (iterPairs (iterPairs q L s).2 (iterPairs q L s).1 t).2 at hchanges
  rw [originalIterPairsShift] at hchanges
  exact ⟨t,ht,h25,hchanges⟩

#print axioms ninety_two_rotating_clocks_force_six_changes
#print axioms ninety_two_clock_window_forces_six_changes
end NeutralNineCap.FiniteAlternatingWindow
