import P196.NeutralNineCap.AlternatingOverflowFiniteElevenExclusion

/-! Necessary residual second-coordinate dynamics in an actual alternating
orbit. These edges retain the complete-row carry semantics of the supplier. -/
namespace NeutralNineCap.AlternatingOverflowSecondCore
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowSecondCoefficient
open NeutralNineCap.AlternatingOverflowFiniteElevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def SecondCore (x : Nat) : Prop := x=12 ∨ x=13 ∨ x=14 ∨ x=16

def CoreEdge (x y : Nat) : Prop :=
  (x=12 ∧ (y=12 ∨ y=13)) ∨
  (x=13 ∧ y=14) ∨ (x=14 ∧ y=16) ∨ (x=16 ∧ y=12)

private theorem iterPairs_shift (L : Nat) (q : Nat→Nat) (s t : Nat) :
    iterPairs (iterPairs q L s).2 (iterPairs q L s).1 t=iterPairs q L (s+t) := by
  induction t with
  | zero => simp only [iterPairs,Nat.add_zero]
  | succ t ih =>
    rw [Nat.add_succ]
    exact congrArg (fun z : Nat×(Nat→Nat) =>
      (nextWidth z.2 z.1,nextColumns z.2 z.1)) ih

private theorem forward_choices (x y z w : Nat)
    (hxy : SecondEdge x y) (hyz : SecondEdge y z)
    (hzw : SecondEdge z w) (hne : x≠11) :
    x=12 ∨ x=13 ∨ x=14 ∨ x=16 ∨ x=17 ∨ x=18 := by
  unfold SecondEdge at hxy hyz hzw
  omega

private theorem core_from_four_edges (p x y z w : Nat)
    (hpx : SecondEdge p x) (hxy : SecondEdge x y)
    (hyz : SecondEdge y z) (hzw : SecondEdge z w) (hne : x≠11) :
    SecondCore x := by
  have hc := forward_choices x y z w hxy hyz hzw hne
  unfold SecondEdge at hpx
  unfold SecondCore
  omega

private theorem edge_on_core (x y : Nat)
    (he : SecondEdge x y) (hx : SecondCore x) (hy : SecondCore y) :
    CoreEdge x y := by
  unfold SecondEdge at he
  unfold SecondCore at hx hy
  unfold CoreEdge
  omega

/-- Fifty-five exact original alternating clocks force the second
coefficient after the first pair into the four-state residual core,
and force its next pair to follow the indicated core edge. -/
theorem fifty_five_clocks_force_core_pair
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,i<55→carry (iterPairs q L i).2 (iterPairs q L i).1=i%2) :
    SecondCore ((iterPairs q L 2).2 1) ∧
      CoreEdge ((iterPairs q L 2).2 1) ((iterPairs q L 4).2 1) := by
  let b : Nat→Nat := fun n => (iterPairs q L (2*n)).2 1
  have clockShift (n i : Nat) (hi : 2*n+i<55) :
      carry (iterPairs (iterPairs q L (2*n)).2 (iterPairs q L (2*n)).1 i).2
        (iterPairs (iterPairs q L (2*n)).2 (iterPairs q L (2*n)).1 i).1=i%2 := by
    rw [iterPairs_shift]
    simpa [Nat.add_mod,Nat.mul_mod] using hclock (2*n+i) hi
  have edgeAt (n : Nat) (hn : n≤4) : SecondEdge (b n) (b (n+1)) := by
    have he := eleven_clocks_force_second_edge
      (iterPairs q L (2*n)).1 (iterPairs q L (2*n)).2
      (CarryHistory.iterPairs_admissible q L (2*n) hAd)
      (fun i hi => clockShift n i (by omega))
    have ht : 2*n+2=2*(n+1) := by omega
    simpa only [iterPairs_shift,ht] using he
  have notEleven (n : Nat) (hn : n≤2) : b n≠11 := by
    exact fifty_one_clocks_exclude_second_eleven
      (iterPairs q L (2*n)).1 (iterPairs q L (2*n)).2
      (CarryHistory.iterPairs_admissible q L (2*n) hAd)
      (fun i hi => clockShift n i (by omega))
  have e0 := edgeAt 0 (by decide)
  have e1 := edgeAt 1 (by decide)
  have e2 := edgeAt 2 (by decide)
  have e3 := edgeAt 3 (by decide)
  have e4 := edgeAt 4 (by decide)
  have c1 := core_from_four_edges (b 0) (b 1) (b 2) (b 3) (b 4)
    e0 e1 e2 e3 (notEleven 1 (by decide))
  have c2 := core_from_four_edges (b 1) (b 2) (b 3) (b 4) (b 5)
    e1 e2 e3 e4 (notEleven 2 (by decide))
  exact ⟨c1,edge_on_core (b 1) (b 2) e1 c1 c2⟩

/-- Every actual even phase after the first pair of an indefinitely
alternating history follows the same necessary four-state core graph.
The graph permits a twelve self-edge; it asserts no realizability. -/
theorem infinite_alternation_second_core
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,carry (iterPairs q L i).2 (iterPairs q L i).1=i%2) :
    ∀ n, SecondCore ((iterPairs q L (2*(n+1))).2 1) ∧
      CoreEdge ((iterPairs q L (2*(n+1))).2 1)
        ((iterPairs q L (2*(n+2))).2 1) := by
  intro n
  have hs : ∀ i,i<55→
      carry (iterPairs (iterPairs q L (2*n)).2 (iterPairs q L (2*n)).1 i).2
        (iterPairs (iterPairs q L (2*n)).2 (iterPairs q L (2*n)).1 i).1=i%2 := by
    intro i _
    rw [iterPairs_shift]
    simpa [Nat.add_mod,Nat.mul_mod] using hclock (2*n+i)
  have hc := fifty_five_clocks_force_core_pair
    (iterPairs q L (2*n)).1 (iterPairs q L (2*n)).2
    (CarryHistory.iterPairs_admissible q L (2*n) hAd) hs
  have h2 : 2*n+2=2*(n+1) := by omega
  have h4 : 2*n+4=2*(n+2) := by omega
  simpa only [iterPairs_shift,h2,h4] using hc

#print axioms fifty_five_clocks_force_core_pair
#print axioms infinite_alternation_second_core
end NeutralNineCap.AlternatingOverflowSecondCore
