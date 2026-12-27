import P196.NeutralNineCap.EightBulkAnchoredFourEdgeCertificates

/-!
SOURCE ONLY, UNCOMPILED.
An explicit reachable fourteen-edge cycle preserves the alternating
one/eight parity. It has a fixed entry and an exact exit followed by
labels one/four to the original terminal predicate. Repeating that cycle
gives arbitrarily large permitted even interval lengths.
These are abstract FourEdge paths only, not actual returning histories.
All original source and boundary-provider bytes remain unchanged.
-/
namespace NeutralNineCap.EightBulkMarginTwoOnePumping

open NeutralNineCap.EightBulkFourEdgeLocalCycles
open NeutralNineCap.EightBulkAnchoredFourEdgeCertificates

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private def cycleCode : Nat → Nat
  | 0 => 9857
  | 1 => 195
  | 2 => 15111
  | 3 => 24847
  | 4 => 14795
  | 5 => 130
  | 6 => 9856
  | 7 => 324
  | 8 => 24716
  | 9 => 4936
  | 10 => 64
  | 11 => 5252
  | 12 => 24652
  | 13 => 136
  | _ => 0

private def exitCode : Nat → Nat
  | 0 => 9857
  | 1 => 195
  | 2 => 15111
  | 3 => 24847
  | 4 => 14795
  | 5 => 406
  | 6 => 29785
  | 7 => 15386
  | 8 => 44512
  | 9 => 10084
  | 10 => 14940
  | 11 => 10456
  | 12 => 44577
  | 13 => 14886
  | 14 => 5188
  | 15 => 19788
  | _ => 0

private theorem cycle_bounded (i : Nat) (hi : i<14) :
    FourEdgeBounded (decodeState (cycleCode i)) := by
  have finite : ∀ j : Fin 14,
      FourEdgeBounded (decodeState (cycleCode j.val)) := by decide
  exact finite ⟨i,hi⟩

private theorem exit_bounded (i : Nat) (hi : i≤15) :
    FourEdgeBounded (decodeState (exitCode i)) := by
  have finite : ∀ j : Fin 16,
      FourEdgeBounded (decodeState (exitCode j.val)) := by decide
  exact finite ⟨i,by omega⟩

private theorem cycle_step (i : Nat) (hi : i<14) :
    FourEdgeStep (decodeState (cycleCode i))
      (decodeState (cycleCode ((i+1)%14)))
      (if i%2=0 then 1 else 8) := by
  have finite : ∀ j : Fin 14,
      FourEdgeStep (decodeState (cycleCode j.val))
        (decodeState (cycleCode ((j.val+1)%14)))
        (if j.val%2=0 then 1 else 8) := by decide
  exact finite ⟨i,hi⟩

private theorem exit_step (i : Nat) (hi : i<13) :
    FourEdgeStep (decodeState (exitCode i))
      (decodeState (exitCode (i+1)))
      (if i%2=0 then 1 else 8) := by
  have finite : ∀ j : Fin 13,
      FourEdgeStep (decodeState (exitCode j.val))
        (decodeState (exitCode (j.val+1)))
        (if j.val%2=0 then 1 else 8) := by decide
  exact finite ⟨i,hi⟩

/-- Two entry edges, q complete cycles, thirteen alternating exit edges,
then the two fixed terminal edges. -/
def onePumpedState (q i : Nat) : FourEdgeState :=
  if i=0 then decodeState 2464
  else if i=1 then decodeState 128
  else if i<2+14*q then decodeState (cycleCode ((i-2)%14))
  else decodeState (exitCode (i-(2+14*q)))

private theorem at_cycle (q i : Nat) (hlo : 2≤i) (hhi : i<2+14*q) :
    onePumpedState q i=decodeState (cycleCode ((i-2)%14)) := by
  simp only [onePumpedState,if_neg (show i≠0 by omega),
    if_neg (show i≠1 by omega),if_pos hhi]

private theorem at_exit (q i : Nat) (hi : 2+14*q≤i) :
    onePumpedState q i=decodeState (exitCode (i-(2+14*q))) := by
  simp only [onePumpedState,if_neg (show i≠0 by omega),
    if_neg (show i≠1 by omega),if_neg (by omega : ¬i<2+14*q)]

private theorem at_join (q : Nat) :
    onePumpedState q 2=decodeState 9857 := by
  by_cases hq : q=0
  · subst q
    rfl
  · have hi : 2<2+14*q := by omega
    rw [at_cycle q 2 (by omega) hi]
    rfl

private theorem pumped_bounded (q i : Nat) (hi : i≤17+14*q) :
    FourEdgeBounded (onePumpedState q i) := by
  by_cases h0 : i=0
  · subst i
    change FourEdgeBounded (decodeState 2464)
    decide
  by_cases h1 : i=1
  · subst i
    change FourEdgeBounded (decodeState 128)
    decide
  by_cases middle : i<2+14*q
  · rw [at_cycle q i (by omega) middle]
    exact cycle_bounded _ (Nat.mod_lt _ (by decide))
  · rw [at_exit q i (by omega)]
    exact exit_bounded _ (by omega)

private theorem pumped_step (q i : Nat) (hi : i<15+14*q) :
    FourEdgeStep (onePumpedState q i) (onePumpedState q (i+1))
      (if i%2=0 then 1 else 8) := by
  by_cases h0 : i=0
  · subst i
    change FourEdgeStep (decodeState 2464) (decodeState 128) 1
    decide
  by_cases h1 : i=1
  · subst i
    rw [show 1+1=2 by rfl,at_join]
    change FourEdgeStep (decodeState 128) (decodeState 9857) 8
    decide
  have low : 2≤i := by omega
  by_cases middle : i<2+14*q
  · have parity : i%2=((i-2)%14)%2 := by omega
    rw [at_cycle q i low middle]
    by_cases next : i+1<2+14*q
    · have increment : (i+1-2)%14=(((i-2)%14)+1)%14 := by omega
      rw [at_cycle q (i+1) (by omega) next,increment,parity]
      exact cycle_step _ (Nat.mod_lt _ (by decide))
    · have last : i+1=2+14*q := by omega
      have rem : (i-2)%14=13 := by omega
      rw [at_exit q (i+1) (by omega),last,Nat.sub_self,rem]
      have par : i%2=1 := by omega
      rw [if_neg (by omega : ¬i%2=0)]
      change FourEdgeStep (decodeState 136) (decodeState 9857) 8
      decide
  · have first : 2+14*q≤i := by omega
    have increment : i+1-(2+14*q)=(i-(2+14*q))+1 := by omega
    have parity : i%2=(i-(2+14*q))%2 := by omega
    rw [at_exit q i first,at_exit q (i+1) (by omega),increment,parity]
    exact exit_step _ (by omega)

private theorem pumped_suffix (q : Nat) :
    FourEdgeStep (onePumpedState q (15+14*q))
      (onePumpedState q (16+14*q)) 1 ∧
    FourEdgeStep (onePumpedState q (16+14*q))
      (onePumpedState q (17+14*q)) 4 ∧
    terminalState (onePumpedState q (17+14*q)) := by
  rw [at_exit q (15+14*q) (by omega),at_exit q (16+14*q) (by omega),
    at_exit q (17+14*q) (by omega)]
  have a : 15+14*q-(2+14*q)=13 := by omega
  have b : 16+14*q-(2+14*q)=14 := by omega
  have c : 17+14*q-(2+14*q)=15 := by omega
  rw [a,b,c]
  decide

/-- For every bound, there is a larger permitted even n and a complete
abstract one/eight word from exact seed2464 to the terminal predicate.
The construction has n=14+14*q and width=n+5. It is not an actual return. -/
theorem residue_one_unbounded_abstract_words (B : Nat) :
    ∃ n : Nat, B≤n ∧ 3≤n ∧ n%2=0 ∧
      ∃ f : Nat → FourEdgeState,
        f 0=decodeState 2464 ∧
        (∀ i, i≤n+3 → FourEdgeBounded (f i)) ∧
        (∀ i, i<n+1 → FourEdgeStep (f i) (f (i+1))
          (if i%2=0 then 1 else 8)) ∧
        FourEdgeStep (f (n+1)) (f (n+2)) 1 ∧
        FourEdgeStep (f (n+2)) (f (n+3)) 4 ∧
        terminalState (f (n+3)) := by
  let n := 14+14*B
  have a : n+1=15+14*B := by dsimp [n]; omega
  have b : n+2=16+14*B := by dsimp [n]; omega
  have c : n+3=17+14*B := by dsimp [n]; omega
  have bound : B≤n := by dsimp [n]; omega
  have positive : 3≤n := by dsimp [n]; omega
  have even : n%2=0 := by dsimp [n]; omega
  refine ⟨n,bound,positive,even,onePumpedState B,rfl,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact pumped_bounded B i (by omega)
  · intro i hi
    exact pumped_step B i (by omega)
  · simpa only [a,b] using (pumped_suffix B).1
  · simpa only [b,c] using (pumped_suffix B).2.1
  · simpa only [c] using (pumped_suffix B).2.2

end NeutralNineCap.EightBulkMarginTwoOnePumping

#print axioms NeutralNineCap.EightBulkMarginTwoOnePumping.residue_one_unbounded_abstract_words
