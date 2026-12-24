import P196.X07AdaptiveZeros.FrontTripleOptimal
import P196.X07AdaptiveZeros.Front

/-! A fourth retained coefficient rules out the named 22-edge extremal
three-cell cycle. One update forces the fourth coefficient to17, while
the following edge requests a zero carry through that coefficient.
The finite no-lift theorem makes no ordinary-orbit reachability claim.
A separate actual normalization lemma proves the same forced17 directly
from a complete admissible source, without a free carry assumption. -/
namespace X07AdaptiveZeros.FrontFourCycle
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry

def frontFourthStep (g p f t v u : Nat) : Nat :=
  let e := (v+u)/10
  let c := (t+e)/10
  let b := (p+(f+c)/10)/10
  let rightT := (f+p/10)/10
  let rightV := (t+rightT)/10
  if g=0 then
    if b=1 then (t+e)%10+(t+rightT)%10
    else (v+u)%10+(v+rightV)%10
  else (t+e)%10+(v+rightV)%10

def frontFourStep (g p f t v u : Nat) : Nat × Nat × Nat × Nat :=
  let vNext := frontTripleStep g p f t ((v+u)/10)
  (vNext.1,vNext.2.1,vNext.2.2,frontFourthStep g p f t v u)

theorem front_four_projection (g p f t v u : Nat) :
    ((frontFourStep g p f t v u).1,
      (frontFourStep g p f t v u).2.1,
      (frontFourStep g p f t v u).2.2.1)=
        frontTripleStep g p f t ((v+u)/10) := by rfl

theorem front_fourth_bounded (g p f t v u : Nat) :
    frontFourthStep g p f t v u≤18 := by
  unfold frontFourthStep
  dsimp only
  split
  · split <;> omega
  · omega

theorem critical_fourth_reset (v u : Nat) (he : (v+u)/10=0) :
    frontFourthStep 0 9 18 18 v u=17 := by
  simp [frontFourthStep,he]

/-- No bound on the fifth inlet is needed for this obstruction. -/
theorem no_zero_inlet_after_critical_step (v u vNext uNext : Nat)
    (hc : (v+u)/10=0)
    (hs : vNext=frontFourthStep 0 9 18 18 v u)
    (hcNext : (vNext+uNext)/10=0) : False := by
  have hv : vNext=17 := hs.trans (critical_fourth_reset v u hc)
  omega

/-- Only the first update and the next inlet constraint are used. -/
theorem no_critical_two_edge_fourth_lift (v u : Nat → Nat)
    (hc : ∀ i, i<2 → (v i+u i)/10=(FrontTripleOptimal.controlAt i).2)
    (hs : v 1=frontFourthStep (FrontTripleOptimal.growthAt 0)
      (FrontTripleOptimal.stateAt 0).2.1 (FrontTripleOptimal.stateAt 0).2.2.1 (FrontTripleOptimal.stateAt 0).2.2.2 (v 0) (u 0)) :
    False := by
  have hc0 : (v 0+u 0)/10=0 := hc 0 (by decide)
  have hc1 : (v 1+u 1)/10=0 := hc 1 (by decide)
  have hs0 : v 1=frontFourthStep 0 9 18 18 (v 0) (u 0) := hs
  exact no_zero_inlet_after_critical_step (v 0) (u 0) (v 1) (u 1) hc0 hs0 hc1

/-- Even one traversal fails; no periodicity of the fourth coefficient
is assumed. The statement also allows arbitrary natural fifth inlets. -/
theorem no_critical_cycle_fourth_lift (v u : Nat → Nat)
    (hc : ∀ i, i<22 → (v i+u i)/10=(FrontTripleOptimal.controlAt i).2)
    (hs : ∀ i, i<22 → v (i+1)=frontFourthStep (FrontTripleOptimal.growthAt i)
      (FrontTripleOptimal.stateAt i).2.1 (FrontTripleOptimal.stateAt i).2.2.1 (FrontTripleOptimal.stateAt i).2.2.2 (v i) (u i)) :
    False := by
  apply no_critical_two_edge_fourth_lift v u
  · intro i hi
    exact hc i (by omega)
  · exact hs 0 (by decide)

/-- The forced fourth coefficient is also an actual complete-word fact.
No zero-band hypothesis is needed for this saturated local fragment. -/
theorem critical_actual_fourth_neighbor (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hloL : lo≤L)
    (hg : carry q L=0)
    (hp : q (lo-1)=9) (hf : q (lo-2)=18) (ht : q (lo-3)=18)
    (hc : carry q (lo-3)=0) :
    nextColumns q L ((gapStep q L (lo,hi)).1-4)=17 := by
  have hforwardBit := carry_bounded q L ha.2.2.1 (lo-2) (by omega)
  have hforward := carry_pred q (lo-1) (by omega)
  rw [show lo-1-1=lo-2 by omega,hf] at hforward
  have hforwardOne : carry q (lo-1)=1 := by omega
  have hentry : carry q lo=1 := by
    rw [carry_pred q lo (by omega),hp,hforwardOne]
  have hreverse := right_entry_carry q L (lo-2) ha (by omega)
  have hreverseBit := carry_bounded q L ha.2.2.1 (L-(lo-2)-1) (by omega)
  rw [hf] at hreverse
  have hreverseOne : carry q (L-1-(lo-3))=1 := by
    rw [show L-1-(lo-3)=L-(lo-2) by omega]
    omega
  have hemitted := next_no_overflow q L (lo-3) ha hg (by omega)
  rw [ht,hc,hreverseOne] at hemitted
  have hindex : (gapStep q L (lo,hi)).1-4=lo-3 := by
    simp only [gapStep,hg,if_true,Prod.fst,hentry]
    omega
  rw [hindex]
  simpa using hemitted

/-- The next actual inlet into the third retained coefficient is positive,
so the second edge's required inlet0 cannot occur. -/
theorem critical_actual_next_inlet_positive (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hloL : lo≤L)
    (hg : carry q L=0)
    (hp : q (lo-1)=9) (hf : q (lo-2)=18) (ht : q (lo-3)=18)
    (hc : carry q (lo-3)=0) :
    1≤carry (nextColumns q L) ((gapStep q L (lo,hi)).1-3) := by
  have hcol := critical_actual_fourth_neighbor q L lo hi ha hlo hloL hg hp hf ht hc
  have hlower := gapStep_lower q L (lo,hi)
  have hindexPos : 0<(gapStep q L (lo,hi)).1-3 := by
    dsimp only at hlower
    omega
  have hcarry := carry_pred (nextColumns q L) ((gapStep q L (lo,hi)).1-3) hindexPos
  rw [show (gapStep q L (lo,hi)).1-3-1=(gapStep q L (lo,hi)).1-4 by omega,hcol] at hcarry
  omega

#print axioms front_four_projection
#print axioms front_fourth_bounded
#print axioms critical_fourth_reset
#print axioms no_zero_inlet_after_critical_step
#print axioms no_critical_two_edge_fourth_lift
#print axioms no_critical_cycle_fourth_lift
#print axioms critical_actual_fourth_neighbor
#print axioms critical_actual_next_inlet_positive
end X07AdaptiveZeros.FrontFourCycle
