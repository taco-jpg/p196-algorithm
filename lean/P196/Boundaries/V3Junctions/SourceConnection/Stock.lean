import P196.Boundaries.V3Junctions.SourceConnection.Regroup
import P196.Boundaries.V3Junctions.RefillSources.OriginalSplices

/-! Exact stock accounting for the complementary neutral-cap format.
The neutral update charges both copies proved in Regroup.  This is a
consequence of a literal cap factorization and the guarded original
counter equations, not an assertion of an accepted edge or a return. -/
namespace V3SourceConnection.Stock
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel

def reserve (t : Nat) (R : List Nat) (q k : Nat) : Nat :=
  2*R.length+q+6*k+(C t).length

private theorem port_length (t : Nat) (R : List Nat) (hn : R≠[]) :
    (capPort t R).length=3 := by
  by_cases ho : t%2=1
  · simp [capPort,ho,rightPort,norm_length,(background_sizes t).2]
  · cases hr : R.reverse with
    | nil =>
      have hR : R=[] := by simpa using congrArg List.reverse hr
      exact False.elim (hn hR)
    | cons x S =>
      simp [capPort,ho,hr,evenRightPort,norm_length,(background_sizes t).2]

private theorem centre_balance (t : Nat) :
    (C (t+1)).length+6*pC t=(C t).length+growth t+6 := by
  have hc : (C (t+1)).length=((C t).length+growth t)%6 := by
    simp only [C,List.length_map,List.length_range,growth]
    omega
  rw [hc]
  unfold pC
  have h := Nat.mod_add_div ((C t).length+growth t) 6
  omega

/-- Exact one-step conserved stock.  The cap factorization uses the full
actual cap plus its full actual port, including zero or multiple trims.
The two counter equations expose the required source reserves explicitly. -/
theorem conserved_step (t j p q qnext k knext : Nat) (R Rnext : List Nat)
    (hn : R≠[])
    (hfactor : capNext t R++capPort t R=
      List.replicate j 9++(Rnext++rp (V (t+1)) p))
    (hneutral : qnext+growth t=q+2*j)
    (hinner : knext+2=k+p+pC t) :
    reserve (t+1) Rnext qnext knext=reserve t R q k := by
  have hl := congrArg List.length hfactor
  simp only [List.length_append,V3RefillSources.cap_length,port_length t R hn,
    List.length_replicate,length_rp,(background_sizes (t+1)).2] at hl
  have hc := centre_balance t
  unfold reserve
  omega

/-- At a returning centre phase, simultaneous nondecrease of cap length,
neutral stock, and inner stock forces all three to be unchanged.  A source
return cannot silently gain either stock while holding the cap fixed. -/
theorem nondecreasing_return_exact (s t q qnext k knext : Nat)
    (R Rnext : List Nat) (hcentre : (C s).length=(C t).length)
    (hreserve : reserve t Rnext qnext knext=reserve s R q k)
    (hcap : R.length≤Rnext.length) (hq : q≤qnext) (hk : k≤knext) :
    Rnext.length=R.length ∧ qnext=q ∧ knext=k := by
  unfold reserve at hreserve
  omega

#print axioms conserved_step
#print axioms nondecreasing_return_exact
end V3SourceConnection.Stock
