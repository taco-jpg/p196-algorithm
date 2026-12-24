import P196.V3LateRefill.PhaseFourteenJoin
import P196.V3LateRefill.OriginalSupply

/-! Guard-free ordinary eleven-edge block for original sources
P=A++[16,4,7]. The finite source suffix supplies the complete linked
phase14 carries; the original U prefix supplies every physical LEFT port.
Initial inner stock n+3 ends at n+2, and neutral stock q+4 ends at q. -/
namespace V3LateRefill.OriginalEleven
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3MovingRecharge.Ordinary
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem initial_bound (A : List Nat) (hA : ∀ z ∈ A,z≤18) :
    ∀ z ∈ A++[16,4,7],z≤18 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hA z hz
  · simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
    omega

theorem original_eleven_edges (s q : Nat) (A : List Nat)
    (hs : s%6=0) (hA : ∀ z ∈ A,z≤18)
    (hU : (U s).IsPrefix (A++[16,4,7])) :
    ∀ i : Fin 11, mwedgeOK 10 (trimEdge (s+4+i.val) (PhaseFourteenJoin.trim i.val)
      (PhaseFourteenJoin.junction s q (A++[16,4,7]) i.val)
      (PhaseFourteenJoin.junction s q (A++[16,4,7]) (i.val+1)))=true := by
  have h := OriginalSupply.original_supply s A hs hA
  exact PhaseFourteenJoin.eleven_original_edges s q (A++[16,4,7]) hs
    (initial_bound A hA) hU h.1 h.2.2

def startValue (s q outer n : Nat) (A : List Nat) : Nat :=
  val 10 (mwtm (B (s+4)) (U (s+4))
    (SourceContinuation.junction s (q+1) (A++[16,4,7]) 0)
    (V (s+4)) (C (s+4)) outer (n+3))

def endValue (s q outer n : Nat) (A : List Nat) : Nat :=
  val 10 (mwtm (B (s+15)) (U (s+15))
    (PhaseFourteenJoin.target s q (A++[16,4,7]))
    (V (s+15)) (C (s+15)) outer (n+2))

/-- The only hypotheses concern the original phase, bounded earlier
source, its original U prefix, and outer reserve. All carry, LEFT-port,
and intermediate inner-counter obligations are discharged. -/
theorem ordinary_eleven_from_original_suffix (s q outer n : Nat) (A : List Nat)
    (hs : s%6=0) (hA : ∀ z ∈ A,z≤18)
    (hU : (U s).IsPrefix (A++[16,4,7])) (hout : 2≤outer) :
    (∀ i : Fin 11,
      ¬IsPal 10 (PhaseFourteenJoin.value s q outer n (A++[16,4,7]) i.val)) ∧
    step 10 (step 10 (step 10 (step 10 (step 10 (step 10 (step 10 (step 10
      (step 10 (step 10 (step 10 (startValue s q outer n A)))))))))))=
        endValue s q outer n A := by
  have hsupply := OriginalSupply.original_supply s A hs hA
  have h := PhaseFourteenJoin.ordinary_eleven_block s q outer n (A++[16,4,7])
    hs (initial_bound A hA) hU hsupply.1 hsupply.2.2 hout
  have hstart : PhaseFourteenJoin.value s q outer n (A++[16,4,7]) 0=
      startValue s q outer n A := by
    simp only [PhaseFourteenJoin.value,PhaseFourteenJoin.junction,
      if_pos (by decide : 0<11),Nat.add_zero,
      (PhaseFourteenJoin.counter_endpoints s n).1,startValue]
  have hend : PhaseFourteenJoin.value s q outer n (A++[16,4,7]) 11=
      endValue s q outer n A := by
    simp only [PhaseFourteenJoin.value,PhaseFourteenJoin.junction,
      if_neg (by decide : ¬11<11),Nat.add_assoc,Nat.reduceAdd,
      (PhaseFourteenJoin.counter_endpoints s n).2,endValue]
  simpa only [hstart,hend] using h

#print axioms original_eleven_edges
#print axioms ordinary_eleven_from_original_suffix
end V3LateRefill.OriginalEleven
