import P196.V3LateRefill.SourceContinuation

/-! Explicit ordinary inner reserves for the complete ten-edge block.
A starting inner count n+3 pays every intermediate original source guard,
and the endpoint inner count is again n+3. No neutral return is asserted. -/
namespace V3LateRefill.CounterLedger
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3MovingRecharge.Ordinary V3LateRefill.SourceContinuation
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def stock (s i : Nat) : Nat :=
  if s%12=0 then (if i=6 then 4 else 3)
  else (if i=3 ∨ i=4 ∨ i=5 ∨ i=7 ∨ i=8 then 2 else 3)

def counter (s n i : Nat) : Nat := n+stock s i

theorem stock_bound (s i : Nat) : 2≤stock s i := by
  unfold stock
  split <;> split <;> decide

theorem counter_endpoints (s n : Nat) :
    counter s n 0=n+3 ∧ counter s n 10=n+3 := by
  simp [counter,stock]

private theorem stock_period (s i : Nat) : stock (s%24) i=stock s i := by
  have h : (s%24)%12=s%12 := by omega
  simp only [stock,h]

private theorem finite_counter : ∀ s : Fin 24, ∀ i : Fin 10, s.val%6=0 →
    stock s.val (i.val+1)+2=
      stock s.val i.val+trim i.val+pC (s.val+4+i.val) := by
  decide +kernel

/-- Actual centre trims are retained at all ten intermediate sources. -/
theorem counter_step (s n i : Nat) (hs : s%6=0) (hi : i<10) :
    counter s n (i+1)+2=counter s n i+trim i+pC (s+4+i) := by
  have h := finite_counter ⟨s%24,Nat.mod_lt _ (by decide)⟩ ⟨i,hi⟩
    (by change (s%24)%6=0; omega)
  have hp : pC (s%24+4+i)=pC (s+4+i) := by
    simpa only [Nat.add_assoc] using (background_reduce s (4+i)).2.2.2.2.2.symm
  have h' : stock s (i+1)+2=stock s i+trim i+pC (s+4+i) := by
    simpa only [stock_period,hp] using h
  unfold counter
  omega

theorem source_guards (s n i : Nat) : 2≤counter s n i := by
  have h := stock_bound s i
  unfold counter
  omega

/-- The original finite source assumptions and initial reserves suffice.
No additional intermediate counter or LEFT-port premise is needed. -/
theorem ordinary_ten_from_reserves (s q outer n : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hout : 2≤outer) :
    (∀ i : Fin 10, ¬IsPal 10 (value s q outer (counter s n) P i.val)) ∧
    step 10 (step 10 (step 10 (step 10 (step 10 (step 10 (step 10 (step 10
      (step 10 (step 10 (value s q outer (counter s n) P 0))))))))))=
        value s q outer (counter s n) P 10 := by
  exact ordinary_ten_block s q outer (counter s n) P hs hP hU hout
    (fun i _ => source_guards s n i) (fun i hi => counter_step s n i hs hi)

#print axioms counter_endpoints
#print axioms counter_step
#print axioms source_guards
#print axioms ordinary_ten_from_reserves
end V3LateRefill.CounterLedger
