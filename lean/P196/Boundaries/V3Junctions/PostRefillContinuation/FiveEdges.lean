import P196.Boundaries.V3Junctions.PostRefillContinuation.AbsorbedPair

/-! A source-compatible block of five original physical transitions.
Both odd LEFT ports come from the same finite source U reserve. All
ordinary-step counters retain the actual full centre phase. -/
namespace V3PostRefillContinuation.FiveEdges
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer V3ComplementBuffer.Boundary
open V3PostRefillContinuation.OriginalPair V3PostRefillContinuation.ReachedPair
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def junction (s a q : Nat) (P : List Nat) (i : Nat) : List Nat :=
  match i with
  | 0 => start (s+4) a (q+2) (postPrefix s P)
  | 1 => intermediate (s+4) a (q+2) (postPrefix s P)
  | 2 => finish (s+4) a (q+2) (postPrefix s P)
  | 3 => Joined.target s a (q+1) P
  | 4 => AbsorbedPair.phase2Word s a q P
  | _ => AbsorbedPair.phase3Word s a q P

def trim (i : Nat) : Nat := if i=2 then 0 else 1

/-- Five original checks share all six complete junctions. No physical
LEFT-port premise remains: one literal source U tile supplies both ports.
The neutral counts are q+3,q+2,q+2,q+1,q+1,q; no reserve return is claimed. -/
theorem five_original_edges (s a q : Nat) (P : List Nat)
    (hs : s%6=0) (ha : a≤7) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    ∀ i : Fin 5, mwedgeOK 10 (trimEdge (s+4+i.val) (trim i.val)
      (junction s a q P i.val) (junction s a q P (i.val+1)))=true := by
  have hl := OuterPort.earlier_odd_left_port s P hs hP hU
  have h3 := Joined.reached_three_edges s a (q+1) P hs ha hP
    (by simpa only [postPrefix] using hl)
  have h2 := AbsorbedPair.reached_pair s a q P hs ha hP hU h3.2.2.2.1
  intro i
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
  rcases hi with hi | hi | hi | hi | hi
  · simpa only [hi,junction,trim,if_neg (by decide : ¬0=2),Nat.add_zero,
      Nat.reduceAdd,Nat.add_assoc] using h3.1
  · simpa only [hi,junction,trim,if_neg (by decide : ¬1=2),Nat.add_zero,
      Nat.reduceAdd,Nat.add_assoc] using h3.2.1
  · simpa only [hi,junction,trim,if_pos rfl,Nat.add_zero,Nat.reduceAdd,Nat.add_assoc]
      using h3.2.2.1
  · simpa only [hi,junction,trim,if_neg (by decide : ¬3=2),Nat.add_zero,
      Nat.reduceAdd,Nat.add_assoc] using h2.1
  · simpa only [hi,junction,trim,if_neg (by decide : ¬4=2),Nat.add_zero,
      Nat.reduceAdd,Nat.add_assoc] using h2.2.1

def value (s a q outer : Nat) (k : Nat → Nat) (P : List Nat) (i : Nat) : Nat :=
  val 10 (mwtm (B (s+4+i)) (U (s+4+i)) (junction s a q P i)
    (V (s+4+i)) (C (s+4+i)) outer (k i))

/-- The unchanged MovingWall theorem transfers each of the five
connected original checks to ordinary decimal reverse-and-add. Both
counter guards and all actual pC values remain explicit. -/
theorem ordinary_five_steps (s a q outer : Nat) (k : Nat → Nat) (P : List Nat)
    (hs : s%6=0) (ha : a≤7) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hout : 2≤outer) (hk : ∀ i<5,2≤k i)
    (hcounter : ∀ i<5,k (i+1)+2=k i+trim i+pC (s+4+i)) :
    ∀ i : Fin 5, ¬IsPal 10 (value s a q outer k P i.val) ∧
      step 10 (value s a q outer k P i.val)=value s a q outer k P (i.val+1) := by
  intro i
  have hc := five_original_edges s a q P hs ha hP hU i
  have h := mwedge_step hc outer (k i.val) hout (hk i.val i.isLt)
  have ho : outer+1+1-2=outer := by omega
  have hk' : k i.val+(trim i.val+pC (s+4+i.val))-2=k (i.val+1) := by
    have hh := hcounter i.val i.isLt
    omega
  simp only [trimEdge,edge,ho,Nat.add_assoc] at h
  simp only [Nat.add_assoc] at hk'
  rw [hk'] at h
  simpa only [value,Nat.add_assoc] using h

#print axioms five_original_edges
#print axioms ordinary_five_steps
end V3PostRefillContinuation.FiveEdges
