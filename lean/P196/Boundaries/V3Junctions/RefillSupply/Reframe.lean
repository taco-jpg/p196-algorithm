import P196.Boundaries.V3Junctions.RefillSupply.Supply

/-! Every permitted first-pair cut represents the same complete terminal
template once the actual retained tiles and neutral emission are charged.
The two source-counter ledgers are literal natural-number equalities;
no future edge, returning cap, or invariant is inferred. -/
namespace V3RefillSupply.Reframe
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer V3ComplementBuffer.Boundary
open V3SourceConnection.Regroup V3RefillCompatibility.PostRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- All complete original first-pair moving cuts give the same COMPLETE
mwtm coefficient list, with the original inner counter restored in the
full-buffer, six-coefficient-cap frame. This charges both copies of an
emitted neutral cell and all retained V tiles. It does not assume equality
of represented numbers and does not assert any following splice. -/
theorem all_cuts_same_template
    (t a n q1 q2 j0 p0 j1 p1 outer k k1 k2 : Nat) (P P1 P2 R1 R2 : List Nat)
    (ht : t%6=2) (ha : a≤7) (hP : ∀ z ∈ P, z≤18)
    (hmid : lowCarry (t+1) (middle t P)=1)
    (hq1 : q1=n+2*j0) (hq2 : q2=q1+2*j1)
    (hlen1 : P1.length+3=(P++buffer t).length+1+3*p0)
    (hlen2 : P2.length+3=P1.length+3*p1)
    (hinner0 : k1+2=k+p0+pC t)
    (hinner1 : k2+2=k1+p1+pC (t+1))
    (hstep0 : mwNextJ 10 (B t) (U t)
      (correlated (P++buffer t) (n+1) (returned a)) (V t) (C t)=
      U (t+1) ++ (correlated P1 q1 R1++rp (V (t+1)) p0))
    (hstep1 : mwNextJ 10 (B (t+1)) (U (t+1))
      (correlated P1 q1 R1) (V (t+1)) (C (t+1))=
      U (t+2) ++ (correlated P2 q2 R2++rp (V (t+2)) p1)) :
    mwtm (B (t+2)) (U (t+2)) (correlated P2 q2 R2) (V (t+2)) (C (t+2)) outer k2=
      mwtm (B (t+2)) (U (t+2))
        (correlated (advance t P++buffer (t+2)) n (second a))
        (V (t+2)) (C (t+2)) outer k := by
  obtain ⟨hj0,hq1n,hq2n,hp0,hj1,hja,hbudget,hP1,hR2,hframe⟩ :=
    V3RefillSupply.Supply.original_pair_supply
      t a n q1 q2 j0 p0 j1 p1 P P1 P2 R1 R2 ht ha hP hmid hq1 hq2 hlen1 hlen2 hstep0 hstep1
  have hc : pC t=1 ∧ pC (t+1)=1 := by
    constructor
    all_goals simp only [pC,C,List.length_map,List.length_range,growth]
    all_goals omega
  rw [hc.1] at hinner0
  rw [hc.2] at hinner1
  have hk : k2+(2-p0-p1)=k := by omega
  have hdec : second a=List.replicate j1 9++(second a).drop j1 := by
    have hj : j1=0 ∨ j1=1 := by omega
    rcases hj with rfl | rfl
    · simp
    · have ha2 := hja rfl
      subst a
      simp [second,x,y,z,v,h,u]
  have hj : correlated P2 q2 R2=
      correlated (advance t P++buffer (t+2)) n (second a)++rp (V (t+2)) (2-p0-p1) := by
    calc
      correlated P2 q2 R2=
          correlated P2 n (second a++rp (V (t+2)) (2-p0-p1)) := by
        rw [hq2n,hR2,←neutral_regroup]
        rw [←List.append_assoc,←hdec]
      _=correlated (P2++rp (dual (V (t+2))) (2-p0-p1)) n (second a)++
          rp (V (t+2)) (2-p0-p1) := tile_regroup _ _ _ _ _
      _=correlated (advance t P++buffer (t+2)) n (second a)++rp (V (t+2)) (2-p0-p1) := by
        change correlated (P2++rp (buffer (t+2)) (2-p0-p1)) n (second a)++_= _
        rw [hframe]
  rw [hj]
  simpa only [rp_zero,List.append_nil,List.nil_append,Nat.add_zero,hk] using
    mwtm_trim (B (t+2)) (U (t+2))
      (correlated (advance t P++buffer (t+2)) n (second a))
      (V (t+2)) (C (t+2)) 0 0 (2-p0-p1) 0 outer k2

#print axioms all_cuts_same_template
end V3RefillSupply.Reframe
