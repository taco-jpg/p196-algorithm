import P196.Boundaries.V3Junctions.RefillFibre.Gauge

/-! A symbolic source-attainment branch of the complete refund fibre.
The carry-gauge mechanism is the published W14/N28 mechanism.  This file
does not assert a source return, an invariant junction, or a decimal witness. -/
namespace V3SourceConnection
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def producer (m : RefillGauge) : List Nat :=
  [12,2+9*m.k1.val,2+9*m.k2.val,4+9*m.k3.val,1+9*m.k4.val,
    1+9*m.k5.val,4+9*m.k6.val,1+9*m.k7.val,1+9*m.k8.val]

def middle : List Nat := [2,5,4,6,5,2,5,5,2]
def attained : List Nat := [5,10,8,12,10,4,10,10,4]

def attainedGauge : RefillGauge :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,
    ⟨0,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩⟩

private theorem qreset (s k c : Nat) (hs1 : 1≤s) (hs8 : s≤8)
    (hk : k≤1) (hc : c≤1) : (s+9*k+c)/10=k := by omega
private theorem rreset (s k c : Nat) (hs1 : 1≤s) (hs8 : s≤8)
    (hk : k≤1) (hc : c≤1) : (s+9*k+c)%10=s+c-k := by omega
private theorem pair_reset (s u k l : Nat) (hs : 1≤s) (hu : 1≤u)
    (hk : k≤1) (hl : l≤1) : (s+k-l)+(u+l-k)=s+u := by omega
private theorem first_reset (k : Nat) (hk : k≤1) : (3-k)+(2+k)=5 := by omega
private theorem tail_bound (k : Nat) (hk : k≤1) : 1+9*k≤18 := by omega
private theorem tail_one (t k c : Nat) (ht : t%6=4) (hk : k≤1) :
    tailAllowed t (1+9*k) c := by
  simp [tailAllowed,ht]
  omega

theorem producer_bounded (m : RefillGauge) : ∀ v ∈ producer m, v≤18 := by
  have h1 := m.k1.isLt
  have h2 := m.k2.isLt
  have h3 := m.k3.isLt
  have h4 := m.k4.isLt
  have h5 := m.k5.isLt
  have h6 := m.k6.isLt
  have h7 := m.k7.isLt
  have h8 := m.k8.isLt
  intro v hv
  simp only [producer,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals omega

#print axioms producer_bounded

/-- Every internal gauge choice has the same actual phase-four successor
and the complete original right port. No inlet is chosen independently. -/
theorem producer_cap (t : Nat) (m : RefillGauge) (ht : t%6=4) :
    highCarry t (producer m)=1 ∧ capIn t (producer m)=0 ∧
    capNext t (producer m)=middle ∧ capPort t (producer m)=V (t+1) := by
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  have he : t%2=0 := by omega
  have ho : ¬t%2=1 := by omega
  let k1 := m.k1.val
  have hk1 : k1≤1 := Nat.le_of_lt_succ m.k1.isLt
  let k2 := m.k2.val
  have hk2 : k2≤1 := Nat.le_of_lt_succ m.k2.isLt
  let k3 := m.k3.val
  have hk3 : k3≤1 := Nat.le_of_lt_succ m.k3.isLt
  let k4 := m.k4.val
  have hk4 : k4≤1 := Nat.le_of_lt_succ m.k4.isLt
  let k5 := m.k5.val
  have hk5 : k5≤1 := Nat.le_of_lt_succ m.k5.isLt
  let k6 := m.k6.val
  have hk6 : k6≤1 := Nat.le_of_lt_succ m.k6.isLt
  let k7 := m.k7.val
  have hk7 : k7≤1 := Nat.le_of_lt_succ m.k7.isLt
  let k8 := m.k8.val
  have hk8 : k8≤1 := Nat.le_of_lt_succ m.k8.isLt
  have qh0 : (12+k1)/10=1 := by omega
  have rh0 : (12+k1)%10=2+k1 := by omega
  have ql1 : (2+9*k1+1)/10=k1 := qreset 2 k1 1 (by decide) (by decide) hk1 (by decide)
  have qh1 : (2+9*k1+k2)/10=k1 := qreset 2 k1 k2 (by decide) (by decide) hk1 hk2
  have rl1 : (2+9*k1+1)%10=3-k1 := by simpa using rreset 2 k1 1 (by decide) (by decide) hk1 (by decide)
  have rh1 : (2+9*k1+k2)%10=2+k2-k1 := rreset 2 k1 k2 (by decide) (by decide) hk1 hk2
  have ql2 : (2+9*k2+k1)/10=k2 := qreset 2 k2 k1 (by decide) (by decide) hk2 hk1
  have qh2 : (2+9*k2+k3)/10=k2 := qreset 2 k2 k3 (by decide) (by decide) hk2 hk3
  have rl2 : (2+9*k2+k1)%10=2+k1-k2 := rreset 2 k2 k1 (by decide) (by decide) hk2 hk1
  have rh2 : (2+9*k2+k3)%10=2+k3-k2 := rreset 2 k2 k3 (by decide) (by decide) hk2 hk3
  have ql3 : (4+9*k3+k2)/10=k3 := qreset 4 k3 k2 (by decide) (by decide) hk3 hk2
  have qh3 : (4+9*k3+k4)/10=k3 := qreset 4 k3 k4 (by decide) (by decide) hk3 hk4
  have rl3 : (4+9*k3+k2)%10=4+k2-k3 := rreset 4 k3 k2 (by decide) (by decide) hk3 hk2
  have rh3 : (4+9*k3+k4)%10=4+k4-k3 := rreset 4 k3 k4 (by decide) (by decide) hk3 hk4
  have ql4 : (1+9*k4+k3)/10=k4 := qreset 1 k4 k3 (by decide) (by decide) hk4 hk3
  have qh4 : (1+9*k4+k5)/10=k4 := qreset 1 k4 k5 (by decide) (by decide) hk4 hk5
  have rl4 : (1+9*k4+k3)%10=1+k3-k4 := rreset 1 k4 k3 (by decide) (by decide) hk4 hk3
  have rh4 : (1+9*k4+k5)%10=1+k5-k4 := rreset 1 k4 k5 (by decide) (by decide) hk4 hk5
  have ql5 : (1+9*k5+k4)/10=k5 := qreset 1 k5 k4 (by decide) (by decide) hk5 hk4
  have qh5 : (1+9*k5+k6)/10=k5 := qreset 1 k5 k6 (by decide) (by decide) hk5 hk6
  have rl5 : (1+9*k5+k4)%10=1+k4-k5 := rreset 1 k5 k4 (by decide) (by decide) hk5 hk4
  have rh5 : (1+9*k5+k6)%10=1+k6-k5 := rreset 1 k5 k6 (by decide) (by decide) hk5 hk6
  have ql6 : (4+9*k6+k5)/10=k6 := qreset 4 k6 k5 (by decide) (by decide) hk6 hk5
  have qh6 : (4+9*k6+k7)/10=k6 := qreset 4 k6 k7 (by decide) (by decide) hk6 hk7
  have rl6 : (4+9*k6+k5)%10=4+k5-k6 := rreset 4 k6 k5 (by decide) (by decide) hk6 hk5
  have rh6 : (4+9*k6+k7)%10=4+k7-k6 := rreset 4 k6 k7 (by decide) (by decide) hk6 hk7
  have ql7 : (1+9*k7+k6)/10=k7 := qreset 1 k7 k6 (by decide) (by decide) hk7 hk6
  have qh7 : (1+9*k7+k8)/10=k7 := qreset 1 k7 k8 (by decide) (by decide) hk7 hk8
  have rl7 : (1+9*k7+k6)%10=1+k6-k7 := rreset 1 k7 k6 (by decide) (by decide) hk7 hk6
  have rh7 : (1+9*k7+k8)%10=1+k8-k7 := rreset 1 k7 k8 (by decide) (by decide) hk7 hk8
  have ql8 : (1+9*k8+k7)/10=k8 := qreset 1 k8 k7 (by decide) (by decide) hk8 hk7
  have qh8 : (1+9*k8)/10=k8 := by simpa using qreset 1 k8 0 (by decide) (by decide) hk8 (by decide)
  have rl8 : (1+9*k8+k7)%10=1+k7-k8 := rreset 1 k8 k7 (by decide) (by decide) hk8 hk7
  have rh8 : (1+9*k8)%10=1-k8 := by simpa using rreset 1 k8 0 (by decide) (by decide) hk8 (by decide)
  have hh : highCarry t (producer m)=1 := by
    change highCarry t [12,2+9*k1,2+9*k2,4+9*k3,1+9*k4,1+9*k5,4+9*k6,1+9*k7,1+9*k8]=1
    simp [highCarry,norm_cons,hd,qh0,qh1,qh2,qh3,qh4,qh5,qh6,qh7,qh8]
  have hi : capIn t (producer m)=0 := by simp [capIn,hh]
  change highCarry t [12,2+9*k1,2+9*k2,4+9*k3,1+9*k4,1+9*k5,4+9*k6,1+9*k7,1+9*k8]=1 at hh
  change capIn t [12,2+9*k1,2+9*k2,4+9*k3,1+9*k4,1+9*k5,4+9*k6,1+9*k7,1+9*k8]=0 at hi
  refine ⟨hh,hi,?_,?_⟩
  · have hp1 : (3-k1)+(2+k1)=5 := first_reset k1 hk1
    have hp2 : (2+k1-k2)+(2+k2-k1)=4 := pair_reset 2 2 k1 k2 (by decide) (by decide) hk1 hk2
    have hp3 : (4+k2-k3)+(2+k3-k2)=6 := pair_reset 4 2 k2 k3 (by decide) (by decide) hk2 hk3
    have hp4 : (1+k3-k4)+(4+k4-k3)=5 := pair_reset 1 4 k3 k4 (by decide) (by decide) hk3 hk4
    have hp5 : (1+k4-k5)+(1+k5-k4)=2 := pair_reset 1 1 k4 k5 (by decide) (by decide) hk4 hk5
    have hp6 : (4+k5-k6)+(1+k6-k5)=5 := pair_reset 4 1 k5 k6 (by decide) (by decide) hk5 hk6
    have hp7 : (1+k6-k7)+(4+k7-k6)=5 := pair_reset 1 4 k6 k7 (by decide) (by decide) hk6 hk7
    have hp8 : (1+k7-k8)+(1+k8-k7)=2 := pair_reset 1 1 k7 k8 (by decide) (by decide) hk7 hk8
    change capNext t [12,2+9*k1,2+9*k2,4+9*k3,1+9*k4,1+9*k5,4+9*k6,1+9*k7,1+9*k8]=middle
    simp [capNext,ho,capEven,hi,hh,norm_cons,hd,middle,qh0,rh0,
      ql1,qh1,ql2,qh2,ql3,qh3,ql4,qh4,ql5,qh5,ql6,qh6,ql7,qh7,ql8,qh8,
      rl1,rh1,rl2,rh2,rl3,rh3,rl4,rh4,rl5,rh5,rl6,rh6,rl7,rh7,rl8,rh8,
      hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8]
  · have hx : 1+9*k8≤18 := tail_bound k8 hk8
    have htail : tailAllowed t (1+9*k8) k7 := tail_one t k8 k7 ht hk8
    have hp := (even_right_port t (1+9*k8) k7 he hx hk7).mpr htail
    change capPort t [12,2+9*k1,2+9*k2,4+9*k3,1+9*k4,1+9*k5,4+9*k6,1+9*k7,1+9*k8]=V (t+1)
    simpa [capPort,ho,hi,norm_cons,ql1,ql2,ql3,ql4,ql5,ql6,ql7] using hp

#print axioms producer_cap

theorem middle_cap (t : Nat) (ht : t%6=5) :
    highCarry t middle=0 ∧ capIn t middle=1 ∧
    capNext t middle=attained ∧ capPort t middle=V (t+1) := by
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  have ho : t%2=1 := by omega
  have hh : highCarry t middle=0 := by simp [highCarry,middle,norm_cons,hd]
  have hi : capIn t middle=1 := by simp [capIn,hh]
  change capIn t [2,5,4,6,5,2,5,5,2]=1 at hi
  refine ⟨hh,hi,?_,?_⟩
  · simp [capNext,ho,capOdd,hi,middle,attained,norm_cons,hd]
  · have hp := (odd_port_arithmetic t 0 0 ho (by decide) (by decide)).2.mpr rfl
    simpa [capPort,ho,hi,middle,norm_cons] using hp

theorem attained_in_fibre : attained=gaugeRefillSource 5 attainedGauge := rfl

/-- First complete original raw splice, with the actual LEFT inlet0. -/
theorem producer_complete_splice (t q : Nat) (m : RefillGauge) (A : List Nat)
    (ht : t%6=4) (hJ : ∀ v ∈ word A (q+1) (producer m), v≤18)
    (hin : lowCarry t A=0) :
    mwNextJ 10 (B t) (U t) (word A (q+1) (producer m)) (V t) (C t)=
      U (t+1) ++ (word (leftEven t A 0 1) q middle ++ V (t+1)) := by
  obtain ⟨hh,hi,hn,hp⟩ := producer_cap t m ht
  have hop : lowCarry t A+highCarry t (producer m)=1 := by rw [hin,hh]
  have h := cap_even_transport t A
    [12,2+9*m.k1.val,2+9*m.k2.val,4+9*m.k3.val,1+9*m.k4.val,
      1+9*m.k5.val,4+9*m.k6.val,1+9*m.k7.val] q (1+9*m.k8.val)
    (by omega) (by simpa [producer] using hJ) (by simpa [producer] using hop)
  change mwNextJ 10 (B t) (U t) (word A (q+1) (producer m)) (V t) (C t)=
    U (t+1) ++ (leftEven t A (capIn t (producer m)) (highCarry t (producer m)) ++
      (List.replicate q 9 ++ (capNext t (producer m) ++ capPort t (producer m)))) at h
  rw [hi,hh,hn,hp] at h
  simpa only [word,List.append_assoc] using h

/-- Second original raw splice.  Its actual odd outer port remains an
explicit obligation; source attainment does not establish that port. -/
theorem middle_complete_splice (t q : Nat) (A : List Nat)
    (ht : t%6=5) (hJ : ∀ v ∈ word A q middle, v≤18)
    (hin : lowCarry t A=1)
    (hleft : leftPort t (norm 10 A.reverse 0).2=U (t+1)) :
    mwNextJ 10 (B t) (U t) (word A q middle) (V t) (C t)=
      U (t+1) ++ (word (leftOdd t A 0) q attained ++ V (t+1)) := by
  obtain ⟨hh,hi,hn,hp⟩ := middle_cap t ht
  have hop : lowCarry t A+highCarry t middle=1 := by rw [hin,hh]
  have h := cap_odd_transport t A middle q (by omega) hJ hop
  rw [hh,hleft,hn,hp] at h
  simpa only [word,List.append_assoc] using h

/-- The attained representative supplies the exact two-tile refund.  The
identity does not supply another producer or close either counter ledger. -/
theorem attained_refund_splice (t q : Nat) (A : List Nat)
    (ht : t%6=0) (hJ : ∀ v ∈ word A (q+1) attained, v≤18)
    (hin : lowCarry t A=1) :
    mwNextJ 10 (B t) (U t) (word A (q+1) attained) (V t) (C t)=
      U (t+1) ++ (word (leftEven t A 1 0) q (nineEntryTarget 5) ++ rp (V (t+1)) 2) := by
  simpa only [←attained_in_fibre] using
    gauge_refill_complete_splice t 5 q attainedGauge A ht (by decide)
      (by simpa only [←attained_in_fibre] using hJ) hin

#print axioms middle_cap
#print axioms attained_in_fibre
#print axioms producer_complete_splice
#print axioms middle_complete_splice
#print axioms attained_refund_splice
end V3SourceConnection
