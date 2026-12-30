import P196.Boundaries.V3Junctions.SourceConnection.Attainment
import P196.Boundaries.V3Junctions.SourceConnection.Regroup
import P196.Boundaries.V3Junctions.ComplementBuffer.Buffer

/-! Two equivalent actual cuts in the source-attainment pair.  The odd
absorption consumes the corresponding complementary buffer; no extra
buffer or inner tile is silently retained. -/
namespace V3SourceConnection.Cuts
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3SourceConnection.Regroup
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def shortMiddle : List Nat := [2,5,4,6,5,2]
def shortAttained : List Nat := [5,10,8,12,10,4]

theorem middle_split (t : Nat) (ht : t%6=5) :
    V3SourceConnection.middle=shortMiddle++V t := by
  simp [V3SourceConnection.middle,shortMiddle,V,ht,N76AssemblyMod11.innerBands]

theorem attained_split (t : Nat) (ht : t%6=0) :
    attained=shortAttained++V t := by
  simp [attained,shortAttained,V,ht,N76AssemblyMod11.innerBands]

theorem short_middle_cap (t : Nat) (ht : t%6=5) :
    highCarry t shortMiddle=0 ∧ capIn t shortMiddle=1 ∧
    exitLow t shortMiddle=0 ∧ capNext t shortMiddle=shortAttained ∧
    capPort t shortMiddle=V (t+1) := by
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  have ho : t%2=1 := by omega
  have hh : highCarry t shortMiddle=0 := by simp [highCarry,shortMiddle,norm_cons,hd]
  have hi : capIn t shortMiddle=1 := by simp [capIn,hh]
  change capIn t [2,5,4,6,5,2]=1 at hi
  refine ⟨hh,hi,?_,?_,?_⟩
  · simp [exitLow,shortMiddle,hi,norm_cons]
  · simp [capNext,ho,capOdd,hi,shortMiddle,shortAttained,norm_cons,hd]
  · have hp := (odd_port_arithmetic t 0 0 ho (by decide) (by decide)).2.mpr rfl
    simpa [capPort,ho,hi,shortMiddle,norm_cons] using hp

/-- Peeling X's actual trailing V gives the complete two-inner-tile
version of the same even raw splice. -/
theorem producer_trim_two (t q : Nat) (m : V3RefillFibre.RefillGauge)
    (A : List Nat) (ht : t%6=4)
    (hJ : ∀ v ∈ word A (q+1) (producer m), v≤18)
    (hin : lowCarry t A=0) :
    mwNextJ 10 (B t) (U t) (word A (q+1) (producer m)) (V t) (C t)=
      U (t+1) ++ (word (leftEven t A 0 1) q shortMiddle ++ rp (V (t+1)) 2) := by
  have h := producer_complete_splice t q m A ht hJ hin
  rw [middle_split (t+1) (by omega)] at h
  simpa [word,rp,List.append_assoc] using h

/-- Absorbing the actual next V gives Y as the whole new RIGHT cap.
The actual LEFT inlet and odd original LEFT port remain explicit. -/
theorem short_middle_zero_trim (t q : Nat) (A : List Nat)
    (ht : t%6=5) (hJ : ∀ v ∈ word A q shortMiddle, v≤18)
    (hin : lowCarry t A=1)
    (hleft : leftPort t (norm 10 A.reverse 0).2=U (t+1)) :
    mwNextJ 10 (B t) (U t) (word A q shortMiddle) (V t) (C t)=
      U (t+1) ++ word (leftOdd t A 0) q attained := by
  obtain ⟨hh,hi,hf,hn,hp⟩ := short_middle_cap t ht
  have hop : lowCarry t A+highCarry t shortMiddle=1 := by rw [hin,hh]
  have h := cap_odd_transport t A shortMiddle q (by omega) hJ hop
  rw [hh,hleft,hn,hp] at h
  rw [attained_split (t+1) (by omega)]
  simpa only [word,List.append_assoc] using h

/-- The one unabsorbed outside buffer evolves to its exact defect word,
computed from the actual earlier prefix carry. -/
theorem remaining_prefix (t : Nat) (P : List Nat) (ht : t%6=5)
    (hP : ∀ v ∈ P, v≤18) :
    leftOdd t (P++buffer t) 1=leftOdd t P 1++defect t (lowCarry t P) := by
  have hR : ∀ v ∈ shortMiddle, v≤18 := by simp [shortMiddle]
  have hc := short_middle_cap t ht
  have h := odd_buffer_transport t P shortMiddle (by omega) hP hR hc.2.2.2.2
  simpa only [oddPrefix,hc.2.2.1,Nat.sub_zero] using h

/-- An actual RIGHT V absorption removes precisely the nearest matching
complementary buffer, leaving the computed defect in the outside prefix. -/
theorem absorption_uses_buffer (t q : Nat) (P : List Nat) (c : Nat)
    (ht : t%6=5) :
    correlated ((P++defect t c)++buffer (t+1)) q shortAttained ++ V (t+1)=
      correlated (P++defect t c) q attained := by
  have h := tile_regroup (P++defect t c) shortAttained (V (t+1)) q 1
  rw [attained_split (t+1) (by omega)]
  simpa [rp,buffer] using h.symm

#print axioms middle_split
#print axioms attained_split
#print axioms short_middle_cap
#print axioms producer_trim_two
#print axioms short_middle_zero_trim
#print axioms remaining_prefix
#print axioms absorption_uses_buffer
end V3SourceConnection.Cuts
