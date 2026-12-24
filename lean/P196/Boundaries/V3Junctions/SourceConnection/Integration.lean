import P196.Boundaries.V3Junctions.SourceConnection.Cuts
import P196.Boundaries.V3Junctions.SourceConnection.WeakRefill

/-! The genuine producer trim2/trim0 pair feeds the one-guard refill repair.
All four equations are original whole-word splices. The two actual odd
outer ports remain explicit; no cap return or sustainable stock is assumed. -/
namespace V3SourceConnection.Integration
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3RefillFibre.BufferedPair V3SourceConnection.Regroup
open V3SourceConnection.WeakRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def startState (t q : Nat) (m : RefillGauge) (P : List Nat) : List Nat :=
  word ((P++buffer t)++dual (producer m)) (q+2) (producer m)

def cutState (t q : Nat) (P : List Nat) : List Nat :=
  word (secondPrefix t P++dual Cuts.shortMiddle) (q+1) Cuts.shortMiddle

def attainedState (t q : Nat) (P : List Nat) : List Nat :=
  word (returnedPrefix t P++dual attained) (q+1) attained

def refillState (t q : Nat) (P : List Nat) : List Nat :=
  word ((weakMiddle (t+2) (balancedPrefix t P)++buffer (t+3))++
    dual (nineEntryTarget 5)) q (nineEntryTarget 5)

def finalCap : List Nat := [10,14,9,2,9,10]

def finishState (t q : Nat) (P : List Nat) : List Nat :=
  word (repairedPrefix (t+2) (balancedPrefix t P)++dual finalCap) q finalCap

private theorem short_bound : ∀ v ∈ Cuts.shortMiddle, v≤18 := by
  simp [Cuts.shortMiddle]

private theorem returned_bound (t : Nat) (P : List Nat) :
    ∀ v ∈ returnedPrefix t P, v≤18 := by
  unfold returnedPrefix leftOdd
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) _ _ v hv
    omega
  · intro v hv
    have h := norm_digit_lt 10 (by decide) _ _ v (List.mem_reverse.mp hv)
    omega

private theorem balanced_bound (t : Nat) (P : List Nat) (ht : t%6=4) :
    ∀ v ∈ balancedPrefix t P, v≤18 := by
  have hp := (Cuts.short_middle_cap (t+1) (by omega)).2.2.2.2
  have h := balanced_return_weak t P Cuts.shortMiddle (by omega) short_bound
    (by simpa only [Nat.add_assoc] using hp)
  intro v hv
  exact returned_bound t P v (by rw [h]; exact List.mem_append_left _ hv)

/-- Exact producer pair with RIGHT trims2 and0. The second complete
splice absorbs the produced V into the attained cap and consumes its
matching LEFT buffer; only the computed returned prefix remains. -/
theorem producer_balanced_pair (t q : Nat) (m : RefillGauge) (P : List Nat)
    (ht : t%6=4) (hP : ∀ v ∈ P, v≤18)
    (hleft : leftPort (t+1)
      (norm 10 (secondPrefix t P).reverse
        (1-exitLow (t+1) Cuts.shortMiddle)).2=U (t+2)) :
    mwNextJ 10 (B t) (U t) (startState t q m P) (V t) (C t)=
      U (t+1) ++ (cutState t q P ++ rp (V (t+1)) 2) ∧
    mwNextJ 10 (B (t+1)) (U (t+1)) (cutState t q P) (V (t+1)) (C (t+1))=
      U (t+2) ++ attainedState t q P := by
  have he : t%2=0 := by omega
  obtain ⟨hh,hi,hn,hp⟩ := producer_cap t m ht
  have hrefill : capNext t (producer m)=Cuts.shortMiddle++V (t+1) := by
    rw [hn,Cuts.middle_split (t+1) (by omega)]
  constructor
  · have h := even_refill_splice t (q+1) (1+9*m.k8.val) P
      [12,2+9*m.k1.val,2+9*m.k2.val,4+9*m.k3.val,1+9*m.k4.val,
        1+9*m.k5.val,4+9*m.k6.val,1+9*m.k7.val] Cuts.shortMiddle
      he hP (by simpa [producer] using producer_bounded m)
      (by simpa [producer] using hp) (by simpa [producer] using hrefill)
    simpa [startState,cutState,producer,rp,List.append_assoc,Nat.add_assoc] using h
  · have hcap := Cuts.short_middle_cap (t+1) (by omega)
    have h := odd_refill_splice t (q+1) P Cuts.shortMiddle he short_bound
      (by simpa only [Nat.add_assoc] using hcap.2.2.2.2) hleft
    rw [hcap.2.2.2.1] at h
    have hr :
        word ((returnedPrefix t P++buffer (t+2))++dual Cuts.shortAttained)
          (q+1) Cuts.shortAttained ++ V (t+2)=attainedState t q P := by
      have hreg := tile_regroup (returnedPrefix t P) Cuts.shortAttained (V (t+2)) (q+1) 1
      simpa only [attainedState,Cuts.attained_split (t+2) (by omega),
        correlated,rp,List.append_nil,buffer] using hreg.symm
    exact h.trans (congrArg (fun X => U (t+2)++X) hr)

/-- The actual attained cap repairs the one-guard prefix left by the
balanced producer cut. Both RIGHT ports and the complete source bounds
are discharged; only the actual odd outer LEFT port is retained. -/
theorem attained_weak_refill_pair (t q : Nat) (P : List Nat)
    (ht : t%6=4)
    (hleft : leftPort (t+3)
      (norm 10 (weakMiddle (t+2) (balancedPrefix t P)++buffer (t+3)).reverse
        (1-exitLow (t+3) (nineEntryTarget 5))).2=U (t+4)) :
    mwNextJ 10 (B (t+2)) (U (t+2)) (attainedState t q P) (V (t+2)) (C (t+2))=
      U (t+3) ++ (refillState t q P ++ rp (V (t+3)) 2) ∧
    mwNextJ 10 (B (t+3)) (U (t+3)) (refillState t q P) (V (t+3)) (C (t+3))=
      U (t+4) ++ (finishState t q P ++ V (t+4)) := by
  have ht0 : (t+2)%6=0 := by omega
  have hg : highCarry (t+2) attained=0 ∧ capIn (t+2) attained=1 ∧
      capNext (t+2) attained=nineEntryTarget 5++V ((t+2)+1) ∧
      capPort (t+2) attained=V ((t+2)+1) := by
    simpa only [←attained_in_fibre] using
      gauge_refill_cap (t+2) 5 attainedGauge ht0 (by decide)
  have hY : ∀ v ∈ [5,10,8,12,10,4,10,10]++[4], v≤18 := by simp
  have hF : ∀ v ∈ nineEntryTarget 5, v≤18 := by simp [nineEntryTarget]
  have hnext := nine_entry_phase1 (t+2) 5 ht0 (by decide)
  have h := weak_refill_pair (t+2) q 4 (balancedPrefix t P)
    [5,10,8,12,10,4,10,10] (nineEntryTarget 5) (by omega)
    (balanced_bound t P ht) hY hF
    (by simpa only [attained,List.cons_append,List.nil_append] using hg.2.2.2)
    (by simpa only [attained,List.cons_append,List.nil_append] using hg.2.2.1)
    hnext.2.2.2 (by simpa only [Nat.add_assoc] using hleft)
  have hp := (Cuts.short_middle_cap (t+1) (by omega)).2.2.2.2
  have hb := balanced_return_weak t P Cuts.shortMiddle (by omega) short_bound
    (by simpa only [Nat.add_assoc] using hp)
  rw [hnext.2.2.1] at h
  simpa [attainedState,refillState,finishState,finalCap,attained,hb,rp,
    List.append_assoc,Nat.add_assoc] using h

/-- Four consecutive complete original splices, for every symbolic
producer and bounded outside prefix, with exact neutral counts q+2,q+1,q+1,q,q.
The two odd physical LEFT ports are stated at their actual computed words. -/
theorem producer_refill_block (t q : Nat) (m : RefillGauge) (P : List Nat)
    (ht : t%6=4) (hP : ∀ v ∈ P, v≤18)
    (hleft1 : leftPort (t+1)
      (norm 10 (secondPrefix t P).reverse
        (1-exitLow (t+1) Cuts.shortMiddle)).2=U (t+2))
    (hleft2 : leftPort (t+3)
      (norm 10 (weakMiddle (t+2) (balancedPrefix t P)++buffer (t+3)).reverse
        (1-exitLow (t+3) (nineEntryTarget 5))).2=U (t+4)) :
    mwNextJ 10 (B t) (U t) (startState t q m P) (V t) (C t)=
      U (t+1) ++ (cutState t q P ++ rp (V (t+1)) 2) ∧
    mwNextJ 10 (B (t+1)) (U (t+1)) (cutState t q P) (V (t+1)) (C (t+1))=
      U (t+2) ++ attainedState t q P ∧
    mwNextJ 10 (B (t+2)) (U (t+2)) (attainedState t q P) (V (t+2)) (C (t+2))=
      U (t+3) ++ (refillState t q P ++ rp (V (t+3)) 2) ∧
    mwNextJ 10 (B (t+3)) (U (t+3)) (refillState t q P) (V (t+3)) (C (t+3))=
      U (t+4) ++ (finishState t q P ++ V (t+4)) := by
  have h1 := producer_balanced_pair t q m P ht hP hleft1
  have h2 := attained_weak_refill_pair t q P ht hleft2
  exact ⟨h1.1,h1.2,h2.1,h2.2⟩

#print axioms producer_balanced_pair
#print axioms attained_weak_refill_pair
#print axioms producer_refill_block
end V3SourceConnection.Integration
