import P196.Boundaries.V3Junctions.RefillDomain.GaugeInverse
import P196.Boundaries.V3Junctions.ReturnContract.OriginalReturn

/-! The complete phase-five inverse is forced by an original correlated
splice. Both physical ports and the cap width are recovered from the word
equality and the stated neutral/prefix-length ledger, not assumed. -/
namespace V3RefillDomain.OriginalInverse
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
open V3ComplementBuffer.Transport V3RefillDomain.GaugeInverse
open V3ReturnContract.OriginalReturn V3SourceConnection.Regroup
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

/-- A complete original one-tile odd splice into the exact refund fibre
forces its width and symbolic predecessor. The actual outer LEFT port is
also recovered; no separate cap-image or RIGHT-port premise is supplied. -/
theorem original_odd_preimage_classification (t a q : Nat)
    (P Pnext R : List Nat) (m : RefillGauge)
    (ht : t%6=5) (ha : a≤7)
    (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ R, v≤18)
    (hop : lowCarry t P=1-rightCarry t)
    (hlen : Pnext.length=P.length)
    (hs : mwNextJ 10 (B t) (U t) (correlated P q R) (V t) (C t)=
      U (t+1)++(correlated Pnext q (gaugeRefillSource a m)++V (t+1))) :
    R.length=9 ∧
      leftPort t (norm 10 P.reverse (1-exitLow t R)).2=U (t+1) ∧
      ∃ r, r≤3 ∧ a=2*r+(1-g0 m)+g1 m ∧ R=oddPreimage m r := by
  have ho : t%2=1 := by omega
  have hraw := odd_raw_correlated t q P R ho hP hR hop
  let A := oddPrefix t P R
  have hA : A.length=P.length := by simp [A,oddPrefix,leftOdd,norm_length]
  have hleftlen : (leftPort t (norm 10 P.reverse (1-exitLow t R)).2).length=
      (U (t+1)).length := by
    simp [leftPort,length_mwYU,norm_length,(background_sizes t).1,
      (background_sizes (t+1)).1]
  have hparts := List.append_inj (hraw.symm.trans hs) hleftlen
  have hfull : word (A++dual (capNext t R)) q (capNext t R)++capPort t R=
      word (Pnext++dual (gaugeRefillSource a m)) q (gaugeRefillSource a m)++
        rp (V (t+1)) 1 := by
    simpa only [correlated,A,rp_succ,rp_zero,List.append_nil] using hparts.2
  have hportlen : (capPort t R).length=3 := by
    simp [capPort,ho,rightPort,norm_length,(background_sizes t).2]
  have hcut := extract_cut A Pnext (capNext t R) (gaugeRefillSource a m)
    (capPort t R) (V (t+1)) q q 0 1 hportlen (background_sizes (t+1)).2
    (by omega) (by omega) hfull
  have hcut' : capNext t R++capPort t R=gaugeRefillSource a m++V (t+1) := by
    simpa only [List.replicate_zero,List.nil_append,rp_succ,rp_zero,List.append_nil] using hcut
  have hcaplen : (capNext t R).length=(gaugeRefillSource a m).length := by
    have h := congrArg List.length hcut'
    simp only [List.length_append,hportlen,(background_sizes (t+1)).2] at h
    omega
  have hc := List.append_inj hcut' hcaplen
  have hwidth : R.length=9 := by
    simpa only [V3RefillSources.cap_length,gaugeRefillSource,List.length_cons,List.length_nil] using hcaplen
  exact ⟨hwidth,hparts.1,odd_preimage_classification t a R m ht ha hR hc.1 hc.2⟩

/-- The reconstructed predecessor supplies its exact original correlated
splice whenever the actual outside prefix has the required carry and LEFT
port. Those are genuine whole-prefix normalizations, not chosen bits. -/
theorem original_odd_preimage_splice (t a r q : Nat)
    (P : List Nat) (m : RefillGauge)
    (ht : t%6=5) (hr : r≤3) (ha : a≤7)
    (haeq : a=2*r+(1-g0 m)+g1 m)
    (hP : ∀ v ∈ P, v≤18) (hop : lowCarry t P=1-rightCarry t)
    (hleft : leftPort t (norm 10 P.reverse (1-exitLow t (oddPreimage m r))).2=U (t+1)) :
    mwNextJ 10 (B t) (U t) (correlated P q (oddPreimage m r)) (V t) (C t)=
      U (t+1)++(correlated (oddPrefix t P (oddPreimage m r)) q
        (gaugeRefillSource a m)++V (t+1)) := by
  have hg := odd_preimage_cap t a r m ht hr ha haeq
  have h := odd_raw_correlated t q P (oddPreimage m r) (by omega) hP hg.1 hop
  rw [hg.2.2.2.1,hg.2.2.2.2,hleft] at h
  exact h

#print axioms original_odd_preimage_classification
#print axioms original_odd_preimage_splice
end V3RefillDomain.OriginalInverse
