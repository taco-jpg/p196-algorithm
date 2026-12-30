import P196.Boundaries.V3Junctions.RefillCompatibility.ProducerGate
import P196.Boundaries.V3Junctions.RefillDomain.OriginalInverse

/-! The direct two-cap producer guard forced by two complete original
correlated splices. Both cap images and physical RIGHT ports are derived;
actual later outside-prefix opposition and both cut-length ledgers remain
explicit. No intermediate neutral/tile regrouping is covered. -/
namespace V3RefillCompatibility.OriginalProducer
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3SourceConnection.Regroup V3ReturnContract.OriginalReturn
open V3RefillDomain.GaugeInverse V3RefillDomain.OriginalInverse
open V3RefillCompatibility.ProducerGate
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

/-- Two complete original direct producer splices force the allowed
refund parameters and odd precursor. The actual complete buffer supplies
the initial inlet; no cap-image, RIGHT-port, or source-width premise is
assumed. The explicit same-neutral and prefix-size ledger is essential. -/
theorem direct_original_producer_gate (t a q : Nat)
    (P P1 P2 R R1 : List Nat) (m : RefillGauge)
    (ht : t%6=4) (ha : a≤7) (hne : R≠[])
    (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ R, v≤18)
    (hP1 : ∀ v ∈ P1, v≤18) (hR1 : ∀ v ∈ R1, v≤18)
    (hop1 : lowCarry (t+1) P1=1-rightCarry (t+1))
    (hlen1 : P1.length=(P++buffer t).length+1)
    (hlen2 : P2.length=P1.length)
    (hs0 : mwNextJ 10 (B t) (U t) (correlated (P++buffer t) (q+1) R) (V t) (C t)=
      U (t+1)++(correlated P1 q R1++V (t+1)))
    (hs1 : mwNextJ 10 (B (t+1)) (U (t+1)) (correlated P1 q R1) (V (t+1)) (C (t+1))=
      U (t+2)++(correlated P2 q (gaugeRefillSource a m)++V (t+2))) :
    (a=0 ∨ a=1 ∨ a=4 ∨ a=5) ∧ R.length=9 ∧
      ∃ r, (r=0 ∨ r=2) ∧ a=2*r+(1-g0 m)+g1 m ∧ R1=oddPreimage m r := by
  have he : t%2=0 := by omega
  have ho : ¬t%2=1 := by omega
  have hclass := original_odd_preimage_classification (t+1) a q P1 P2 R1 m
    (by omega) ha hP1 hR1 hop1 hlen2
    (by simpa only [Nat.add_assoc] using hs1)
  obtain ⟨r,hr,har,hR1eq⟩ := hclass.2.2
  have hg := odd_preimage_cap (t+1) a r m (by omega) hr ha har
  have hcap1 : capNext (t+1) R1=gaugeRefillSource a m := by
    rw [hR1eq]; exact hg.2.2.2.1
  have hport1 : capPort (t+1) R1=V (t+2) := by
    rw [hR1eq]; simpa only [Nat.add_assoc] using hg.2.2.2.2
  have hPB : ∀ v ∈ P++buffer t, v≤18 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hP v hv
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      omega
  have hcut0 : capNext t R++capPort t R=R1++V (t+1) := by
    cases hrev : R.reverse with
    | nil =>
      have hz : R=[] := by simpa using congrArg List.reverse hrev
      exact False.elim (hne hz)
    | cons x S =>
      have hRform : R=S.reverse++[x] := by
        simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse hrev
      have hraw := even_raw_correlated t q (P++buffer t) S.reverse x he hPB
        (by simpa only [←hRform] using hR) (buffer_forces_exit t P hP)
      let E := evenPrefix t (P++buffer t) S.reverse x
      have hE : E.length=(P++buffer t).length+1 := by
        simp [E,evenPrefix,norm_length,Nat.add_comm]
      have hfull : word (E++dual (capNext t R)) q (capNext t R)++capPort t R=
          word (P1++dual R1) q R1++rp (V (t+1)) 1 := by
        have h := hraw.symm.trans (by simpa only [hRform] using hs0)
        simpa only [correlated,hRform,E,List.append_right_inj,rp_succ,rp_zero,List.append_nil] using h
      have hpLen : (capPort t R).length=3 := by
        simp [capPort,ho,hrev,evenRightPort,norm_length,(background_sizes t).2]
      have h := extract_cut E P1 (capNext t R) R1 (capPort t R) (V (t+1))
        q q 0 1 hpLen (background_sizes (t+1)).2 (by omega) (by omega) hfull
      simpa only [List.replicate_zero,List.nil_append,rp_succ,rp_zero,List.append_nil] using h
  have hpLen : (capPort t R).length=3 := by
    cases hrev : R.reverse with
    | nil =>
      have hz : R=[] := by simpa using congrArg List.reverse hrev
      exact False.elim (hne hz)
    | cons x S =>
      simp [capPort,ho,hrev,evenRightPort,norm_length,(background_sizes t).2]
  have hlenCap : (capNext t R).length=R1.length := by
    have h := congrArg List.length hcut0
    simp only [List.length_append,hpLen,(background_sizes (t+1)).2] at h
    omega
  have hparts := List.append_inj hcut0 hlenCap
  have hwidth : R.length=9 := by
    rw [V3RefillSources.cap_length] at hlenCap
    omega
  have hgate := two_step_parameter_gate t a R m ht ha hR hparts.2
    (by simpa only [hparts.1,Nat.add_assoc] using hport1)
    (by simpa only [hparts.1] using hcap1)
  refine ⟨hgate.1,hwidth,?_⟩
  simpa only [hparts.1] using hgate.2

#print axioms direct_original_producer_gate
end V3RefillCompatibility.OriginalProducer
