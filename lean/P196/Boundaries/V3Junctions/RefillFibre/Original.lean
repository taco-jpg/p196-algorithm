import P196.Boundaries.V3Junctions.RefillFibre.Gauge
import P196.Boundaries.V3Junctions.RefillSources.OriginalSplices

/-! Exact original-splice source classification for the paid two-tile refill.
The source width and cap equations are derived from the complete raw word.
Actual opposition and source bounds remain physical hypotheses. -/
namespace V3RefillFibre.Original
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre V3RefillSources
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- In this actual opposed-channel factorization, the original full refill
equation holds exactly for the classified source family. The cap width9,
its complete computed image, and its original RIGHT port are not premises.
This does not prove source attainment or repeated supply. -/
theorem original_refill_iff (t a q : Nat) (A R : List Nat)
    (ht : t%6=0) (ha : a≤7) (hne : R≠[])
    (hb : ∀ v ∈ word A (q+1) R, v≤18)
    (hop : lowCarry t A+highCarry t R=1) :
    (mwNextJ 10 (B t) (U t) (word A (q+1) R) (V t) (C t)=
      U (t+1) ++ (word (leftEven t A 1 0) q (nineEntryTarget a) ++
        rp (V (t+1)) 2)) ↔
      ∃ m : RefillGauge, R=gaugeRefillSource a m := by
  have he : t%2=0 := by omega
  have ho : ¬t%2=1 := by omega
  have hR : ∀ v ∈ R, v≤18 := by
    intro v hv
    exact hb v (by simp [word,hv])
  constructor
  · intro hs
    cases hrev : R.reverse with
    | nil =>
      have hz : R=[] := by simpa using congrArg List.reverse hrev
      exact False.elim (hne hz)
    | cons x S =>
      have hr : R=S.reverse++[x] := by simpa using congrArg List.reverse hrev
      have hraw := cap_even_transport t A S.reverse q x he
        (by simpa only [← hr] using hb) (by simpa only [← hr] using hop)
      rw [← hr] at hraw
      have halign :
          leftEven t A (capIn t R) (highCarry t R) ++
            (List.replicate q 9 ++ (capNext t R++capPort t R)) =
          leftEven t A 1 0 ++
            (List.replicate q 9 ++ (nineEntryTarget a++rp (V (t+1)) 2)) := by
        simpa only [word,List.append_assoc,List.append_right_inj] using hraw.symm.trans hs
      have hcore : capNext t R++capPort t R=nineEntryTarget a++rp (V (t+1)) 2 := by
        have tails := (List.append_inj halign (by simp [leftEven,norm_length,Nat.add_comm])).2
        simpa only [List.append_right_inj] using tails
      have hportlen : (capPort t R).length=3 := by
        simp [capPort,ho,hrev,evenRightPort,norm_length,(background_sizes t).2]
      have hlen : R.length=9 := by
        have h := congrArg List.length hcore
        simp [cap_length,hportlen,nineEntryTarget,length_rp,(background_sizes (t+1)).2] at h
        omega
      have hsplit : capNext t R++capPort t R=
          (nineEntryTarget a++V (t+1))++V (t+1) := by
        simpa [rp,List.append_assoc] using hcore
      have hcap : capNext t R=nineEntryTarget a++V (t+1) :=
        (List.append_inj hsplit (by simp [cap_length,hlen,nineEntryTarget,(background_sizes (t+1)).2])).1
      exact (gauge_refill_fibre_iff t a R ht ha hR hlen).mp hcap
  · rintro ⟨m,rfl⟩
    have hh := (gauge_refill_cap t a m ht ha).1
    have hin : lowCarry t A=1 := by simpa only [hh,Nat.add_zero] using hop
    exact gauge_refill_complete_splice t a q m A ht ha hb hin

#print axioms original_refill_iff
end V3RefillFibre.Original
