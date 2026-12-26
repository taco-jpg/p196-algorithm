import P196.Boundaries.V3Junctions.RefillSources.FixedBarrier

/-! Original-splice interface for the exact refill compatibility obstruction.
Both opposed carry conditions and both computed LEFT caps are explicit. -/
namespace V3RefillSources
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem cap_length (t : Nat) (R : List Nat) :
    (capNext t R).length=R.length := by
  by_cases ho : t%2=1
  · simp [capNext,ho,capOdd,norm_length]
  · cases hr : R.reverse with
    | nil =>
      have hR : R=[] := by simpa using congrArg List.reverse hr
      subst R
      simp [capNext,ho]
    | cons x S =>
      have hl : S.length+1=R.length := by
        have h := congrArg List.length hr
        simpa using h.symm
      simp [capNext,ho,hr,capEven,norm_length,Nat.add_comm,← hl]

private theorem cap_port_length (t : Nat) (R : List Nat) (hn : R≠[]) :
    (capPort t R).length=3 := by
  by_cases ho : t%2=1
  · simp [capPort,ho,rightPort,norm_length,(background_sizes t).2]
  · cases hr : R.reverse with
    | nil =>
      have hR : R=[] := by simpa using congrArg List.reverse hr
      exact False.elim (hn hR)
    | cons x S =>
      simp [capPort,ho,hr,evenRightPort,norm_length,(background_sizes t).2]

private theorem even_raw_full (t q : Nat) (A R : List Nat) (ht : t%2=0)
    (hn : R≠[]) (hb : ∀ v ∈ word A (q+1) R, v≤18)
    (hop : lowCarry t A+highCarry t R=1) :
    mwNextJ 10 (B t) (U t) (word A (q+1) R) (V t) (C t)=
      U (t+1) ++ (leftEven t A (capIn t R) (highCarry t R) ++
        (List.replicate q 9 ++ (capNext t R ++ capPort t R))) := by
  cases hr : R.reverse with
  | nil =>
    have hR : R=[] := by simpa using congrArg List.reverse hr
    exact False.elim (hn hR)
  | cons x S =>
    have hR : R=S.reverse++[x] := by simpa using congrArg List.reverse hr
    simpa only [hR] using cap_even_transport t A S.reverse q x ht
      (by simpa only [← hR] using hb) (by simpa only [← hR] using hop)

/-- The two exact original raw splices cannot regenerate the nine-refill
source in this width9 opposed-channel factorization. The LEFT factors are
the actual computed ones; source bounds and both opposition premises remain
explicit. This does not infer channel preservation from a raw splice. -/
theorem no_two_original_splices_refill (t a q : Nat) (A R S : List Nat)
    (ht : t%6=4) (ha : a≤7) (hlen : R.length=9)
    (hb0 : ∀ v ∈ word A (q+1) R, v≤18)
    (hb1 : ∀ v ∈ word (leftEven t A (capIn t R) (highCarry t R)) q S, v≤18)
    (hop0 : lowCarry t A+highCarry t R=1)
    (hop1 : lowCarry (t+1) (leftEven t A (capIn t R) (highCarry t R))+
      highCarry (t+1) S=1)
    (hs0 : mwNextJ 10 (B t) (U t) (word A (q+1) R) (V t) (C t)=
      U (t+1) ++ (word (leftEven t A (capIn t R) (highCarry t R)) q S ++ V (t+1)))
    (hs1 : mwNextJ 10 (B (t+1)) (U (t+1))
      (word (leftEven t A (capIn t R) (highCarry t R)) q S) (V (t+1)) (C (t+1))=
      U (t+1+1) ++ (word
        (leftOdd (t+1) (leftEven t A (capIn t R) (highCarry t R)) (highCarry (t+1) S))
        q (nineRefillSource a) ++ V (t+1+1))) : False := by
  have he : t%2=0 := by omega
  have ho : (t+1)%2=1 := by omega
  have hR : ∀ v ∈ R, v≤18 := by
    intro v hv
    exact hb0 v (by simp [word,hv])
  have hn : R≠[] := by intro h; simp [h] at hlen
  have raw0 := even_raw_full t q A R he hn hb0 hop0
  have core0 : capNext t R++capPort t R=S++V (t+1) := by
    simpa only [word,List.append_assoc,List.append_right_inj] using raw0.symm.trans hs0
  have hlenS : S.length=9 := by
    have h := congrArg List.length core0
    simp only [List.length_append,cap_length,hlen,cap_port_length t R hn,
      (background_sizes (t+1)).2] at h
    omega
  have hcap0 : capNext t R=S :=
    (List.append_inj core0 (by rw [cap_length,hlen,hlenS])).1
  have raw1 := cap_odd_transport (t+1)
    (leftEven t A (capIn t R) (highCarry t R)) S q ho hb1 hop1
  have houtlen :
      (leftPort (t+1)
        (norm 10 (leftEven t A (capIn t R) (highCarry t R)).reverse
          (highCarry (t+1) S)).2).length=(U (t+1+1)).length := by
    simp [leftPort,mwYU,norm_length,(background_sizes (t+1)).1,
      (background_sizes (t+1+1)).1]
  have core1 : capNext (t+1) S++capPort (t+1) S=
      nineRefillSource a++V (t+1+1) := by
    have h := (List.append_inj (raw1.symm.trans hs1) houtlen).2
    simpa only [word,List.append_assoc,List.append_right_inj] using h
  have hparts := List.append_inj core1 (by
    rw [cap_length,hlenS]
    simp [nineRefillSource,nineEntrySource])
  exact no_two_cap_refill t a R ht ha hR hlen
    (by simpa only [hcap0] using hparts.1)
    (by simpa only [hcap0] using hparts.2)

#print axioms no_two_original_splices_refill
end V3RefillSources
