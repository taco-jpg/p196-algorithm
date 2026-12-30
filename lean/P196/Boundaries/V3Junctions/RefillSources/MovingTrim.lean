import P196.Boundaries.V3Junctions.RefillSources.OriginalSplices
import P196.Boundaries.V3Junctions.RefillSources.Shifted

/-! The terminal13 producer remains unavailable after an even channel step
with any nonnegative number of leading neutral emissions and inner V trims.
The actual computed LEFT cap and the complete physical RIGHT port are kept.
This does not quantify over arbitrary changes to the whole channel format. -/
namespace V3RefillSources
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem phase4_port (t : Nat) (R : List Nat)
    (ht : t%6=4) (hR : ∀ v ∈ R, v≤18) (hn : R≠[]) :
    ∃ z, capPort t R=[z,5,2] := by
  have ho : ¬t%2=1 := by omega
  have hv : V t=[4,10,10] := by simp [V,ht,N76AssemblyMod11.innerBands]
  have hc : rightCarry t=0 := by simp [rightCarry,ht]
  cases hr : R.reverse with
  | nil =>
    have hR : R=[] := by simpa using congrArg List.reverse hr
    exact False.elim (hn hR)
  | cons x S =>
    let c := (norm 10 S.reverse (capIn t R)).2
    have hsrc : R=S.reverse++[x] := by simpa using congrArg List.reverse hr
    have hx : x≤18 := hR x (by rw [hsrc]; simp)
    have hs : ∀ v ∈ S.reverse, v≤18 := by
      intro v hv
      exact hR v (by rw [hsrc]; simp [hv])
    have hcb : c≤1 := norm_carry_le_one 10 (by decide) S.reverse (capIn t R)
      hs (actual_opposed_inlet t R hR).2.1
    refine ⟨(4+(x+c)/10)%10+x%10,?_⟩
    simp [capPort,ho,hr,evenRightPort,hv,hc,c,norm_cons]
    dsimp only [c] at hcb
    omega

/-- Complete RIGHT output, including its actual three-coefficient port,
cannot produce the classified terminal13 source after any number of V trims
and any leading neutral9 emission. -/
theorem no_even_trim_refill_predecessor (t q r p : Nat) (R : List Nat)
    (ht : t%6=4) (hR : ∀ v ∈ R, v≤18) (hn : R≠[]) :
    capNext t R++capPort t R ≠
      List.replicate q 9 ++ (refillPredecessor r ++ rp (V (t+1)) p) := by
  intro h
  obtain ⟨z,hport⟩ := phase4_port t R ht hR hn
  have hv : V (t+1)=[5,5,2] := by
    have hm : (t+1)%6=5 := by omega
    simp [V,hm,N76AssemblyMod11.innerBands]
  cases p with
  | zero =>
    have hl := congrArg List.getLast? h
    simp [hport,refillPredecessor,rp,List.getLast?_append] at hl
  | succ p =>
    have hlen := congrArg List.length h
    simp only [List.length_append,cap_length,hport,List.length_cons,
      List.length_nil,List.length_replicate,refillPredecessor,length_rp,hv] at hlen
    have htake : q+9≤(capNext t R).length := by rw [cap_length]; omega
    have hsrc : (List.replicate q 9 ++ refillPredecessor r).length=q+9 := by
      simp [refillPredecessor]
    have hpref : (capNext t R).take (q+9)=List.replicate q 9 ++ refillPredecessor r := by
      have hh := congrArg (List.take (q+9)) h
      rw [List.take_append_of_le_length htake] at hh
      rw [← List.append_assoc,← hsrc,List.take_left] at hh
      simpa only [hsrc] using hh
    have heq : capNext t R=(List.replicate q 9 ++ [r]) ++
        (0::14::1::([0,12,4,15,6] ++ (capNext t R).drop (q+9))) := by
      calc
        capNext t R = (capNext t R).take (q+9) ++ (capNext t R).drop (q+9) :=
          (List.take_append_drop _ _).symm
        _ = _ := by rw [hpref]; simp [refillPredecessor,List.append_assoc]
    exact even_cap_no_zero_fourteen_one t R (List.replicate q 9 ++ [r])
      ([0,12,4,15,6] ++ (capNext t R).drop (q+9)) (by omega) hR heq

/-- Original-splice version. The LEFT output is the actual even transform,
the channel inlet is the actual opposed carry, and all inner trim counts are
retained. No unrelated cap factorization or arbitrary LEFT change is ruled out. -/
theorem no_even_channel_trim_refill_predecessor (t q n r p : Nat)
    (A R : List Nat) (ht : t%6=4) (hn : R≠[])
    (hb : ∀ v ∈ word A (q+1) R, v≤18)
    (hop : lowCarry t A+highCarry t R=1) :
    mwNextJ 10 (B t) (U t) (word A (q+1) R) (V t) (C t) ≠
      U (t+1) ++ (word (leftEven t A (capIn t R) (highCarry t R))
        (q+n) (refillPredecessor r) ++ rp (V (t+1)) p) := by
  intro h
  have hR : ∀ v ∈ R, v≤18 := by
    intro v hv
    exact hb v (by simp [word,hv])
  have raw : mwNextJ 10 (B t) (U t) (word A (q+1) R) (V t) (C t)=
      U (t+1) ++ (leftEven t A (capIn t R) (highCarry t R) ++
        (List.replicate q 9 ++ (capNext t R++capPort t R))) := by
    cases hr : R.reverse with
    | nil =>
      have hnil : R=[] := by simpa using congrArg List.reverse hr
      exact False.elim (hn hnil)
    | cons x S =>
      have hsrc : R=S.reverse++[x] := by simpa using congrArg List.reverse hr
      simpa only [hsrc] using cap_even_transport t A S.reverse q x (by omega)
        (by simpa only [← hsrc] using hb) (by simpa only [← hsrc] using hop)
  have hrep : List.replicate (q+n) 9=List.replicate q 9++List.replicate n 9 :=
    List.replicate_append_replicate.symm
  have hcore : capNext t R++capPort t R=
      List.replicate n 9 ++ (refillPredecessor r++rp (V (t+1)) p) := by
    simpa only [word,hrep,List.append_assoc,List.append_right_inj] using raw.symm.trans h
  exact no_even_trim_refill_predecessor t n r p R ht hR hn hcore

#print axioms no_even_trim_refill_predecessor
#print axioms no_even_channel_trim_refill_predecessor
end V3RefillSources
