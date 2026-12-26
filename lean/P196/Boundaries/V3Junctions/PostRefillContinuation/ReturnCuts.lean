import P196.Boundaries.V3Junctions.PostRefillContinuation.RefundGuard
import P196.Boundaries.V3Junctions.PostRefillContinuation.PhaseOne
import P196.Boundaries.V3Junctions.PostRefillContinuation.PhaseOneReturn
import P196.Boundaries.V3Junctions.RefillSupply.Frames

/-! Complete two-cut alignment for the later source-derived phase0/1
interval. Neutral removal is transported through the actual cap map using
the established neutral normalization. The RIGHT core equality remains an
explicit conclusion; no separate source-equality proof is repeated here. -/
namespace V3PostRefillContinuation.ReturnCuts
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre V3RefillSources
open V3RefillCompatibility.PostRefill V3RefillSupply.Frames
open V3PostRefillContinuation.PhaseOne
open V3PostRefillContinuation.Core V3PostRefillContinuation.Port
open V3PostRefillContinuation.RefundGuard
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- Every pair of complete cap-plus-port cuts returning to the phase2
six-core family uses zero neutral emission, total RIGHT trim2, computed
tail carry1 and next exit0. The complete retained intermediate is explicit.
This does not discharge the physical LEFT ports or counter reserves. -/
theorem phase01_return_contract (t a b j0 p0 j1 p1 : Nat) (R : List Nat)
    (ht : t%6=0) (ha : a≤7) (hR : ∀ z ∈ R,z≤18)
    (hcut0 : capNext t (nextCore a)++capPort t (nextCore a)=
      List.replicate j0 9++(R++rp (V (t+1)) p0))
    (hcut1 : capNext (t+1) R++capPort (t+1) R=
      List.replicate j1 9++(returned b++rp (V (t+2)) p1)) :
    j0=0 ∧ j1=0 ∧ p0≤1 ∧ p0+p1=2 ∧ tailCarry a=1 ∧
      exit1 a=0 ∧ core1 a=returned b ∧
      R=forward0 a++rp (V (t+1)) (1-p0) := by
  have ht1 : (t+1)%6=1 := by omega
  have ho : (t+1)%2=1 := by omega
  have hv : V (t+1)=[5,2,5] := by simp [V,ht1,N76AssemblyMod11.innerBands]
  have hplen : (capPort (t+1) R).length=3 := by
    simp [capPort,ho,rightPort,norm_length,(background_sizes (t+1)).2]
  have hlen := congrArg List.length hcut1
  simp only [List.length_append,cap_length,hplen,List.length_replicate,length_rp,
    (background_sizes (t+2)).2,returned,List.length_cons,List.length_nil] at hlen
  have hne : R≠[] := by intro hz; simp [hz] at hlen; omega
  have hneutral := leading_neutral_transport (t+1) j0 R hR hne
  have hlift : ∀ S : List Nat,S=List.replicate j0 9++R →
      capNext (t+1) S++capPort (t+1) S=
        List.replicate (j0+j1) 9++(returned b++rp (V (t+2)) p1) := by
    intro S hS
    rw [hS,hneutral.2.2.1,hneutral.2.2.2]
    rw [List.append_assoc,hcut1]
    simp only [←List.append_assoc,List.replicate_append_replicate]
  have hp := phase0_trim_le_one t a j0 p0 R ht ha hcut0
  rcases (show p0=0 ∨ p0=1 by omega) with hp0 | hp0
  · have hsource : absorbed a=List.replicate j0 9++R := by
      simpa only [(phase0_forward t a ht ha).2.2.1,
        (phase0_forward t a ht ha).2.2.2,hp0,rp_zero,List.append_nil,
        absorbed,actualPort0] using hcut0
    have hfull := hlift (absorbed a) hsource
    have h := (absorbed_return_cut_iff (t+1) a b (j0+j1) p1 ht1 ha).mp
      (by simpa only [Nat.add_assoc] using hfull)
    obtain ⟨hj,hp1,hw,he,hcore⟩ := h
    have hj0 : j0=0 := by omega
    have hj1 : j1=0 := by omega
    refine ⟨hj0,hj1,hp,by omega,hw,he,hcore,?_⟩
    have hRsource : R=absorbed a := by simpa only [hj0,List.replicate_zero,List.nil_append] using hsource.symm
    rw [hRsource]
    simp [absorbed,actualPort0,hw,hp0,hv,rp]
  · have hw := positive_trim_requires_one t a j0 p0 R ht ha (by omega) hcut0
    have hsource : forward0 a=List.replicate j0 9++R := by
      have hh := hcut0
      rw [(phase0_forward t a ht ha).2.2.1,
        (phase0_forward t a ht ha).2.2.2,hw,hp0,hv] at hh
      simpa only [Nat.reduceAdd,rp_succ,rp_zero,List.append_nil,
        ←List.append_assoc,List.append_left_inj] using hh
    have hfull := hlift (forward0 a) hsource
    have h := (unit_return_cut_iff (t+1) a b (j0+j1) p1 ht1 ha).mp
      (by simpa only [Nat.add_assoc] using hfull)
    obtain ⟨hj,hp1,he,hcore⟩ := h
    have hj0 : j0=0 := by omega
    have hj1 : j1=0 := by omega
    refine ⟨hj0,hj1,hp,by omega,hw,he,hcore,?_⟩
    have hRsource : R=forward0 a := by simpa only [hj0,List.replicate_zero,List.nil_append] using hsource.symm
    simp [hRsource,hp0]

/-- Combining complete recut alignment with the separately established
actual core obstruction excludes this two-step return to G(b). All leading
neutral removals and nonnegative V trims remain quantified. Longer returns
and other source families are outside this statement. -/
theorem no_phase01_return (t a b j0 p0 j1 p1 : Nat) (R : List Nat)
    (ht : t%6=0) (ha : a≤7) (hR : ∀ z ∈ R,z≤18)
    (hcut0 : capNext t (nextCore a)++capPort t (nextCore a)=
      List.replicate j0 9++(R++rp (V (t+1)) p0))
    (hcut1 : capNext (t+1) R++capPort (t+1) R=
      List.replicate j1 9++(returned b++rp (V (t+2)) p1)) : False := by
  obtain ⟨_,_,_,_,_,_,hcore,_⟩ :=
    phase01_return_contract t a b j0 p0 j1 p1 R ht ha hR hcut0 hcut1
  exact V3PostRefillContinuation.PhaseOneReturn.core_ne_returned a b ha hcore

#print axioms phase01_return_contract
#print axioms no_phase01_return
end V3PostRefillContinuation.ReturnCuts
