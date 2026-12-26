import P196.Boundaries.V3Junctions.RefillCompatibility.SourceMatch
import P196.Boundaries.V3Junctions.RefillCompatibility.WidthNine
import P196.Boundaries.V3Junctions.RefillDomain.OriginalInverse

/-! Four complete original splices: arbitrary first two opposed moving
cuts, followed by two direct unit-port producer steps. The outside-prefix
exits, both even neutral reserves, and all cut-length ledgers remain actual
hypotheses. The old generic cut-extraction argument is reused explicitly;
no original equation is replaced by equality of represented integers. -/
namespace V3RefillCompatibility.OriginalRoute
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3SourceConnection.Regroup V3ReturnContract.OriginalReturn
open V3RefillDomain.GaugeInverse V3RefillDomain.OriginalInverse
open V3RefillCompatibility.PostRefill V3RefillCompatibility.WidthNine
open V3RefillCompatibility.SourceMatch
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

/-- Every refunded parameter is excluded from this complete four-splice
return route, even when the target parameter differs. The first two moving
cuts have unrestricted natural neutral removals and tile trims. The final
two cuts are direct: their explicit neutral counts and prefix lengths are
essential. No arbitrary final-two-step recut or all-time exclusion follows. -/
theorem no_original_moving_then_direct_return
    (t a b n0 n2 q1 j0 p0 j1 p1 : Nat)
    (P P1 P2 P3 P4 R1 R2 R3 : List Nat) (m : RefillGauge)
    (ht : t%6=2) (ha : a≤7) (hb : b≤7)
    (hP : ∀ v ∈ P, v≤18) (hP1 : ∀ v ∈ P1, v≤18)
    (hP2 : ∀ v ∈ P2, v≤18) (hP3 : ∀ v ∈ P3, v≤18)
    (hR1 : ∀ v ∈ R1, v≤18) (hR2 : ∀ v ∈ R2, v≤18)
    (hR3 : ∀ v ∈ R3, v≤18) (hne2 : R2≠[])
    (hop1 : lowCarry (t+1) P1=1-rightCarry (t+1))
    (hop2 : lowCarry (t+2) P2=1-rightCarry (t+2))
    (hop3 : lowCarry (t+3) P3=1-rightCarry (t+3))
    (hq1 : q1=n0+2*j0) (hq2 : n2+1=q1+2*j1)
    (hlen1 : P1.length+3=(P++buffer t).length+1+3*p0)
    (hlen2 : P2.length+3=P1.length+3*p1)
    (hlen3 : P3.length=P2.length+1) (hlen4 : P4.length=P3.length)
    (hs0 : mwNextJ 10 (B t) (U t)
      (correlated (P++buffer t) (n0+1) (returned a)) (V t) (C t)=
      U (t+1)++(correlated P1 q1 R1++rp (V (t+1)) p0))
    (hs1 : mwNextJ 10 (B (t+1)) (U (t+1))
      (correlated P1 q1 R1) (V (t+1)) (C (t+1))=
      U (t+2)++(correlated P2 (n2+1) R2++rp (V (t+2)) p1))
    (hs2 : mwNextJ 10 (B (t+2)) (U (t+2))
      (correlated P2 (n2+1) R2) (V (t+2)) (C (t+2))=
      U (t+3)++(correlated P3 n2 R3++V (t+3)))
    (hs3 : mwNextJ 10 (B (t+3)) (U (t+3))
      (correlated P3 n2 R3) (V (t+3)) (C (t+3))=
      U (t+4)++(correlated P4 n2 (gaugeRefillSource b m)++V (t+4))) : False := by
  have hclass := original_odd_preimage_classification (t+3) b n2 P3 P4 R3 m
    (by omega) hb hP3 hR3 hop3 hlen4
    (by simpa only [Nat.add_assoc] using hs3)
  obtain ⟨r,hr,har,hR3eq⟩ := hclass.2.2
  have hg := odd_preimage_cap (t+3) b r m (by omega) hr hb har
  have hcap3 : capNext (t+3) R3=gaugeRefillSource b m := by
    rw [hR3eq]; exact hg.2.2.2.1
  have hport3 : capPort (t+3) R3=V (t+4) := by
    rw [hR3eq]; simpa only [Nat.add_assoc] using hg.2.2.2.2
  have he : (t+2)%2=0 := by omega
  have ho : ¬(t+2)%2=1 := by omega
  have ht0 : t%2=0 := by omega
  have hcut2 : capNext (t+2) R2++capPort (t+2) R2=R3++V (t+3) := by
    cases hrev : R2.reverse with
    | nil =>
      have hz : R2=[] := by simpa using congrArg List.reverse hrev
      exact False.elim (hne2 hz)
    | cons x S =>
      have hRform : R2=S.reverse++[x] := by
        simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse hrev
      have hraw := even_raw_correlated (t+2) n2 P2 S.reverse x he hP2
        (by simpa only [←hRform] using hR2) hop2
      let E := evenPrefix (t+2) P2 S.reverse x
      have hE : E.length=P2.length+1 := by
        simp [E,evenPrefix,norm_length,Nat.add_comm]
      have hfull : word (E++dual (capNext (t+2) R2)) n2 (capNext (t+2) R2)++capPort (t+2) R2=
          word (P3++dual R3) n2 R3++rp (V (t+3)) 1 := by
        have h := hraw.symm.trans (by simpa only [hRform,Nat.add_assoc] using hs2)
        simpa only [correlated,hRform,E,List.append_right_inj,rp_succ,rp_zero,
          List.append_nil,Nat.add_assoc] using h
      have hpLen : (capPort (t+2) R2).length=3 := by
        simp [capPort,ho,ht0,hrev,evenRightPort,norm_length,(background_sizes (t+2)).2]
      have h := extract_cut E P3 (capNext (t+2) R2) R3 (capPort (t+2) R2) (V (t+3))
        n2 n2 0 1 hpLen (background_sizes (t+3)).2 (by omega) (by omega) hfull
      simpa only [List.replicate_zero,List.nil_append,rp_succ,rp_zero,List.append_nil] using h
  have hpLen : (capPort (t+2) R2).length=3 := by
    cases hrev : R2.reverse with
    | nil =>
      have hz : R2=[] := by simpa using congrArg List.reverse hrev
      exact False.elim (hne2 hz)
    | cons x S =>
      simp [capPort,ho,ht0,hrev,evenRightPort,norm_length,(background_sizes (t+2)).2]
  have hlenCap : (capNext (t+2) R2).length=R3.length := by
    have h := congrArg List.length hcut2
    simp only [List.length_append,hpLen,(background_sizes (t+3)).2] at h
    omega
  have hparts := List.append_inj hcut2 hlenCap
  have hwidth : R2.length=9 := by
    rw [V3RefillSources.cap_length] at hlenCap
    omega
  have hpair := original_pair_width_nine t a n0 q1 (n2+1) j0 p0 j1 p1
    P P1 P2 R1 R2 ht ha hP hP1 hR1 hop1 hq1 hq2 hlen1 hlen2 hwidth hs0 hs1
  have hR2shape : R2=postSource a := by
    have hV : V (t+2)=[4,10,10] := by
      have ht4 : (t+2)%6=4 := by omega
      simp [V,ht4,N76AssemblyMod11.innerBands]
    simpa only [postSource,hV] using hpair.2.2.2.2.2.2.2
  apply no_direct_post_refill_producer (t+2) a b m (by omega) ha hb
  · simpa only [hR2shape,Nat.add_assoc] using hparts.2
  · simpa only [hR2shape,←hparts.1,Nat.add_assoc] using hport3
  · simpa only [hR2shape,←hparts.1,Nat.add_assoc] using hcap3

#print axioms no_original_moving_then_direct_return
end V3RefillCompatibility.OriginalRoute
