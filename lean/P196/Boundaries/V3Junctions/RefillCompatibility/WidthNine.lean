import P196.Boundaries.V3Junctions.RefillCompatibility.PostRefill
import P196.Boundaries.V3Junctions.ReturnContract.OriginalReturn

/-! Exact width-nine source class after the general post-refill pair.
Both moving cuts are complete cap/port cuts. The original adapter retains
the actual outside-prefix exits and all physical stock/length equations. -/
namespace V3RefillCompatibility.WidthNine
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3SourceConnection.Regroup V3ReturnContract.OriginalReturn
open V3RefillCompatibility.PostRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- Every width-nine outcome of the two actual opposed moving cuts has
one canonical cap. Exactly one total V tile is trimmed, and neither cut
emits a neutral cell. This is an iff, not a selected trajectory. -/
theorem two_cut_width_nine_iff (t a j0 p0 j1 p1 : Nat) (R1 R2 : List Nat)
    (ht : t%6=2) (ha : a≤7) :
    (capNext t (returned a)++capPort t (returned a)=
      List.replicate j0 9++(R1++rp (V (t+1)) p0) ∧
     capNext (t+1) R1++capPort (t+1) R1=
      List.replicate j1 9++(R2++rp (V (t+2)) p1) ∧ R2.length=9) ↔
    j0=0 ∧ j1=0 ∧ p0+p1=1 ∧
      R1=first a++rp (V (t+1)) (1-p0) ∧ R2=second a++V (t+2) := by
  constructor
  · rintro ⟨h0,h1,hlen⟩
    obtain ⟨hj0,hp0,hR1⟩ := (first_cut_iff t a j0 p0 R1 ht ha).mp h0
    obtain ⟨hj1,hja,hp1,hR2⟩ :=
      (second_cut_iff (t+1) a (1-p0) j1 p1 R2 (by omega) ha).mp
        (by simpa only [hR1,Nat.add_assoc] using h1)
    have hshape : R2=(second a).drop j1++rp (V (t+2)) (1-p0+1-p1) := by
      simpa only [Nat.add_assoc] using hR2
    have hlenS : (second a).length=6 := rfl
    have hsize := hlen
    rw [hshape] at hsize
    simp only [List.length_append,List.length_drop,hlenS,length_rp,
      (background_sizes (t+2)).2] at hsize
    have hj10 : j1=0 := by omega
    have hcount : p0+p1=1 := by omega
    have hrest : 1-p0+1-p1=1 := by omega
    refine ⟨hj0,hj10,hcount,hR1,?_⟩
    simpa [hj10,hrest,rp] using hshape
  · rintro ⟨rfl,rfl,hcount,rfl,rfl⟩
    have hp0 : p0≤1 := by omega
    have hp1 : p1≤1-p0+1 := by omega
    have hrest : 1-p0+1-p1=1 := by omega
    refine ⟨(first_cut_iff t a 0 p0 _ ht ha).mpr ⟨rfl,hp0,rfl⟩,?_,?_⟩
    · have hcut := (second_cut_iff (t+1) a (1-p0) 0 p1
        (second a++V (t+2)) (by omega) ha).mpr
          ⟨by decide,by intro h;omega,hp1,by simp [hrest,rp,Nat.add_assoc]⟩
      simpa only [Nat.add_assoc] using hcut
    · simp [second,(background_sizes (t+2)).2]

/-- Full original-word version for the actual complete-buffer output of
the general refill. Both cap equations are derived, not assumed. The odd
outside-prefix exit is the actual computed carry. Source neutral n+1
becomes exactly n, and the final outside prefix has length |P|+1.
No LEFT-port preservation, ordinary counter gate, or source return is
inferred beyond these two complete given original splices. -/
theorem original_pair_width_nine
    (t a n q1 q2 j0 p0 j1 p1 : Nat) (P P1 P2 R1 R2 : List Nat)
    (ht : t%6=2) (ha : a≤7) (hP : ∀ v ∈ P, v≤18)
    (hP1 : ∀ v ∈ P1, v≤18) (hR1 : ∀ v ∈ R1, v≤18)
    (hop1 : lowCarry (t+1) P1=1-rightCarry (t+1))
    (hq1 : q1=n+2*j0) (hq2 : q2=q1+2*j1)
    (hlen1 : P1.length+3=(P++buffer t).length+1+3*p0)
    (hlen2 : P2.length+3=P1.length+3*p1) (hlenR2 : R2.length=9)
    (hstep0 : mwNextJ 10 (B t) (U t)
      (correlated (P++buffer t) (n+1) (returned a)) (V t) (C t)=
      U (t+1) ++ (correlated P1 q1 R1++rp (V (t+1)) p0))
    (hstep1 : mwNextJ 10 (B (t+1)) (U (t+1))
      (correlated P1 q1 R1) (V (t+1)) (C (t+1))=
      U (t+2) ++ (correlated P2 q2 R2++rp (V (t+2)) p1)) :
    q1=n ∧ q2=n ∧ j0=0 ∧ j1=0 ∧ p0+p1=1 ∧ P2.length=P.length+1 ∧
      R1=first a++rp (V (t+1)) (1-p0) ∧ R2=second a++V (t+2) := by
  have he : t%2=0 := by omega
  have ho : (t+1)%2=1 := by omega
  have hPB : ∀ v ∈ P++buffer t, v≤18 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hP v hv
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      omega
  have hR0 : ∀ v ∈ [2*a,2*a+4,9,2,9]++[10], v≤18 := by
    intro v hv
    simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hv
    omega
  have hraw0 := even_raw_correlated t n (P++buffer t) [2*a,2*a+4,9,2,9] 10
    he hPB hR0 (buffer_forces_exit t P hP)
  let A := evenPrefix t (P++buffer t) [2*a,2*a+4,9,2,9] 10
  have hA : A.length=(P++buffer t).length+1 := by
    simp [A,evenPrefix,norm_length,Nat.add_comm]
  have hfull0 :
      word (A++dual (capNext t (returned a))) n (capNext t (returned a))++capPort t (returned a)=
      word (P1++dual R1) q1 R1++rp (V (t+1)) p0 := by
    simpa only [correlated,returned,List.cons_append,List.nil_append,A,List.append_right_inj] using
      hraw0.symm.trans hstep0
  have hport0 : (capPort t (returned a)).length=3 := by
    rw [(phase2_transport t a ht ha).2.2.2]
    exact (background_sizes (t+1)).2
  have hcut0 := extract_cut A P1 (capNext t (returned a)) R1 (capPort t (returned a))
    (V (t+1)) n q1 j0 p0 hport0 (background_sizes (t+1)).2 hq1 (by omega) hfull0
  have hraw1 := odd_raw_correlated (t+1) q1 P1 R1 ho hP1 hR1 hop1
  let A1 := oddPrefix (t+1) P1 R1
  have hA1 : A1.length=P1.length := by simp [A1,oddPrefix,leftOdd,norm_length]
  have hfull1 :
      word (A1++dual (capNext (t+1) R1)) q1 (capNext (t+1) R1)++capPort (t+1) R1=
      word (P2++dual R2) q2 R2++rp (V (t+2)) p1 := by
    have h := hraw1.symm.trans hstep1
    have hl :
        (leftPort (t+1) (norm 10 P1.reverse (1-exitLow (t+1) R1)).2).length=
        (U (t+2)).length := by
      simp [leftPort,length_mwYU,norm_length,(background_sizes (t+1)).1,
        (background_sizes (t+2)).1]
    simpa only [correlated,A1] using (List.append_inj h hl).2
  have hport1 : (capPort (t+1) R1).length=3 := by
    simp [capPort,ho,rightPort,norm_length,(background_sizes (t+1)).2]
  have hcut1 := extract_cut A1 P2 (capNext (t+1) R1) R2 (capPort (t+1) R1)
    (V (t+2)) q1 q2 j1 p1 hport1 (background_sizes (t+2)).2 hq2 (by omega) hfull1
  obtain ⟨hj0,hj1,hcount,hR1shape,hR2shape⟩ :=
    (two_cut_width_nine_iff t a j0 p0 j1 p1 R1 R2 ht ha).mp ⟨hcut0,hcut1,hlenR2⟩
  refine ⟨by omega,by omega,hj0,hj1,hcount,?_,hR1shape,hR2shape⟩
  have hbl : (P++buffer t).length=P.length+3 := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,(background_sizes t).2]
  omega

#print axioms two_cut_width_nine_iff
#print axioms original_pair_width_nine
end V3RefillCompatibility.WidthNine
