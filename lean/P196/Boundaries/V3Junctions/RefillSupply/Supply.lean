import P196.Boundaries.V3Junctions.RefillCompatibility.WidthNine
import P196.Boundaries.V3Junctions.RefillSupply.Frames
import P196.Boundaries.V3Junctions.ComplementBuffer.Boundary

/-! Exact original-word supply for all post-refill moving cuts.
The actual reached middle carry is retained explicitly. -/
namespace V3RefillSupply.Supply
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Even V3ComplementBuffer.Boundary
open V3SourceConnection.Regroup V3ReturnContract.OriginalReturn
open V3RefillCompatibility.PostRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem buffer_bound (t : Nat) : ∀ z ∈ buffer t, z≤18 := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  omega

private theorem middle_bound (t : Nat) (P : List Nat) : ∀ z ∈ middle t P, z≤18 :=
  V3NeutralChannel.Recharge.leftPrefix_bounded t P ((buffer t).headD 0)

private theorem first_bound (a : Nat) (ha : a≤7) : ∀ w ∈ first a, w≤18 := by
  have hu : u a≤1 := by dsimp [u]; omega
  have hx : x a≤18 := by dsimp [x]; omega
  have hy : y a≤18 := by dsimp [y]; omega
  have hz : z a≤18 := by dsimp [z]; omega
  intro w hw
  simp only [first,List.mem_cons,List.not_mem_nil,or_false] at hw
  omega

private theorem first_even_raw (t a n : Nat) (P : List Nat)
    (ht : t%6=2) (ha : a≤7) (hP : ∀ z ∈ P, z≤18) :
    mwNextJ 10 (B t) (U t) (correlated (P++buffer t) (n+1) (returned a)) (V t) (C t)=
      U (t+1) ++ (correlated (middle t P++buffer (t+1)) n (first a)++V (t+1)) := by
  have he : t%2=0 := by omega
  have hPB : ∀ z ∈ P++buffer t, z≤18 := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hP z hz
    · exact buffer_bound t z hz
  have hR : ∀ z ∈ [2*a,2*a+4,9,2,9]++[10], z≤18 := by
    intro z hz
    simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
    omega
  obtain ⟨_,_,hn,hp⟩ := phase2_transport t a ht ha
  simp only [returned] at hn hp
  have hraw := even_raw_correlated t n (P++buffer t) [2*a,2*a+4,9,2,9] 10
    he hPB hR (buffer_forces_exit t P hP)
  have hprefix := even_buffer_transport t 10 P [2*a,2*a+4,9,2,9] he hP hR
    (by simpa [returned] using hp)
  simpa only [correlated,returned,List.cons_append,List.nil_append,hn,hp,hprefix,middle] using hraw

private theorem second_decomposition (a j : Nat) (ha : a≤7)
    (hj : j≤1) (hja : j=1 → a=2) :
    second a=List.replicate j 9++(second a).drop j := by
  have hcases : j=0 ∨ j=1 := by omega
  rcases hcases with rfl | rfl
  · simp
  · have ha2 := hja rfl
    subst a
    simp [second,x,y,z,v,h,u]

private theorem literal_frame_balance (A P R W : List Nat) (q j e r p : Nat)
    (hR : R=List.replicate j 9++R.drop j) (hrp : r+p=e+1)
    (hraw : correlated A q (R++rp W e)++W=
      correlated P (q+2*j) (R.drop j++rp W r)++rp W p) :
    A++rp (dual W) e=P++rp (dual W) r := by
  have hn := neutral_regroup P (R.drop j++rp W r) q j
  have hh : List.replicate j 9++(R.drop j++rp W r)=R++rp W r := by
    rw [←List.append_assoc,←hR]
  rw [hh] at hn
  rw [←hn,tile_regroup A R W q e,tile_regroup P R W q r] at hraw
  have heq : correlated (A++rp (dual W) e) q R++rp W (e+1)=
      correlated (P++rp (dual W) r) q R++rp W (r+p) := by
    simpa only [List.append_assoc,←rp_succ',←MovingWall.rp_add] using hraw
  rw [hrp] at heq
  simpa only [correlated,word,List.append_left_inj] using heq

private theorem first_frame (t a n q1 j0 p0 : Nat) (P P1 R1 : List Nat)
    (ht : t%6=2) (ha : a≤7) (hq1 : q1=n+2*j0)
    (hlen1 : P1.length+3=(P++buffer t).length+1+3*p0)
    (hfull0 : correlated (middle t P++buffer (t+1)) n (first a)++V (t+1)=
      correlated P1 q1 R1++rp (V (t+1)) p0) :
    j0=0 ∧ q1=n ∧ p0≤1 ∧ R1=first a++rp (V (t+1)) (1-p0) ∧
      P1=middle t P++rp (buffer (t+1)) p0 := by
  have hmLen : (middle t P).length=P.length+1 := by
    simp [middle,V3NeutralChannel.Recharge.leftPrefix,norm_length,Nat.add_comm]
  have hbLen (s : Nat) : (buffer s).length=3 := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,(background_sizes s).2]
  have hcut0 := extract_cut (middle t P++buffer (t+1)) P1 (first a) R1
    (V (t+1)) (V (t+1)) n q1 j0 p0 (background_sizes (t+1)).2
    (background_sizes (t+1)).2 hq1
    (by simp only [List.length_append,hbLen,hmLen] at hlen1 ⊢;omega) hfull0
  obtain ⟨_,_,hn0,hp0⟩ := phase2_transport t a ht ha
  obtain ⟨hj0,hp01,hR1⟩ := (first_cut_iff t a j0 p0 R1 ht ha).mp
    (by simpa only [hn0,hp0] using hcut0)
  have hq1n : q1=n := by omega
  have hpCases : p0=0 ∨ p0=1 := by omega
  refine ⟨hj0,hq1n,hp01,hR1,?_⟩
  rcases hpCases with h0 | h1
  · have hr : R1=first a++V (t+1) := by simpa [h0,rp] using hR1
    have hh := hfull0
    rw [hq1n,hr,h0] at hh
    simpa only [h0,correlated,word,dual,V3ComplementBuffer.Transport.flip,buffer,
      List.reverse_append,List.map_append,List.append_assoc,rp_zero,List.append_nil,
      List.append_left_inj] using hh.symm
  · have hr : R1=first a := by simpa [h1,rp] using hR1
    have hh := hfull0
    rw [hq1n,hr,h1] at hh
    simpa only [h1,correlated,word,rp_succ,rp_zero,List.append_nil,
      List.append_left_inj] using hh.symm

private theorem intermediate_bounds (t a p0 : Nat) (P P1 R1 : List Nat)
    (ht : t%6=2) (ha : a≤7) (hp01 : p0≤1)
    (hP1 : P1=middle t P++rp (buffer (t+1)) p0)
    (hR1 : R1=first a++rp (V (t+1)) (1-p0)) :
    (∀ z ∈ P1, z≤18) ∧ (∀ z ∈ R1, z≤18) := by
  have hm1 : (t+1)%6=3 := by omega
  have hv1 : V (t+1)=[2,5,5] := by simp [V,hm1,N76AssemblyMod11.innerBands]
  have hpCases : p0=0 ∨ p0=1 := by omega
  have hM := middle_bound t P
  constructor
  · rw [hP1]
    rcases hpCases with h0 | h1
    · simpa [h0,rp] using hM
    · simp only [h1,rp_succ,rp_zero,List.append_nil,List.mem_append]
      intro z hz
      rcases hz with hz | hz
      · exact hM z hz
      · exact buffer_bound (t+1) z hz
  · rw [hR1]
    have hf := first_bound a ha
    rcases hpCases with h0 | h1
    · intro z hz
      simp [h0,rp,hv1] at hz
      rcases hz with hz | rfl | rfl
      · exact hf z hz
      all_goals decide
    · simpa [h1,rp] using hf

private theorem intermediate_data (t a p0 : Nat) (P P1 R1 : List Nat)
    (ht : t%6=2) (ha : a≤7) (hp01 : p0≤1)
    (hmid : lowCarry (t+1) (middle t P)=1)
    (hP1 : P1=middle t P++rp (buffer (t+1)) p0)
    (hR1 : R1=first a++rp (V (t+1)) (1-p0)) :
    lowCarry (t+1) P1=1-rightCarry (t+1) ∧
    capNext (t+1) R1=second a++rp (V (t+2)) (1-p0) ∧
    capPort (t+1) R1=V (t+2) ∧
    oddPrefix (t+1) P1 R1++rp (buffer (t+2)) (1-p0)=advance t P++buffer (t+2) := by
  have ho : (t+1)%2=1 := by omega
  have hm1 : (t+1)%6=3 := by omega
  have hm2 : (t+2)%6=4 := by omega
  have hpCases : p0=0 ∨ p0=1 := by omega
  have hM := middle_bound t P
  have hR1b := (intermediate_bounds t a p0 P P1 R1 ht ha hp01 hP1 hR1).2
  have hop1 : lowCarry (t+1) P1=1-rightCarry (t+1) := by
    rcases hpCases with h0 | h1
    · simpa [hP1,h0,rp,rightCarry,hm1] using hmid
    · simpa [hP1,h1,rp] using buffer_forces_exit (t+1) (middle t P) hM
  obtain ⟨_,_,hn1,hp1⟩ := phase3_with_tiles (t+1) a (1-p0) hm1 ha
  have hn1' : capNext (t+1) R1=second a++rp (V (t+2)) (1-p0) := by
    simpa only [←hR1,Nat.add_assoc] using hn1
  have hp1' : capPort (t+1) R1=V (t+2) := by
    simpa only [←hR1,Nat.add_assoc] using hp1
  refine ⟨hop1,hn1',hp1',?_⟩
  rcases hpCases with h0 | h1
  · have hlo : (norm 10 R1 (capIn (t+1) R1)).2≤1 :=
      norm_carry_le_one 10 (by decide) R1 _ hR1b (by unfold capIn;omega)
    have hp : rightPort (t+1) (exitLow (t+1) R1)=V (t+1+1) := by
      simpa only [capPort,ho,if_true,exitLow,Nat.add_assoc] using hp1'
    have hz := (odd_port_arithmetic (t+1) _ 0 ho hlo (by decide)).2.mp hp
    have hz' : exitLow (t+1) R1=0 := hz
    simp [oddPrefix,hz',hP1,h0,rp,advance]
  · have hprefix := odd_buffer_transport (t+1) (middle t P) R1 ho hM hR1b
      (by simpa only [Nat.add_assoc] using hp1')
    have hdef : defect (t+1) 1=buffer (t+2) := by
      simp [defect,buffer,dual,V3ComplementBuffer.Transport.flip,V,hm2,N76AssemblyMod11.innerBands,Nat.add_assoc]
    simpa [hP1,h1,rp,hmid,hdef,advance] using hprefix

/-- The first two complete post-refill moving cuts determine both actual
caps and the exact outside-prefix supply equation. The reached middle
carry supplies every later opposed carry used here. No target-width,
intermediate-bound, or independent cap/port equation is assumed. -/
theorem original_pair_supply
    (t a n q1 q2 j0 p0 j1 p1 : Nat) (P P1 P2 R1 R2 : List Nat)
    (ht : t%6=2) (ha : a≤7) (hP : ∀ z ∈ P, z≤18)
    (hmid : lowCarry (t+1) (middle t P)=1)
    (hq1 : q1=n+2*j0) (hq2 : q2=q1+2*j1)
    (hlen1 : P1.length+3=(P++buffer t).length+1+3*p0)
    (hlen2 : P2.length+3=P1.length+3*p1)
    (hstep0 : mwNextJ 10 (B t) (U t)
      (correlated (P++buffer t) (n+1) (returned a)) (V t) (C t)=
      U (t+1) ++ (correlated P1 q1 R1++rp (V (t+1)) p0))
    (hstep1 : mwNextJ 10 (B (t+1)) (U (t+1))
      (correlated P1 q1 R1) (V (t+1)) (C (t+1))=
      U (t+2) ++ (correlated P2 q2 R2++rp (V (t+2)) p1)) :
    j0=0 ∧ q1=n ∧ q2=n+2*j1 ∧ p0≤1 ∧
      j1≤1 ∧ (j1=1 → a=2) ∧ p0+p1≤2 ∧
      P1=middle t P++rp (buffer (t+1)) p0 ∧
      R2=(second a).drop j1++rp (V (t+2)) (2-p0-p1) ∧
      P2++rp (buffer (t+2)) (2-p0-p1)=advance t P++buffer (t+2) := by
  have ho : (t+1)%2=1 := by omega
  have hfull0 : correlated (middle t P++buffer (t+1)) n (first a)++V (t+1)=
      correlated P1 q1 R1++rp (V (t+1)) p0 := by
    simpa only [List.append_right_inj] using
      (first_even_raw t a n P ht ha hP).symm.trans hstep0
  obtain ⟨hj0,hq1n,hp01,hR1shape,hP1shape⟩ :=
    first_frame t a n q1 j0 p0 P P1 R1 ht ha hq1 hlen1 hfull0
  have hq2n : q2=n+2*j1 := by omega
  obtain ⟨hP1b,hR1b⟩ := intermediate_bounds t a p0 P P1 R1 ht ha hp01 hP1shape hR1shape
  obtain ⟨hop1,hn1,hp1,hstock⟩ :=
    intermediate_data t a p0 P P1 R1 ht ha hp01 hmid hP1shape hR1shape
  let A := oddPrefix (t+1) P1 R1
  have hA : A.length=P1.length := by simp [A,oddPrefix,leftOdd,norm_length]
  have hraw1 := odd_raw_correlated (t+1) q1 P1 R1 ho hP1b hR1b hop1
  have hfull1 : correlated A q1 (capNext (t+1) R1)++capPort (t+1) R1=
      correlated P2 q2 R2++rp (V (t+2)) p1 := by
    have hh := hraw1.symm.trans hstep1
    have hl :
        (leftPort (t+1) (norm 10 P1.reverse (1-exitLow (t+1) R1)).2).length=
        (U (t+2)).length := by
      simp [leftPort,length_mwYU,norm_length,(background_sizes (t+1)).1,
        (background_sizes (t+2)).1]
    exact (List.append_inj hh hl).2
  have hport1 : (capPort (t+1) R1).length=3 := by
    rw [hp1]
    exact (background_sizes (t+2)).2
  have hcut1 := extract_cut A P2 (capNext (t+1) R1) R2 (capPort (t+1) R1)
    (V (t+2)) q1 q2 j1 p1 hport1 (background_sizes (t+2)).2 hq2 (by omega) hfull1
  obtain ⟨hj1,hja,hp1bound,hR2⟩ :=
    (second_cut_iff (t+1) a (1-p0) j1 p1 R2 (by omega) ha).mp
      (by simpa only [hR1shape,Nat.add_assoc] using hcut1)
  have hbudget : p0+p1≤2 := by omega
  have hrest : 1-p0+1-p1=2-p0-p1 := by omega
  have hR2shape : R2=(second a).drop j1++rp (V (t+2)) (2-p0-p1) := by
    simpa only [hrest,Nat.add_assoc] using hR2
  have hframe : A++rp (buffer (t+2)) (1-p0)=
      P2++rp (buffer (t+2)) (2-p0-p1) := by
    apply literal_frame_balance A P2 (second a) (V (t+2)) n j1 (1-p0) (2-p0-p1) p1
      (second_decomposition a j1 ha hj1 hja) (by omega)
    simpa only [hq1n,hq2n,hn1,hp1,hR2shape] using hfull1
  refine ⟨hj0,hq1n,hq2n,hp01,hj1,hja,hbudget,hP1shape,hR2shape,?_⟩
  exact hframe.symm.trans hstock

#print axioms original_pair_supply
end V3RefillSupply.Supply
