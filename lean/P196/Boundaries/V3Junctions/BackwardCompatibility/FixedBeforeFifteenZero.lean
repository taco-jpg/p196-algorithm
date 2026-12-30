import P196.Boundaries.V3Junctions.BackwardCompatibility.SecondBackwardCoefficient

/-! The next coefficient forced by a fixed prefix in the explicit phase3 inlet0
branch. Only four evaluations of the original junction operator are used. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def front (d : Nat) : Nat → List Nat
  | 0 => (U 1).take 17++[d,15,6,4,11,4,5]
  | i+1 => ((mwNextJ 10 (B (1+i)) (U (1+i)) (front d i) (V (1+i)) (C (1+i))).drop 20).take 24

private theorem actual_front (J : Nat → List Nat) (d : Nat)
    (hstart : J 0=(U 1).take 17++[d,15,6,4,11,4,5])
    (hb : ∀ i<10, ∀ x∈J i, x≤18)
    (hs : ∀ i<10,
      mwNextJ 10 (B (1+i)) (U (1+i)) (J i) (V (1+i)) (C (1+i)) =
        U (1+i+1) ++ (J (i+1) ++ V (1+i+1))) :
    ∀ i, i≤4 → J i=front d i ∧ (J i).length=24 := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨hstart,?_⟩
    rw [hstart]
    change 17+7=24
    rfl
  | succ i ih =>
    intro hi
    have hp := ih (by omega)
    have hlen := splice_length (1+i) (J i) (J (i+1)) (hb i (by omega)) (hs i (by omega))
    have hn : (J (i+1)).length=24 := hlen.trans hp.2
    refine ⟨?_,hn⟩
    apply Eq.symm
    dsimp only [front]
    rw [←hp.1,hs i (by omega),List.drop_left' (background_sizes (1+i+1)).1]
    exact List.take_left' hn

/-- With this fixed earlier prefix, the inlet0 branch forces predecessor3.
No existence of the ten-splice chain is asserted. -/
theorem fixed_before_fifteen_zero_branch (J : Nat → List Nat) (R : List Nat) (d : Nat)
    (hstart : J 0=(U 1).take 17++[d,15,6,4,11,4,5])
    (hmid : J 2=R++[5,3,12,12,0])
    (hmidcarry : (norm 10 R (mwcU 10 (B 3) (U 3))).2=0)
    (hb : ∀ i<10, ∀ x∈J i, x≤18)
    (hs : ∀ i<10,
      mwNextJ 10 (B (1+i)) (U (1+i)) (J i) (V (1+i)) (C (1+i)) =
        U (1+i+1) ++ (J (i+1) ++ V (1+i+1))) : d=3 := by
  have hd := predecessor_before_fifteen_zero_branch 1 J ((U 1).take 17) R d
    (by decide) hstart hmid hmidcarry hb hs
  have hin : (norm 10 ((U 1).take 17) (mwcU 10 (B 1) (U 1))).2=0 := by decide +kernel
  rw [hin] at hd
  have htrace := actual_front J d hstart hb hs
  have hrlen : R.length=19 := by
    have hh := (htrace 2 (by decide)).2
    rw [hmid] at hh
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hReq : R=(front d 2).take 19 := by
    rw [←(htrace 2 (by decide)).1,hmid,List.take_left' hrlen]
  obtain ⟨S1,S2,S3,S4,S5,hs1,hs2,hs3,hs4,hs5,hc2,hc4⟩ :=
    five_prefix_eight_splices 3 (fun i => J (2+i)) R (by decide)
      (by simpa only [Nat.add_zero] using hmid) hmidcarry
      (fun i hi => hb (2+i) (by omega))
      (fun i hi => by simpa only [←Nat.add_assoc,Nat.reduceAdd] using hs (2+i) (by omega))
  simp only [Nat.reduceAdd] at hs2 hc2
  have hslen : S2.length=20 := by
    have hh := (htrace 4 (by decide)).2
    rw [hs2] at hh
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hSeq : S2=(front d 4).take 20 := by
    rw [←(htrace 4 (by decide)).1,hs2,List.take_left' hslen]
  rcases hd with ⟨hd,_⟩ | hd | ⟨_,hbad⟩ | ⟨_,hbad⟩ | ⟨hd,_⟩
  · subst d
    have hzero : (norm 10 ((front 1 4).take 20) (mwcU 10 (B 5) (U 5))).2=0 := by decide +kernel
    rw [←hSeq] at hzero
    omega
  · exact hd
  · omega
  · omega
  · subst d
    have hone : (norm 10 ((front 8 2).take 19) (mwcU 10 (B 3) (U 3))).2=1 := by decide +kernel
    rw [←hReq] at hone
    omega

#print axioms fixed_before_fifteen_zero_branch
end V3BackwardCompatibility
