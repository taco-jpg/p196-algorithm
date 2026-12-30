import P196.Boundaries.V3Junctions.NeutralPrefix.SixPhasePrefix

/-! Exact coupled ten-splice consequence for the neutral-prefix construction. -/
namespace V3NeutralPrefix
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail V3NeutralRegeneration
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- Exact original-splice transport of the adjoining coefficient through one
six-phase lap, constrained by the next four splices. Prefixes and carries are
extracted from the actual rows, not independently prescribed. -/
theorem neutral_ten_splice_compatibility (t : Nat) (J : Nat → List Nat)
    (A : List Nat) (b a : Nat) (ht : t % 6 = 1)
    (hstart : J 0 = A ++ [b,a,11,4,5])
    (hin : (norm 10 (A ++ [b,a]) (mwcU 10 (B t) (U t))).2 = 0)
    (hb : ∀ i < 10, ∀ x ∈ J i, x ≤ 18)
    (hs : ∀ i < 10,
      mwNextJ 10 (B (t + i)) (U (t + i)) (J i) (V (t + i)) (C (t + i)) =
        U (t + i + 1) ++ (J (i + 1) ++ V (t + i + 1))) :
    ∃ A1 A2 A3 A4 A5 A6 A7,
      let e0 := (norm 10 A (mwcU 10 (B t) (U t))).2
      let b1 := (b+e0)%10 + (b+a/9)%10
      let r := b1%10
      let e2 := (norm 10 A2 (mwcU 10 (B (t+2)) (U (t+2)))).2
      let r2 := (r+e2)%10 + (r+1)%10
      let e3 := (norm 10 A3 (mwcU 10 (B (t+3)) (U (t+3)))).2
      let s := 5+(r2+e3)/10+r2%10
      let e4 := (norm 10 A4 (mwcU 10 (B (t+4)) (U (t+4)))).2
      let u := (s+e4)%10+(s+1)%10
      let e5 := (norm 10 A5 (mwcU 10 (B (t+5)) (U (t+5)))).2
      let v := 1+(u+e5)/10+u%10
      let e6 := (norm 10 A6 (mwcU 10 (B (t+6)) (U (t+6)))).2
      J 1 = A1 ++ [b1,9,2,9,10] ∧ J 2 = A2 ++ [r,12,12,0] ∧
      J 3 = A3 ++ [r2,5,5,1] ∧ J 4 = A4 ++ [s,10,6] ∧
      J 5 = A5 ++ [u,1,13] ∧ J 6 = A6 ++ [v,5] ∧
      J 7 = A7 ++ [2*v+e6,10] ∧
      (a=4 ∨ a=9) ∧ (b+e0)/10=0 ∧
      (b1+(norm 10 A1 (mwcU 10 (B (t+1)) (U (t+1)))).2)/10=1 ∧
      (r+e2)/10=0 ∧ (s+e4)/10=1 ∧
      ((v=2 ∧ e6=0) ∨
       (v=4 ∧ e6=1 ∧ (norm 10 A7 (mwcU 10 (B (t+7)) (U (t+7)))).2=0) ∨
       (v=6 ∧ e6=1)) := by
  have hstart' : J 0 = (A ++ [b]) ++ [a,11,4,5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hstart
  have hin' : (norm 10 ((A ++ [b]) ++ [a]) (mwcU 10 (B t) (U t))).2 = 0 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hin
  obtain ⟨ha,hc0,R1,R2,R3,R4,R5,hr1,hr2,hr3,hr4,hr5,hc1,hc2,hc4⟩ :=
    neutral_prefix_compatibility t J (A ++ [b]) a ht hstart' hin'
      (fun i hi => hb i (by omega)) (fun i hi => hs i (by omega))
  have hb0 : ∀ x ∈ A ++ [b,a,11,4,5], x ≤ 18 := by
    simpa only [hstart] using hb 0 (by decide)
  have hs0 : mwNextJ 10 (B t) (U t) (A ++ [b,a,11,4,5]) (V t) (C t) =
      U (t+1) ++ (J 1 ++ V (t+1)) := by
    simpa only [hstart,Nat.add_zero] using hs 0 (by decide)
  let e0 := (norm 10 A (mwcU 10 (B t) (U t))).2
  have hout0 : (b+e0)/10=0 := by simpa [e0,norm_append,norm_cons] using hc0
  let b1 := (b+e0)%10+(b+a/9)%10
  obtain ⟨A1,h1⟩ := odd_ba1145_prefix t A (J 1) b a ht ha hb0 hc0 hs0
  change J 1 = A1 ++ [b1,9,2,9,10] at h1
  have er1 : R1 = A1 ++ [b1] := (List.append_left_inj [9,2,9,10]).mp (by
    rw [←hr1,h1]
    simp only [List.append_assoc,List.cons_append,List.nil_append])
  rw [er1] at hc1
  have hout1 : (b1+(norm 10 A1 (mwcU 10 (B (t+1)) (U (t+1)))).2)/10=1 := by
    simpa [norm_append,norm_cons] using hc1
  have hb1 : ∀ x ∈ A1 ++ [b1,9,2,9,10], x ≤ 18 := by simpa only [h1] using hb 1 (by decide)
  have hs1 := hs 1 (by decide)
  rw [h1] at hs1
  let r := b1%10
  obtain ⟨A2,h2⟩ := even_b92910_prefix (t+1) A1 (J 2) b1 (by omega) hb1 hout1 hs1
  change J 2 = A2 ++ [r,12,12,0] at h2
  have er2 : R2 = A2 ++ [r] := (List.append_left_inj [12,12,0]).mp (by
    rw [←hr2,h2]
    simp only [List.append_assoc,List.cons_append,List.nil_append])
  rw [er2] at hc2
  let e2 := (norm 10 A2 (mwcU 10 (B (t+2)) (U (t+2)))).2
  have hout2 : (r+e2)/10=0 := by simpa [e2,norm_append,norm_cons] using hc2
  have hb2 : ∀ x ∈ A2 ++ [r,12,12,0], x ≤ 18 := by simpa only [h2] using hb 2 (by decide)
  have hs2 := hs 2 (by decide)
  rw [h2] at hs2
  let r2 := (r+e2)%10+(r+1)%10
  obtain ⟨A3,h3⟩ := odd_r12120_prefix (t+2) A2 (J 3) r (by omega) hb2 hout2 hs2
  change J 3 = A3 ++ [r2,5,5,1] at h3
  have hb3 : ∀ x ∈ A3 ++ [r2,5,5,1], x ≤ 18 := by simpa only [h3] using hb 3 (by decide)
  have hs3 := hs 3 (by decide)
  rw [h3] at hs3
  let e3 := (norm 10 A3 (mwcU 10 (B (t+3)) (U (t+3)))).2
  let s := 5+(r2+e3)/10+r2%10
  obtain ⟨A4,h4⟩ := even_r551_prefix (t+3) A3 (J 4) r2 (by omega) hb3 hs3
  change J 4 = A4 ++ [s,10,6] at h4
  have er4 : R4 = A4 ++ [s] := (List.append_left_inj [10,6]).mp (by
    rw [←hr4,h4]
    simp only [List.append_assoc,List.cons_append,List.nil_append])
  rw [er4] at hc4
  let e4 := (norm 10 A4 (mwcU 10 (B (t+4)) (U (t+4)))).2
  have hout4 : (s+e4)/10=1 := by simpa [e4,norm_append,norm_cons] using hc4
  have hb4 : ∀ x ∈ A4 ++ [s,10,6], x ≤ 18 := by simpa only [h4] using hb 4 (by decide)
  have hs4 := hs 4 (by decide)
  rw [h4] at hs4
  let u := (s+e4)%10+(s+1)%10
  obtain ⟨A5,h5⟩ := odd_s106_prefix (t+4) A4 (J 5) s (by omega) hb4 hout4 hs4
  change J 5 = A5 ++ [u,1,13] at h5
  have hb5 : ∀ x ∈ A5 ++ [u,1,13], x ≤ 18 := by simpa only [h5] using hb 5 (by decide)
  have hs5 := hs 5 (by decide)
  rw [h5] at hs5
  let e5 := (norm 10 A5 (mwcU 10 (B (t+5)) (U (t+5)))).2
  let v := 1+(u+e5)/10+u%10
  obtain ⟨A6,h6⟩ := even_u113_prefix (t+5) A5 (J 6) u (by omega) hb5 hs5
  change J 6 = A6 ++ [v,5] at h6
  obtain ⟨A7,h7,hbranches⟩ := phase1_pair_four_splices (t+6) (fun i => J (6+i)) A6 v
    (by omega) (by simpa only [Nat.add_zero] using h6)
    (fun i hi => hb (6+i) (by omega))
    (fun i hi => by simpa only [Nat.add_assoc] using hs (6+i) (by omega))
  simp only [Nat.reduceAdd,Nat.add_assoc] at h7 hbranches
  exact ⟨A1,A2,A3,A4,A5,A6,A7,h1,h2,h3,h4,h5,h6,h7,ha,hout0,hout1,hout2,hout4,hbranches⟩

#print axioms neutral_ten_splice_compatibility
end V3NeutralPrefix
