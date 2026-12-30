import P196.Boundaries.V3Junctions.BackwardCompatibility.ExactFour

/-! upstream carry realization for the phase3 five-prefix branch. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem prefix_carry_le (t : Nat) (A S : List Nat)
    (hJ : ∀ v∈A++S, v≤18) : (norm 10 A (mwcU 10 (B t) (U t))).2≤1 := by
  apply norm_carry_le_one 10 (by decide) A _
  · intro v hv
    exact hJ v (by simp [hv])
  · exact (background_hyp t (A++S) hJ).cU_le

private theorem odd_suffix (t : Nat) (A S K : List Nat) (ht : t%2=1)
    (hJ : ∀ v∈A++S, v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++S) (V t) (C t)=U (t+1)++(K++V (t+1))) :
    ∃ D, K=D++List.zipWith (·+·)
      (norm 10 S (norm 10 A (mwcU 10 (B t) (U t))).2).1
      (norm 10 S.reverse (rightCarry t)).1.reverse := by
  have hm := ((odd_splice_iff t (A++S) K ht hJ).mp h).2.2
  unfold oddMiddle at hm
  rw [norm_append,List.reverse_append,norm_append,List.reverse_append] at hm
  rw [List.zipWith_append (by simp [norm_length])] at hm
  exact ⟨_,hm.symm⟩

private theorem odd_5312120 (t : Nat) (A K : List Nat) (ht : t%6=3)
    (hJ : ∀ v∈A++[5,3,12,12,0], v≤18)
    (hin : (norm 10 A (mwcU 10 (B t) (U t))).2=0)
    (h : mwNextJ 10 (B t) (U t) (A++[5,3,12,12,0]) (V t) (C t)=U (t+1)++(K++V (t+1))) :
    ∃ D, K=D++[10,7,5,5,1] := by
  obtain ⟨D,hD⟩ := odd_suffix t A [5,3,12,12,0] K (by omega) hJ h
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  exact ⟨D,by simpa [norm_cons,hr,hin] using hD⟩

private theorem even_107551 (t : Nat) (A K : List Nat) (ht : t%6=4)
    (hJ : ∀ v∈A++[10,7,5,5,1], v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++[10,7,5,5,1]) (V t) (C t)=U (t+1)++(K++V (t+1))) :
    ∃ D, K=D++[8,12,10,6] := by
  have hb : ∀ v∈(A++[10,7,5,5])++[1], v≤18 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ
  have hm := ((even_splice_iff t (A++[10,7,5,5]) K 1 (by omega) hb).mp
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)).2
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  have he := prefix_carry_le t A [10,7,5,5,1] hJ
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A++[10,7,5,5])++[1]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1++[(norm 10 A (mwcU 10 (B t) (U t))).2])
    (l₂ := z::(norm 10 A.reverse 1).1.reverse)
    (l₁' := [8,5,5,1]) (l₂' := [0,7,5,5]) (by simp [norm_length])
  refine ⟨List.zipWith (·+·) ((norm 10 A (mwcU 10 (B t) (U t))).1++[(norm 10 A (mwcU 10 (B t) (U t))).2])
    (z::(norm 10 A.reverse 1).1.reverse),?_⟩
  rw [←hm]
  rcases (by omega : (norm 10 A (mwcU 10 (B t) (U t))).2=0 ∨
    (norm 10 A (mwcU 10 (B t) (U t))).2=1) with he0 | he0
  all_goals simpa [evenMiddle,norm_append,norm_cons,hr,he0,z,List.append_assoc] using hs

private theorem odd_812106 (t : Nat) (A K : List Nat) (ht : t%6=5)
    (hJ : ∀ v∈A++[8,12,10,6], v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++[8,12,10,6]) (V t) (C t)=U (t+1)++(K++V (t+1))) :
    ∃ D, K=D++[17+(norm 10 A (mwcU 10 (B t) (U t))).2,5,1,13] := by
  obtain ⟨D,hD⟩ := odd_suffix t A [8,12,10,6] K (by omega) hJ h
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  have he := prefix_carry_le t A [8,12,10,6] hJ
  rcases (by omega : (norm 10 A (mwcU 10 (B t) (U t))).2=0 ∨
    (norm 10 A (mwcU 10 (B t) (U t))).2=1) with he0 | he0
  all_goals exact ⟨D,by simpa [norm_cons,hr,he0] using hD⟩

private theorem even_k5113 (t : Nat) (A K : List Nat) (k : Nat) (ht : t%6=0) (hk : k≤1)
    (hJ : ∀ v∈A++[17+k,5,1,13], v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++[17+k,5,1,13]) (V t) (C t)=U (t+1)++(K++V (t+1))) :
    ∃ D, K=D++[13+k,6,5] := by
  have hb : ∀ v∈(A++[17+k,5,1])++[13], v≤18 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ
  have hm := ((even_splice_iff t (A++[17+k,5,1]) K 13 (by omega) hb).mp
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)).2
  have hr : rightCarry t=1 := by simp [rightCarry,ht]
  have he := prefix_carry_le t A [17+k,5,1,13] hJ
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A++[17+k,5,1])++[13]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1++[(17+k+(norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (l₂ := z::(norm 10 A.reverse 1).1.reverse)
    (l₁' := [6,1,3]) (l₂' := [7+k,5,2]) (by simp [norm_length])
  refine ⟨List.zipWith (·+·) ((norm 10 A (mwcU 10 (B t) (U t))).1++[(17+k+(norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (z::(norm 10 A.reverse 1).1.reverse),?_⟩
  rw [←hm]
  rcases (by omega : k=0 ∨ k=1) with hk0 | hk0
  all_goals rcases (by omega : (norm 10 A (mwcU 10 (B t) (U t))).2=0 ∨
    (norm 10 A (mwcU 10 (B t) (U t))).2=1) with he0 | he0
  all_goals simpa [evenMiddle,norm_append,norm_cons,hr,hk0,he0,z,List.append_assoc] using hs

private theorem odd_k65 (t : Nat) (A K : List Nat) (k : Nat) (ht : t%6=1) (hk : k≤1)
    (hJ : ∀ v∈A++[13+k,6,5], v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++[13+k,6,5]) (V t) (C t)=U (t+1)++(K++V (t+1))) :
    ∃ D, K=D++[6+2*k+(norm 10 A (mwcU 10 (B t) (U t))).2,13,10] := by
  obtain ⟨D,hD⟩ := odd_suffix t A [13+k,6,5] K (by omega) hJ h
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  have he := prefix_carry_le t A [13+k,6,5] hJ
  rcases (by omega : k=0 ∨ k=1) with hk0 | hk0
  all_goals rcases (by omega : (norm 10 A (mwcU 10 (B t) (U t))).2=0 ∨
    (norm 10 A (mwcU 10 (B t) (U t))).2=1) with he0 | he0
  all_goals exact ⟨D,by simpa [norm_cons,hr,hk0,he0] using hD⟩

private theorem even_w1310 (t : Nat) (A K : List Nat) (w : Nat) (ht : t%6=2)
    (hJ : ∀ v∈A++[w,13,10], v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++[w,13,10]) (V t) (C t)=U (t+1)++(K++V (t+1))) :
    ∃ D, K=D++[3+(w+(norm 10 A (mwcU 10 (B t) (U t))).2)/10+(w+1)%10,5] := by
  have hb : ∀ v∈(A++[w,13])++[10], v≤18 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ
  have hm := ((even_splice_iff t (A++[w,13]) K 10 (by omega) hb).mp
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)).2
  have hr : rightCarry t=1 := by simp [rightCarry,ht]
  have he := prefix_carry_le t A [w,13,10] hJ
  have hw : w≤18 := hJ w (by simp)
  have hout : (w+(norm 10 A (mwcU 10 (B t) (U t))).2)/10≤1 := by omega
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A++[w,13])++[10]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1++[(w+(norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (l₂ := z::(norm 10 A.reverse ((w+1)/10)).1.reverse)
    (l₁' := [3+(w+(norm 10 A (mwcU 10 (B t) (U t))).2)/10,1])
    (l₂' := [(w+1)%10,4]) (by simp [norm_length])
  refine ⟨List.zipWith (·+·) ((norm 10 A (mwcU 10 (B t) (U t))).1++[(w+(norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (z::(norm 10 A.reverse ((w+1)/10)).1.reverse),?_⟩
  rw [←hm]
  rcases (by omega : (w+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=0 ∨
    (w+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=1) with he0 | he0
  all_goals simpa [evenMiddle,norm_append,norm_cons,hr,he0,z,List.append_assoc] using hs

private theorem forced_pair_carries (k g h z : Nat) (hk : k≤1) (hg : g≤1)
    (hh : h≤1) (hz : z≤1)
    (hout : (3+(6+2*k+g+h)/10+(6+2*k+g+1)%10+z)/10=0) : k=1 ∧ g=1 := by
  have hf : ∀ k g h z : Fin 2,
    (3+(6+2*k.val+g.val+h.val)/10+(6+2*k.val+g.val+1)%10+z.val)/10=0 → k.val=1 ∧ g.val=1 := by
    decide +kernel
  exact hf ⟨k,by omega⟩ ⟨g,by omega⟩ ⟨h,by omega⟩ ⟨z,by omega⟩ hout

/-- Eight full splices from the phase3 five-prefix branch force two later
upstream carries. The complete source rows remain arbitrary and bounded. -/
theorem five_prefix_eight_splices (t : Nat) (J : Nat → List Nat) (A : List Nat)
    (ht : t%6=3) (hstart : J 0=A++[5,3,12,12,0])
    (hin : (norm 10 A (mwcU 10 (B t) (U t))).2=0)
    (hb : ∀ i<8, ∀ x∈J i, x≤18)
    (hs : ∀ i<8,
      mwNextJ 10 (B (t+i)) (U (t+i)) (J i) (V (t+i)) (C (t+i)) =
        U (t+i+1) ++ (J (i+1) ++ V (t+i+1))) :
    ∃ A1 A2 A3 A4 A5,
      J 1=A1++[10,7,5,5,1] ∧ J 2=A2++[8,12,10,6] ∧
      J 3=A3++[18,5,1,13] ∧ J 4=A4++[14,6,5] ∧ J 5=A5++[9,13,10] ∧
      (norm 10 A2 (mwcU 10 (B (t+2)) (U (t+2)))).2=1 ∧
      (norm 10 A4 (mwcU 10 (B (t+4)) (U (t+4)))).2=1 := by
  have hb0 : ∀ x∈A++[5,3,12,12,0], x≤18 := by simpa only [hstart] using hb 0 (by decide)
  have hs0 : mwNextJ 10 (B t) (U t) (A++[5,3,12,12,0]) (V t) (C t)=U (t+1)++(J 1++V (t+1)) := by
    simpa only [hstart,Nat.add_zero] using hs 0 (by decide)
  obtain ⟨A1,h1⟩ := odd_5312120 t A (J 1) ht hb0 hin hs0
  have hb1 : ∀ x∈A1++[10,7,5,5,1], x≤18 := by simpa only [h1] using hb 1 (by decide)
  have hs1 := hs 1 (by decide)
  rw [h1] at hs1
  obtain ⟨A2,h2⟩ := even_107551 (t+1) A1 (J 2) (by omega) hb1 hs1
  have hb2 : ∀ x∈A2++[8,12,10,6], x≤18 := by simpa only [h2] using hb 2 (by decide)
  let k := (norm 10 A2 (mwcU 10 (B (t+2)) (U (t+2)))).2
  have hk : k≤1 := prefix_carry_le (t+2) A2 [8,12,10,6] hb2
  have hs2 := hs 2 (by decide)
  rw [h2] at hs2
  obtain ⟨A3,h3⟩ := odd_812106 (t+2) A2 (J 3) (by omega) hb2 hs2
  change J 3=A3++[17+k,5,1,13] at h3
  have hb3 : ∀ x∈A3++[17+k,5,1,13], x≤18 := by simpa only [h3] using hb 3 (by decide)
  have hs3 := hs 3 (by decide)
  rw [h3] at hs3
  obtain ⟨A4,h4⟩ := even_k5113 (t+3) A3 (J 4) k (by omega) hk hb3 hs3
  have hb4 : ∀ x∈A4++[13+k,6,5], x≤18 := by simpa only [h4] using hb 4 (by decide)
  let g := (norm 10 A4 (mwcU 10 (B (t+4)) (U (t+4)))).2
  have hg : g≤1 := prefix_carry_le (t+4) A4 [13+k,6,5] hb4
  have hs4 := hs 4 (by decide)
  rw [h4] at hs4
  let w := 6+2*k+g
  obtain ⟨A5,h5⟩ := odd_k65 (t+4) A4 (J 5) k (by omega) hk hb4 hs4
  change J 5=A5++[w,13,10] at h5
  have hb5 : ∀ x∈A5++[w,13,10], x≤18 := by simpa only [h5] using hb 5 (by decide)
  let h := (norm 10 A5 (mwcU 10 (B (t+5)) (U (t+5)))).2
  have hh : h≤1 := prefix_carry_le (t+5) A5 [w,13,10] hb5
  have hs5 := hs 5 (by decide)
  rw [h5] at hs5
  let y := 3+(w+h)/10+(w+1)%10
  obtain ⟨A6,h6⟩ := even_w1310 (t+5) A5 (J 6) w (by omega) hb5 hs5
  change J 6=A6++[y,5] at h6
  let z := (norm 10 A6 (mwcU 10 (B (t+6)) (U (t+6)))).2
  have hz : z≤1 := prefix_carry_le (t+6) A6 [y,5]
    (by simpa only [h6] using hb 6 (by decide))
  obtain ⟨D,E,F,hr,hbranches⟩ := V3BackwardCompatibility.phase1_pair_four_splices_exact
    (t+4) (fun i => J (4+i)) (A4++[13+k]) 6 (by omega)
    (by simpa only [Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] using h4)
    (fun i hi => hb (4+i) (by omega))
    (fun i hi => by simpa only [Nat.add_assoc] using hs (4+i) (by omega))
  have hE : J 6=E++[5] ∧ (norm 10 E (mwcU 10 (B (t+6)) (U (t+6)))).2=0 := by
    rcases hbranches with hbad | hbad | ⟨_,_,hE,_,hc⟩
    · omega
    · omega
    · exact ⟨by simpa only [Nat.reduceAdd] using hE,
        by simpa only [Nat.add_assoc,Nat.reduceAdd] using hc⟩
  have er : E=A6++[y] := (List.append_left_inj [5]).mp (by
    rw [←hE.1,h6]
    simp only [List.append_assoc,List.cons_append,List.nil_append])
  have houtE := hE.2
  rw [er] at houtE
  have hout : (y+z)/10=0 := by simpa [z,norm_append,norm_cons] using houtE
  have hforced := forced_pair_carries k g h z hk hg hh hz hout
  refine ⟨A1,A2,A3,A4,A5,h1,h2,?_,?_,?_,hforced.1,hforced.2⟩
  · simpa only [hforced.1] using h3
  · simpa only [hforced.1] using h4
  · simpa only [w,hforced.1,hforced.2] using h5

#print axioms five_prefix_eight_splices
end V3BackwardCompatibility


