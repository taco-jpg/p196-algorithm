import P196.NeutralNineCap.EightBulkSixteenCorridor

/-! A further actual predecessor restriction for root16.
All carry comparisons use the same complete accepted rows. -/
namespace NeutralNineCap.EightBulkSixteenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private theorem odd_one_triple (w c : Nat) (hq : (w+c)/10=0) :
    oddTail [w,7,6,10,1,2,5] c 5=
      [(w+c)%10+w%10,14,13,0,3,4,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_two_triple (t c : Nat) (ht : t≤18) (hc : c≤1) :
    evenTail [t,14,13,0,3,4,10] c 1 0=
      [4+(t+c)/10+(t+1)%10,9,4,3,7,5,2] := by
  have hq : (t+c)/10≤1 := by omega
  have hm : (14+(t+c)/10)%10=4+(t+c)/10 := by omega
  have hd : (14+(t+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem odd_three_triple (L c : Nat) (hq : (L+c)/10=1) :
    oddTail [L,9,4,3,7,5] c 2=
      [(L+c)%10+L%10,9,9,6,14,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem preceding_options (w t L N c1 c2 c3 c4 : Nat)
    (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1) (hc4 : c4≤1)
    (ht : t=2*w+c1) (ht18 : t≤18)
    (hL : L=4+(t+c2)/10+(t+1)%10)
    (hN : N=(L+c3)%10+L%10)
    (hq3 : (L+c3)/10=1) (hq4 : (N+c4)/10=1) :
    ((w=2 ∧ c1=0) ∨ (w=6 ∧ c1=1) ∨ (w=9 ∧ c1=0)) ∧ N=9 ∧ c4=1 := by
  have hqt : (t+c2)/10≤1 := by omega
  have hmt : (t+1)%10<10 := Nat.mod_lt _ (by decide)
  have hLhi : L≤14 := by omega
  have hLlo : 9≤L := by omega
  have hLopts : L=9 ∨ L=14 := by
    by_cases hL9 : L=9
    · exact Or.inl hL9
    · have hL10 : 10≤L := by omega
      have hm : L%10=L-10 := by omega
      have hm' : (L+c3)%10=L+c3-10 := by omega
      exact Or.inr (by omega)
  have htopts : t=4 ∨ t=13 ∨ t=18 := by
    by_cases ht9 : t=9
    · have hm : (t+1)%10=0 := by omega
      omega
    · by_cases htl : t<9
      · have hm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
        have hq : (t+c2)/10=0 := Nat.div_eq_of_lt (by omega)
        omega
      · have ht10 : 10≤t := by omega
        have hm : (t+1)%10=t-9 := by omega
        have hq : (t+c2)/10=1 := by omega
        omega
  have hw : (w=2 ∧ c1=0) ∨ (w=6 ∧ c1=1) ∨ (w=9 ∧ c1=0) := by
    rcases htopts with ht4|ht13|ht18' <;> omega
  have hN9 : N=9 ∧ c4=1 := by
    rcases hLopts with hL9|hL14
    · have hc31 : c3=1 := by omega
      have hn : N=9 := by
        simpa only [hL9,hc31,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hN
      exact ⟨hn,by omega⟩
    · have hm : L%10=4 := by omega
      have hm' : (L+c3)%10=4+c3 := by omega
      exact ⟨by omega,by omega⟩
  exact ⟨hw,hN9⟩

/-- One more actual coefficient before the phase1 root16 corridor.
The three alternatives retain its actual source-prefix exit. -/
theorem phase_one_seven_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (w : Nat)
    (hsource : word 1++R 1=P1++[w,7,6,10,1,2,5]) :
    ((w=2 ∧ exitCarry P1 0=0) ∨
      (w=6 ∧ exitCarry P1 0=1) ∨ (w=9 ∧ exitCarry P1 0=0)) ∧
      ∃ P5, word 5++R 5=P5++[9,9,16,11,6] ∧ exitCarry P5 0=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hshort : word 1++R 1=(P1++[w])++[7,6,10,1,2,5] := by
    simpa only [List.append_assoc,List.singleton_append] using hsource
  obtain ⟨_,hcQ1,Q3,Q4,Q5,hQ3,hcQ3,hQ4,hcQ4,hQ5,hcQ5⟩ :=
    EightBulkSixteenCorridor.phase_one_six_corridor k R hk h
      (P1++[w]) 7 (by decide) hshort
  change X 1=P1++[w,7,6,10,1,2,5] at hsource
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro a ha
    apply hW.source_bounded 1 (by decide) a
    rw [hsource]
    exact List.mem_append_left [w,7,6,10,1,2,5] ha)
  have hq1 : (w+c1)/10=0 := by
    rw [exit_append] at hcQ1
    simpa only [exitCarry,c1,C] using hcQ1
  have hwc : w+c1<10 := by omega
  have hm : w%10=w := Nat.mod_eq_of_lt (by omega)
  have hm' : (w+c1)%10=w+c1 := Nat.mod_eq_of_lt hwc
  let t := 2*w+c1
  have hsum : w+c1+w=t := by dsimp only [t]; omega
  have hw1 := hW.window1
  rw [hsource] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [w,7,6,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[t,14,13,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [w,7,6,10,1,2,5] c1 5=X 2++[10] at he
    rw [odd_one_triple w c1 hq1] at he
    simp only [hm,hm',hsum] at he
    have hh : (P2++[t,14,13,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro a ha
    apply hW.source_bounded 2 (by decide) a
    rw [h2]
    exact List.mem_append_left [t,14,13,0,3,4,10] ha)
  have ht18 : t≤18 := hW.source_bounded 2 (by decide) t (by rw [h2]; simp)
  let L := 4+(t+c2)/10+(t+1)%10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [14,13,0,3,4,10] t (C 2) 1 0 9
  have h3 : X 3=P3++[L,9,4,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [t,14,13,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [even_two_triple t c2 ht18 hc2] at he
    have hh : (P3++[L,9,4,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro a ha
    apply hW.source_bounded 3 (by decide) a
    rw [h3]
    exact List.mem_append_left [L,9,4,3,7,5] ha)
  have hpref3 : Q3=P3++[L] := by
    have he : Q3++[9,4,3,7,5]=(P3++[L])++[9,4,3,7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right he
  have hq3 : (L+c3)/10=1 := by
    rw [hpref3,exit_append] at hcQ3
    simpa only [exitCarry,c3,C] using hcQ3
  let N := (L+c3)%10+L%10
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [L,9,4,3,7,5] (C 3) 2
  have h4 : X 4=P4++[N,9,9,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [L,9,4,3,7,5] c3 2=X 4++[4] at he
    rw [odd_three_triple L c3 hq3] at he
    have hh : (P4++[N,9,9,6,14,10])++[4]=X 4++[4] := by
      simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro a ha
    apply hW.source_bounded 4 (by decide) a
    rw [h4]
    exact List.mem_append_left [N,9,9,6,14,10] ha)
  have hpref4 : Q4=P4++[N] := by
    have he : Q4++[9,9,6,14,10]=(P4++[N])++[9,9,6,14,10] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ4.symm.trans h4
    exact List.append_cancel_right he
  have hq4 : (N+c4)/10=1 := by
    rw [hpref4,exit_append] at hcQ4
    simpa only [exitCarry,c4,C] using hcQ4
  obtain ⟨hoptions,hN9,hc41⟩ := preceding_options w t L N c1 c2 c3 c4
    hc1 hc2 hc3 hc4 rfl ht18 rfl rfl hq3 hq4
  have h4' : X 4=P4++[9,9,9,6,14,10] := by
    simpa only [hN9] using h4
  have hw4 := hW.window4
  rw [h4'] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [9,9,6,14,10] 9 (C 4) 0 4 9
  have h5 : X 5=P5++[9,9,16,11,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [9,9,9,6,14,10] c4 0 4=X 5++[5] at he
    have hf : evenTail [9,9,9,6,14,10] 1 0 4=[9,9,16,11,6,5] := by rfl
    rw [hc41,hf] at he
    have hh : (P5++[9,9,16,11,6])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hpref5 : Q5=P5++[9] := by
    have he : Q5++[9,16,11,6]=(P5++[9])++[9,16,11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ5.symm.trans h5
    exact List.append_cancel_right he
  have hq5 : (9+exitCarry P5 0)/10=0 := by
    rw [hpref5,exit_append] at hcQ5
    simpa only [exitCarry] using hcQ5
  have hc5 : exitCarry P5 0≤1 := exit_bound P5 0 (by decide) (by
    intro a ha
    apply hW.source_bounded 5 (by decide) a
    rw [h5]
    exact List.mem_append_left [9,9,16,11,6] ha)
  exact ⟨hoptions,P5,h5,by omega⟩

/-- The earlier predecessor alphabet is retained as a projection. -/
theorem phase_one_seven_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (w : Nat)
    (hsource : word 1++R 1=P1++[w,7,6,10,1,2,5]) :
    (w=2 ∧ exitCarry P1 0=0) ∨
      (w=6 ∧ exitCarry P1 0=1) ∨ (w=9 ∧ exitCarry P1 0=0) :=
  (phase_one_seven_corridor k R hk h P1 w hsource).1

private theorem first_zero (z c : Nat) (hz : z≤18) (hc : c≤1) :
    evenTail [z,0,16,9,0,1,1,4] c 1 0=
      [z%10+(z+c)/10,7,6,10,1,2,5,5] := by
  have hq : (z+c)/10≤1 := by omega
  have hm : ((z+c)/10)%10=(z+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : ((z+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hm,hd] <;> omega

private theorem first_nine (z c : Nat) (hq : (z+c)/10=1) :
    evenTail [z,9,16,9,0,1,1,4] c 1 0=
      [(z+1)%10,7,6,10,1,2,5,5] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem inverse_zero (z c : Nat) (hz : z≤18) (hc : c≤1)
    (h : z%10+(z+c)/10=2 ∨ z%10+(z+c)/10=6 ∨ z%10+(z+c)/10=9) :
    z∈[2,6,9,11,15,18] := by
  simp only [List.mem_cons,List.mem_singleton]
  by_cases hz9 : z=9
  · omega
  · by_cases hzl : z<9
    · have hm : z%10=z := Nat.mod_eq_of_lt (by omega)
      have hq : (z+c)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
    · have hzg : 10≤z := by omega
      have hm : z%10=z-10 := by omega
      have hq : (z+c)/10=1 := by omega
      omega

private theorem inverse_nine (z c : Nat) (hz : z≤18) (hc : c≤1)
    (hq : (z+c)/10=1)
    (h : (z+1)%10=2 ∨ (z+1)%10=6 ∨ (z+1)%10=9) :
    z∈[11,15,18] := by
  have hz9 : 9≤z := by omega
  have hz_ne9 : z≠9 := by
    intro hh
    have hm : (z+1)%10=0 := by omega
    omega
  have hz10 : 10≤z := by omega
  have hm : (z+1)%10=z-9 := by omega
  simp only [List.mem_cons,List.mem_singleton]
  omega

private theorem root_image
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat)
    (hroot : word 0++R 0=P++[z,a,16,9,0,1,1,4]) :
    z≤18 ∧ exitCarry P 1≤1 ∧
      ∃ P1 w, word 1++R 1=P1++[w,7,6,10,1,2,5] ∧
        ((a=0 ∧ w=z%10+(z+exitCarry P 1)/10) ∨
         (a=9 ∧ w=(z+1)%10 ∧ (z+exitCarry P 1)/10=1)) := by
  have hshort : word 0++R 0=(P++[z])++[a,16,9,0,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hcorr := EightBulkSixteenCorridor.returning_full_sixteen_corridor
    k R hk h (P++[z]) a hshort
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[z,a,16,9,0,1,1,4] at hroot
  have hz : z≤18 := hW.source_bounded 0 (by decide) z (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro x hx
    apply hW.source_bounded 0 (by decide) x
    rw [hroot]
    exact List.mem_append_left [z,a,16,9,0,1,1,4] hx)
  have hq9 : a=9 → (z+c0)/10=1 := by
    intro ha9
    have hc9 := hcorr.2.1 ha9
    rw [exit_append] at hc9
    simpa only [exitCarry,c0,C] using hc9
  let w := if a=0 then z%10+(z+c0)/10 else (z+1)%10
  have hf : evenTail [z,a,16,9,0,1,1,4] c0 1 0=
      [w,7,6,10,1,2,5,5] := by
    rcases hcorr.1 with ha0|ha9
    · have hw : w=z%10+(z+c0)/10 := by simp [w,ha0]
      simpa only [ha0,hw] using first_zero z c0 hz hc0
    · have hw : w=(z+1)%10 := by simp [w,ha9]
      simpa only [ha9,hw] using first_nine z c0 (hq9 ha9)
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [a,16,9,0,1,1,4] z (C 0) 1 0 9
  have h1 : X 1=P1++[w,7,6,10,1,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [z,a,16,9,0,1,1,4] c0 1 0=X 1++[5] at he
    rw [hf] at he
    have hh : (P1++[w,7,6,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  refine ⟨hz,hc0,P1,w,h1,?_⟩
  rcases hcorr.1 with ha0|ha9
  · exact Or.inl ⟨ha0,by simp [w,ha0,c0,C]⟩
  · exact Or.inr ⟨ha9,by simp [w,ha9],hq9 ha9⟩

/-- The earlier root predecessor alphabets are unchanged. -/
theorem returning_full_sixteen_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat)
    (hroot : word 0++R 0=P++[z,a,16,9,0,1,1,4]) :
    (a=0 ∧ z∈[2,6,9,11,15,18]) ∨ (a=9 ∧ z∈[11,15,18]) := by
  obtain ⟨hz,hc0,P1,w,h1,hform⟩ := root_image k R hk h P z a hroot
  have hphase := phase_one_seven_predecessor_options k R hk h P1 w h1
  have hwopts : w=2 ∨ w=6 ∨ w=9 := by
    rcases hphase with h2|h6|h9
    · exact Or.inl h2.1
    · exact Or.inr (Or.inl h6.1)
    · exact Or.inr (Or.inr h9.1)
  rcases hform with ⟨ha0,hw⟩|⟨ha9,hw,hq⟩
  · exact Or.inl ⟨ha0,inverse_zero z (exitCarry P 1) hz hc0
      (by simpa only [hw] using hwopts)⟩
  · exact Or.inr ⟨ha9,inverse_nine z (exitCarry P 1) hz hc0 hq
      (by simpa only [hw] using hwopts)⟩

/-- The complete actual first five edges force two nines before phase5[16,11,6],
with the exit of exactly the displayed prefix equal to zero. -/
theorem returning_full_sixteen_second_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat)
    (hroot : word 0++R 0=P++[z,a,16,9,0,1,1,4]) :
    ∃ P5, word 5++R 5=P5++[9,9,16,11,6] ∧ exitCarry P5 0=0 := by
  obtain ⟨_,_,P1,w,h1,_⟩ := root_image k R hk h P z a hroot
  exact (phase_one_seven_corridor k R hk h P1 w h1).2

/-- Free-cap form; the original bulk is retained in the unspecified prefix. -/
theorem returning_cap_sixteen_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat) (hroot : R 0=P++[z,a,16,9,0,1,1,4]) :
    (a=0 ∧ z∈[2,6,9,11,15,18]) ∨ (a=9 ∧ z∈[11,15,18]) := by
  apply returning_full_sixteen_predecessor_options k R hk h (word 0++P) z a
  simp only [hroot,List.append_assoc]

#print axioms phase_one_seven_corridor
#print axioms returning_full_sixteen_second_corridor
#print axioms phase_one_seven_predecessor_options
#print axioms returning_full_sixteen_predecessor_options
#print axioms returning_cap_sixteen_predecessor_options
end NeutralNineCap.EightBulkSixteenPredecessors
