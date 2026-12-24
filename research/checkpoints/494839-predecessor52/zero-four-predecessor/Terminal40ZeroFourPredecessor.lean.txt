import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Necessary SAME39 profiles for the two residual head9 actual40 prefixes.
Six helpers are exact credited copies from Terminal40ZeroSevenHistory a94ced4a,
originally from Terminal40ZeroThird86137f3f.
SOURCE ONLY: compilation, canonical replay and axiom audit remain pending. -/
namespace W20ScalarT240.Terminal40ZeroFourPredecessor
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000


private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem coordinates39 (a z c : Nat) (dst : List Nat)
    (he : partialEdgeB 39 [10,a,z] dst c=true) :
    dst.getD 1 0=(a+1)%10+(a+(z+c)/10)%10 ∧
      dst.getD 2 0=(z+(a+1)/10)%10+(z+c)%10 := by
  have h := stationary_output 39 [10,a,z] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl⟩

private theorem phase39_zero_second (a z c : Nat) (dst : List Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 39 [10,a,z] dst c=true)
    (hzero : dst.getD 1 0=0) :
    a=9 ∧ (z+c)/10=1 ∧
      dst.getD 2 0=(z+1)%10+(z+c)%10 := by
  obtain ⟨e1,e2⟩ := coordinates39 a z c dst he
  have hin : (z+c)/10≤1 := by omega
  rw [hzero] at e1
  have hmod : (a+1)%10=0 := by omega
  have ha9 : a=9 := by omega
  rw [ha9] at e1 e2
  have hhigh : (z+c)/10=1 := by omega
  exact ⟨ha9,hhigh,by simpa only [] using e2⟩
private theorem phase39_third_four (z c : Nat)
    (hz : z≤18) (hc : c≤1) (hcarry : (z+c)/10=1)
    (hout : 4=(z+1)%10+(z+c)%10) :
    z=11 ∧ c=1 := by
  have hz9 : 9≤z := by omega
  by_cases heq : z=9
  · have hc1 : c=1 := by omega
    rw [heq,hc1] at hout
    have impossible : (4 : Nat)=0 := by simpa only [] using hout
    omega
  · have hz10 : 10≤z := by omega
    have hq : z/10=1 := by omega
    have hq1 : (z+1)/10=1 := by omega
    have bits : c=0 ∨ c=1 := by omega
    rcases bits with hc0 | hc1
    · rw [hc0] at hout
      simp only [Nat.add_zero] at hout
      omega
    · exact ⟨by omega,hc1⟩

private theorem phase39_fourth_three (x c : Nat)
    (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 39 [10,9,11,x] [2,0,4,3] c=true) :
    x=11 ∧ c=0 := by
  have out := stationary_output 39 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 2+(11+(x+c)/10)%10=4 at e2
  change (x+1)%10+(x+c)%10=3 at e3
  have hbit : (x+c)/10≤1 := by omega
  have hq : (x+c)/10=1 := by
    have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
    rcases bits with hz | ho
    · simp [hz] at e2
    · exact ho
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with hc0 | hc1
  · rw [hc0] at e3 hq
    simp only [Nat.add_zero] at e3 hq
    have hq1 : (x+1)/10=1 := by omega
    exact ⟨by omega,hc0⟩
  · rw [hc1] at e3
    omega


private theorem phase39_fifth_nine (y c : Nat)
    (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 39 [10,9,11,11,y] [2,0,4,3,9] c=true) :
    (y=4 ∨ y=9) ∧ c=0 := by
  have out := stationary_output 39 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 2+(11+(y+c)/10)%10=3 at e3
  change (y+1)%10+(y+c)%10=9 at e4
  have hbit : (y+c)/10≤1 := by omega
  have hq : (y+c)/10=0 := by
    have bits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases bits with hz | ho
    · exact hz
    · simp [ho] at e3
  have hsmall : y+c<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at e4
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with hc0 | hc1
  · rw [hc0] at e4
    simp only [Nat.add_zero] at e4
    by_cases hy9 : y=9
    · exact ⟨Or.inr hy9,hc0⟩
    · have hy1 : y+1<10 := by omega
      rw [Nat.mod_eq_of_lt hy1] at e4
      exact ⟨Or.inl (by omega),hc0⟩
  · have hy1 : y+1<10 := by omega
    rw [hc1,Nat.mod_eq_of_lt hy1] at e4
    omega

private theorem phase39_last_two_profile (y z c f : Nat)
    (hy : y=4 ∨ y=9) (hz : z≤18) (hc : c≤1)
    (hf : f=13 ∨ f=17)
    (he : partialEdgeB 39 [10,9,11,11,y,z] [2,0,4,3,9,f] c=true) :
    (f=13 ∧ y=4 ∧ z=6 ∧ c=1) ∨
    (f=13 ∧ y=9 ∧ z=6 ∧ c=0) ∨
    (f=17 ∧ y=4 ∧ z=8 ∧ c=1) ∨
    (f=17 ∧ y=9 ∧ z=8 ∧ c=0) := by
  have out := stationary_output 39 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change (y+1)%10+(y+(z+c)/10)%10=9 at e4
  change (z+(y+1)/10)%10+(z+c)%10=f at e5
  have hbit : (z+c)/10≤1 := by omega
  have hq : (z+c)/10=0 := by
    have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with hz0 | hz1
    · exact hz0
    · rcases hy with hy | hy <;> simp [hy,hz1] at e4
  have hsmall : z+c<10 := by omega
  have hzsmall : z<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at e5
  rcases hy with hy4 | hy9
  · rw [hy4] at e5
    change z%10+(z+c)=f at e5
    rw [Nat.mod_eq_of_lt hzsmall] at e5
    rcases hf with hf13 | hf17
    · exact Or.inl ⟨hf13,hy4,by omega,by omega⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hf17,hy4,by omega,by omega⟩))
  · rw [hy9] at e5
    change (z+1)%10+(z+c)=f at e5
    have hz1 : z+1<10 := by
      by_cases h9 : z=9
      · have hc0 : c=0 := by omega
        rw [h9,hc0] at e5
        have hf9 : f=9 := by simpa only [] using e5.symm
        rcases hf with hf13 | hf17 <;> omega
      · omega
    rw [Nat.mod_eq_of_lt hz1] at e5
    rcases hf with hf13 | hf17
    · exact Or.inr (Or.inl ⟨hf13,hy9,by omega,by omega⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hf17,hy9,by omega,by omega⟩))


/-- Four necessary SAME39 profiles for the two residual actual40 prefixes. -/
theorem caps_phase40_zero_four_six_predecessor
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (f : Nat) (hf : f=13 ∨ f=17)
    (h40 : (rows.getD (b+40) []).take 6=[2,0,4,3,9,f]) :
    highCarry (b+39) (rows.getD (b+39) []) 3=1 ∧
    highCarry (b+39) (rows.getD (b+39) []) 4=0 ∧
    highCarry (b+39) (rows.getD (b+39) []) 5=0 ∧
    ((f=13 ∧ (rows.getD (b+39) []).take 6=[10,9,11,11,4,6] ∧
        highCarry (b+39) (rows.getD (b+39) []) 6=1) ∨
     (f=13 ∧ (rows.getD (b+39) []).take 6=[10,9,11,11,9,6] ∧
        highCarry (b+39) (rows.getD (b+39) []) 6=0) ∨
     (f=17 ∧ (rows.getD (b+39) []).take 6=[10,9,11,11,4,8] ∧
        highCarry (b+39) (rows.getD (b+39) []) 6=1) ∨
     (f=17 ∧ (rows.getD (b+39) []).take 6=[10,9,11,11,9,8] ∧
        highCarry (b+39) (rows.getD (b+39) []) 6=0)) := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (k : Nat) := highCarry (b+39) (Q 39) k
  let a := (Q 39).getD 1 0
  let z := (Q 39).getD 2 0
  let x := (Q 39).getD 3 0
  let y := (Q 39).getD 4 0
  let v := (Q 39).getD 5 0
  change (Q 40).take 6=[2,0,4,3,9,f] at h40
  have hw6 := caps_width_six width rows hc
  have hlen : (Q 39).length=width :=
    (caps_head_data width rows hc (b+39) (by omega)).source_length
  have head39 := caps_head_eq_bulk_outside_exceptions width rows hc (b+39)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk39 : (leftRow (b+39)).getD (cut (b+39)%20) 0=10 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head39
  rw [bulk39] at head39
  change (Q 39).getD 0 0=10 at head39
  have p39three : (Q 39).take 3=[10,a,z] := by
    have h := three_prefix (Q 39) (by omega)
    change (Q 39).take 3=[(Q 39).getD 0 0,a,z] at h
    rw [head39] at h
    exact h

  have p40three : (Q 40).take 3=[2,0,4] := by
    have h := congrArg (fun P : List Nat => P.take 3) h40
    simpa only [List.take_take] using h
  have p40four : (Q 40).take 4=[2,0,4,3] := by
    have h := congrArg (fun P : List Nat => P.take 4) h40
    simpa only [List.take_take] using h
  have p40five : (Q 40).take 5=[2,0,4,3,9] := by
    have h := congrArg (fun P : List Nat => P.take 5) h40
    simpa only [List.take_take] using h

  have edge3 := caps_window_partial_edge width rows hc b hb
    39 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 39 ((Q 39).take 3) ((Q 40).take 3) (c 3)=true at edge3
  rw [p39three,p40three] at edge3
  have g3 := partial_bounds 39 _ _ _ edge3
  obtain ⟨ha9,hnear,e3⟩ := phase39_zero_second a z (c 3) [2,0,4]
    (g3.1 _ (by simp)) (g3.1 _ (by simp)) g3.2 edge3 (by decide)
  change 4=(z+1)%10+(z+c 3)%10 at e3
  obtain ⟨hz11,hcarry3⟩ := phase39_third_four z (c 3)
    (g3.1 _ (by simp)) g3.2 hnear e3
  have p39three' : (Q 39).take 3=[10,9,11] := by
    simpa only [ha9,hz11] using p39three
  have p39four : (Q 39).take 4=[10,9,11,x] := by
    rw [take_succ_getD (Q 39) 3 (by omega),p39three'] <;> rfl
  have edge4 := caps_window_partial_edge width rows hc b hb
    39 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 39 ((Q 39).take 4) ((Q 40).take 4) (c 4)=true at edge4
  rw [p39four,p40four] at edge4
  have g4 := partial_bounds 39 _ _ _ edge4
  obtain ⟨hx11,hcarry4⟩ := phase39_fourth_three x (c 4)
    (g4.1 _ (by simp)) g4.2 edge4
  have p39four' : (Q 39).take 4=[10,9,11,11] := by
    simpa only [hx11] using p39four
  have p39five : (Q 39).take 5=[10,9,11,11,y] := by
    rw [take_succ_getD (Q 39) 4 (by omega),p39four'] <;> rfl
  have edge5 := caps_window_partial_edge width rows hc b hb
    39 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 39 ((Q 39).take 5) ((Q 40).take 5) (c 5)=true at edge5
  rw [p39five,p40five] at edge5
  have g5 := partial_bounds 39 _ _ _ edge5
  obtain ⟨hy,hcarry5⟩ := phase39_fifth_nine y (c 5)
    (g5.1 _ (by simp)) g5.2 edge5

  have p39six : (Q 39).take 6=[10,9,11,11,y,v] := by
    rw [take_succ_getD (Q 39) 5 (by omega),p39five] <;> rfl
  have edge6 := caps_window_partial_edge width rows hc b hb
    39 (by decide) 6 (by decide) hw6
  change partialEdgeB 39 ((Q 39).take 6) ((Q 40).take 6) (c 6)=true at edge6
  rw [p39six,h40] at edge6
  have g6 := partial_bounds 39 _ _ _ edge6
  have result := phase39_last_two_profile y v (c 6) f hy
    (g6.1 _ (by simp)) g6.2 hf edge6
  refine ⟨hcarry3,hcarry4,hcarry5,?_⟩
  rcases result with ⟨hf13,hy4,hv6,hc1⟩ | ⟨hf13,hy9,hv6,hc0⟩ |
      ⟨hf17,hy4,hv8,hc1⟩ | ⟨hf17,hy9,hv8,hc0⟩
  · refine Or.inl ⟨hf13,?_,hc1⟩
    simpa only [hy4,hv6] using p39six
  · refine Or.inr (Or.inl ⟨hf13,?_,hc0⟩)
    simpa only [hy9,hv6] using p39six
  · refine Or.inr (Or.inr (Or.inl ⟨hf17,?_,hc1⟩))
    simpa only [hy4,hv8] using p39six
  · refine Or.inr (Or.inr (Or.inr ⟨hf17,?_,hc0⟩))
    simpa only [hy9,hv8] using p39six

#print axioms caps_phase40_zero_four_six_predecessor
end W20ScalarT240.Terminal40ZeroFourPredecessor
