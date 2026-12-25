import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal14SecondLowerBound

namespace W20ScalarT240.Terminal16ElevenFiveTwelveTailCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j < Q.length) :
    Q.getD j 0 = Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j < Q.length) :
    highCarry t Q j = (Q.getD j 0 + highCarry t Q (j + 1)) / 10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj, List.reverse_cons, norm_append_eq,
    getD_at Q j hj]
  rfl

private theorem phase15_eleven_five_ten_inverse (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=11)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=5)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=10) :
    p=15 ∧ q=12 ∧ r=4 ∧ c=1 := by
  have hrc : (r+c)/10≤1 := by omega
  have hqc : (q+(r+c)/10)/10≤1 := by omega
  have hpc : (p+(q+(r+c)/10)/10)/10≤1 := by omega
  have hone : (p+(q+(r+c)/10)/10)/10=1 := by omega
  have pvalue : p=15 := by omega
  subst p
  have hqc_one : (q+(r+c)/10)/10=1 := by omega
  change (q+1)%10+(q+(r+c)/10)%10=5 at hthird
  have hqlarge : 10≤q := by
    by_cases hq9 : q=9
    · subst q
      omega
    · omega
  have hqlow : (q+1)%10=q-9 := by omega
  have hqhigh : (q+(r+c)/10)%10=q+(r+c)/10-10 := by omega
  rw [hqlow,hqhigh] at hthird
  have qvalue : q=12 := by omega
  have hrc_zero : (r+c)/10=0 := by omega
  subst q
  change (r+1)%10+(r+c)%10=10 at hfourth
  have hsmall : r+c<10 := by omega
  have hlow : r+1<10 := by
    by_cases hr9 : r=9
    · subst r
      omega
    · omega
  rw [Nat.mod_eq_of_lt hlow,Nat.mod_eq_of_lt hsmall] at hfourth
  exact ⟨rfl,rfl,by omega,by omega⟩

private theorem phase14_twelve_domain (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (hout : (q+1)%10+(16+(q+c)/10)%10=12) : q=5 ∨ q=14 := by
  have hbit : (q+c)/10≤1 := by omega
  have hmod : (16+(q+c)/10)%10=6+(q+c)/10 := by omega
  rw [hmod] at hout
  have carry_cases : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases carry_cases with hzero | hone
  · rw [hzero] at hout
    omega
  · rw [hone] at hout
    omega

private theorem phase14_four_inverse (q r c : Nat)
    (hq : q=5 ∨ q=14) (hr : r≤18) (hc : c≤1)
    (hout : (r+(q+1)/10)%10+(q+(r+c)/10)%10=4) :
    q=14 ∧ r=9 ∧ c=0 := by
  have hbit : (r+c)/10≤1 := by omega
  rcases hq with rfl | rfl
  · change r%10+(5+(r+c)/10)%10=4 at hout
    have hmod : (5+(r+c)/10)%10=5+(r+c)/10 := by omega
    rw [hmod] at hout
    omega
  · change (r+1)%10+(14+(r+c)/10)%10=4 at hout
    have hmod : (14+(r+c)/10)%10=4+(r+c)/10 := by omega
    rw [hmod] at hout
    have hzero : (r+c)/10=0 := by omega
    omega

private theorem phase14_seventeen_to_fifteen (p c : Nat)
    (hp : p≤18) (hc : c≤1)
    (hout : (p+1)%10+(17+(p+c)/10)%10=15) : p=7 ∨ p=16 := by
  have bits : (p+c)/10=0 ∨ (p+c)/10=1 := by omega
  rcases bits with bit | bit
  · rw [bit] at hout
    change (p+1)%10+7=15 at hout
    exact Or.inl (by omega)
  · rw [bit] at hout
    change (p+1)%10+8=15 at hout
    exact Or.inr (by omega)

private theorem phase15_zero_one_twelve (s c : Nat)
    (hs : s≤18) (hc : c≤1) (hcarry : (s+c)/10=1)
    (hout : s%10+(s+c)%10=12) : s=16 ∧ c=0 := by
  by_cases h9 : s=9
  · subst s
    omega
  · have hlarge : 10≤s := by omega
    have hlow : s%10=s-10 := by omega
    have hhigh : (s+c)%10=s+c-10 := by omega
    rw [hlow,hhigh] at hout
    exact ⟨by omega,by omega⟩

private theorem phase15_one_zero_three_twelve (s c u : Nat)
    (hs : s≤18) (hc : c≤1) (hu : u=3 ∨ u=12)
    (hcarry : (s+c)/10=0)
    (hout : (s+1)%10+(s+c)%10=u) :
    (u=3 ∧ s=1 ∧ c=0) ∨ (u=12 ∧ s=5 ∧ c=1) := by
  have hsmall : s+c<10 := by omega
  have hs_small : s<10 := by omega
  by_cases h9 : s=9
  · subst s
    rcases hu with rfl | rfl <;> omega
  · have hlow : s+1<10 := by omega
    rw [Nat.mod_eq_of_lt hlow,Nat.mod_eq_of_lt hsmall] at hout
    rcases hu with rfl | rfl
    · exact Or.inl ⟨rfl,by omega,by omega⟩
    · exact Or.inr ⟨rfl,by omega,by omega⟩

private theorem phase14_sixteen_after_nine (s c : Nat)
    (hs : s≤18) (hc : c≤1) (hcarry : (s+c)/10=0)
    (hout : (s+1)%10+9=16) : s=6 := by
  omega

private theorem phase14_sixth_ge_six (s c z : Nat)
    (hs : s≤18) (hc : c≤1)
    (hout : s%10+(6+(s+c)/10)%10=z) : 6≤z := by
  have hbit : (s+c)/10≤1 := by omega
  have hmod : (6+(s+c)/10)%10=6+(s+c)/10 := by omega
  rw [hmod] at hout
  omega

/-- The original15 edge restricts its sixth coefficient to1 or5, whereas
the SAME original14 edge forces that coefficient to be at least6. -/
theorem caps_phase16_eleven_five_twelve_tail_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (u : Nat) (hu : u=3 ∨ u=12)
    (h16 : (rows.getD (b+16) []).take 6=[17,11,5,10,12,u]) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 16).take 6=[17,11,5,10,12,u] at h16
  have hlen (s : Nat) (hs : s≤16) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hw6 : 6≤width := by
    have h := congrArg List.length h16
    simp only [List.length_take,hlen 16 (by decide),List.length_cons,List.length_nil] at h
    omega
  have append (s : Nat) (hs : s≤16) (k : Nat) (hk : k<6) :
      (Q s).take (k+1)=(Q s).take k++[a s k] := by
    exact take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have step (s : Nat) (hs : s≤16) (j : Nat) (hj : j<6) :
      c s j=(a s j+c s (j+1))/10 := by
    exact high_carry_step (b+s) (Q s) j (by have := hlen s hs; omega)
  have bulk : (leftRow (b+14)).getD (cut (b+14)%20) 0=17 ∧
      (leftRow (b+15)).getD (cut (b+15)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head14 : a 14 0=17 :=
    (caps_head_bulk_except45 width rows hc (b+14) (by omega) (by omega)).trans bulk.1
  have head15 : a 15 0=8 :=
    (caps_head_bulk_except45 width rows hc (b+15) (by omega) (by omega)).trans bulk.2
  have p16_4 : (Q 16).take 4=[17,11,5,10] := by
    have h := congrArg (fun P : List Nat => P.take 4) h16
    simpa only [List.take_take] using h
  have p16_5 : (Q 16).take 5=[17,11,5,10,12] := by
    have h := congrArg (fun P : List Nat => P.take 5) h16
    simpa only [List.take_take] using h
  have p15_4 : (Q 15).take 4=[8,a 15 1,a 15 2,a 15 3] := by
    rw [append 15 (by decide) 3 (by decide),append 15 (by decide) 2 (by decide),
      append 15 (by decide) 1 (by decide),append 15 (by decide) 0 (by decide)]
    change [a 15 0,a 15 1,a 15 2,a 15 3]=[8,a 15 1,a 15 2,a 15 3]
    rw [head15]
  have e15_4 := caps_window_partial_edge width rows hc b hb
    15 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 15 ((Q 15).take 4) ((Q 16).take 4) (c 15 4)=true at e15_4
  rw [p15_4,p16_4] at e15_4
  have g15_4 := partial_bounds _ _ _ _ e15_4
  have out15_4 := stationary_output 15 _ _ _ (by decide) e15_4
  have e1 := congrArg (fun P : List Nat => P.getD 0 0) out15_4
  have e2 := congrArg (fun P : List Nat => P.getD 1 0) out15_4
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) out15_4
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) out15_4
  change 8+(8+(a 15 1+(a 15 2+(a 15 3+c 15 4)/10)/10)/10)%10=17 at e1
  change (a 15 1)%10+(a 15 1+(a 15 2+(a 15 3+c 15 4)/10)/10)%10=11 at e2
  change (a 15 2+(a 15 1)/10)%10+(a 15 2+(a 15 3+c 15 4)/10)%10=5 at e3
  change (a 15 3+(a 15 2+(a 15 1)/10)/10)%10+(a 15 3+c 15 4)%10=10 at e4
  have pair4 := phase15_eleven_five_ten_inverse _ _ _ _
    (g15_4.1 _ (by simp)) (g15_4.1 _ (by simp)) (g15_4.1 _ (by simp)) g15_4.2 e1 e2 e3 e4
  have known15_4 : (Q 15).take 4=[8,15,12,4] := by
    rw [p15_4,pair4.1,pair4.2.1,pair4.2.2.1]
  have p15_5 : (Q 15).take 5=[8,15,12,4,a 15 4] := by
    rw [append 15 (by decide) 4 (by decide),known15_4]
    rfl
  have e15_5 := caps_window_partial_edge width rows hc b hb
    15 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 15 ((Q 15).take 5) ((Q 16).take 5) (c 15 5)=true at e15_5
  rw [p15_5,p16_5] at e15_5
  have g15_5 := partial_bounds _ _ _ _ e15_5
  have out15_5 := stationary_output 15 _ _ _ (by decide) e15_5
  have e5 := congrArg (fun P : List Nat => P.getD 4 0) out15_5
  change (a 15 4)%10+(a 15 4+c 15 5)%10=12 at e5
  have in5 : (a 15 4+c 15 5)/10=1 := by
    have h := step 15 (by decide) 4 (by decide)
    rw [pair4.2.2.2] at h
    exact h.symm
  have pair5 := phase15_zero_one_twelve _ _ (g15_5.1 _ (by simp)) g15_5.2 in5 e5
  have known15_5 : (Q 15).take 5=[8,15,12,4,16] := by
    rw [p15_5,pair5.1]
  have p15_6 : (Q 15).take 6=[8,15,12,4,16,a 15 5] := by
    rw [append 15 (by decide) 5 (by decide),known15_5]
    rfl
  have e15_6 := caps_window_partial_edge width rows hc b hb
    15 (by decide) 6 (by decide) hw6
  change partialEdgeB 15 ((Q 15).take 6) ((Q 16).take 6) (c 15 6)=true at e15_6
  rw [p15_6,h16] at e15_6
  have g15_6 := partial_bounds _ _ _ _ e15_6
  have out15_6 := stationary_output 15 _ _ _ (by decide) e15_6
  have e6 := congrArg (fun P : List Nat => P.getD 5 0) out15_6
  change (a 15 5+1)%10+(a 15 5+c 15 6)%10=u at e6
  have in6 : (a 15 5+c 15 6)/10=0 := by
    have h := step 15 (by decide) 5 (by decide)
    rw [pair5.2] at h
    exact h.symm
  have pair6 := phase15_one_zero_three_twelve _ _ _
    (g15_6.1 _ (by simp)) g15_6.2 hu in6 e6
  have lower14 : 8≤a 14 1 :=
    Terminal14SecondLowerBound.caps_phase14_second_ge_eight width rows hc b hb
  have p14_5 : (Q 14).take 5=[17,a 14 1,a 14 2,a 14 3,a 14 4] := by
    rw [append 14 (by decide) 4 (by decide),append 14 (by decide) 3 (by decide),
      append 14 (by decide) 2 (by decide),append 14 (by decide) 1 (by decide),
      append 14 (by decide) 0 (by decide)]
    change [a 14 0,a 14 1,a 14 2,a 14 3,a 14 4]=[17,a 14 1,a 14 2,a 14 3,a 14 4]
    rw [head14]
  have e14_5 := caps_window_partial_edge width rows hc b hb
    14 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 14 ((Q 14).take 5) ((Q 15).take 5) (c 14 5)=true at e14_5
  rw [p14_5,known15_5] at e14_5
  have g14_5 := partial_bounds _ _ _ _ e14_5
  have b1 : a 14 1≤18 := g14_5.1 _ (by simp)
  have b2 : a 14 2≤18 := g14_5.1 _ (by simp)
  have b3 : a 14 3≤18 := g14_5.1 _ (by simp)
  have b4 : a 14 4≤18 := g14_5.1 _ (by simp)
  have bc5 : c 14 5≤1 := g14_5.2
  have bh4 : (a 14 4+c 14 5)/10≤1 := by omega
  have bh3 : (a 14 3+(a 14 4+c 14 5)/10)/10≤1 := by omega
  have bh2 : (a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)/10≤1 := by omega
  have out14_5 := stationary_output 14 _ _ _ (by decide) e14_5
  have f2 := congrArg (fun P : List Nat => P.getD 1 0) out14_5
  have f3 := congrArg (fun P : List Nat => P.getD 2 0) out14_5
  have f4 := congrArg (fun P : List Nat => P.getD 3 0) out14_5
  have f5 := congrArg (fun P : List Nat => P.getD 4 0) out14_5
  change (a 14 1+1)%10+(17+(a 14 1+(a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)/10)/10)%10=15 at f2
  change (a 14 2+(a 14 1+1)/10)%10+(a 14 1+(a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)/10)%10=12 at f3
  change (a 14 3+(a 14 2+(a 14 1+1)/10)/10)%10+(a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)%10=4 at f4
  change (a 14 4+(a 14 3+(a 14 2+(a 14 1+1)/10)/10)/10)%10+(a 14 3+(a 14 4+c 14 5)/10)%10=16 at f5
  have dom14_2 := phase14_seventeen_to_fifteen _ _ b1 bh2 f2
  have value14_2 : a 14 1=16 := by
    rcases dom14_2 with h | h
    · rw [h] at lower14
      exact False.elim ((by decide : ¬ 8≤7) lower14)
    · exact h
  rw [value14_2] at f3
  change (a 14 2+1)%10+(16+(a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)/10)%10=12 at f3
  have dom14_3 := phase14_twelve_domain _ _ b2 bh3 f3
  rw [value14_2] at f4
  change (a 14 3+(a 14 2+1)/10)%10+(a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)%10=4 at f4
  have pair14_4 := phase14_four_inverse _ _ _ dom14_3 b3 bh4 f4
  have high14_4 : c 14 4=0 :=
    (step 14 (by decide) 4 (by decide)).trans pair14_4.2.2
  rw [value14_2,pair14_4.1,pair14_4.2.1,pair14_4.2.2] at f5
  change (a 14 4+1)%10+9=16 at f5
  have value14_5 := phase14_sixteen_after_nine _ _ b4 bc5 pair14_4.2.2 f5
  have known14_5 : (Q 14).take 5=[17,16,14,9,6] := by
    rw [p14_5,value14_2,pair14_4.1,pair14_4.2.1,value14_5]
  have p14_6 : (Q 14).take 6=[17,16,14,9,6,a 14 5] := by
    rw [append 14 (by decide) 5 (by decide),known14_5]
    rfl
  have e14_6 := caps_window_partial_edge width rows hc b hb
    14 (by decide) 6 (by decide) hw6
  change partialEdgeB 14 ((Q 14).take 6) ((Q 15).take 6) (c 14 6)=true at e14_6
  rw [p14_6,p15_6] at e14_6
  have g14_6 := partial_bounds _ _ _ _ e14_6
  have out14_6 := stationary_output 14 _ _ _ (by decide) e14_6
  have f6 := congrArg (fun P : List Nat => P.getD 5 0) out14_6
  change (a 14 5)%10+(6+(a 14 5+c 14 6)/10)%10=a 15 5 at f6
  have lower15_6 := phase14_sixth_ge_six _ _ _ (g14_6.1 _ (by simp)) g14_6.2 f6
  rcases pair6 with ⟨_,hsmall,_⟩ | ⟨_,hsmall,_⟩
  · rw [hsmall] at lower15_6
    exact (by decide : ¬ 6≤1) lower15_6
  · rw [hsmall] at lower15_6
    exact (by decide : ¬ 6≤5) lower15_6

#print axioms caps_phase16_eleven_five_twelve_tail_impossible

end W20ScalarT240.Terminal16ElevenFiveTwelveTailCut
