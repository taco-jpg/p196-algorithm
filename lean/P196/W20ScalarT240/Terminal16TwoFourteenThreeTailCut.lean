import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail

namespace W20ScalarT240.Terminal16TwoFourteenThreeTailCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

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

private theorem phase14_seventeen_to_eleven (p k : Nat)
    (hp : p≤18) (hk : k≤1)
    (he : (p+1)%10+(17+(p+k)/10)%10=11) : p=3 ∨ p=12 := by
  have bits : (p+k)/10=0 ∨ (p+k)/10=1 := by omega
  rcases bits with bit | bit
  · rw [bit] at he
    change (p+1)%10+7=11 at he
    exact Or.inl (by omega)
  · rw [bit] at he
    change (p+1)%10+8=11 at he
    exact Or.inr (by omega)

private theorem phase15_two_fourteen_one_inverse (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=2)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=14)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=1) :
    p=11 ∧ q=6 ∧ r=10 ∧ c=1 := by
  have hrc : (r+c)/10≤1 := by omega
  have hqc : (q+(r+c)/10)/10≤1 := by omega
  have hpc : (p+(q+(r+c)/10)/10)/10≤1 := by omega
  have hone : (p+(q+(r+c)/10)/10)/10=1 := by omega
  have pvalue : p=11 := by omega
  subst p
  have hzero : (q+(r+c)/10)/10=0 := by omega
  have hsmall : q+(r+c)/10<10 := by omega
  change (q+1)%10+(q+(r+c)/10)%10=14 at hthird
  have hlow : q+1<10 := by
    by_cases hq9 : q=9
    · subst q
      omega
    · omega
  rw [Nat.mod_eq_of_lt hlow,Nat.mod_eq_of_lt hsmall] at hthird
  have qvalue : q=6 := by omega
  have hrc_one : (r+c)/10=1 := by omega
  subst q
  change r%10+(r+c)%10=1 at hfourth
  have hrlarge : 10≤r := by
    by_cases hr9 : r=9
    · subst r
      omega
    · omega
  have hrmod : r%10=r-10 := by omega
  have hrcmod : (r+c)%10=r+c-10 := by omega
  rw [hrmod,hrcmod] at hfourth
  exact ⟨rfl,rfl,by omega,by omega⟩

private theorem phase15_one_one_three (s c : Nat)
    (hs : s≤18) (hc : c≤1) (hcarry : (s+c)/10=1)
    (hout : (s+1)%10+(s+c)%10=3) : s=11 ∧ c=0 := by
  by_cases h9 : s=9
  · subst s
    omega
  · have hlarge : 10≤s := by omega
    have hlow : (s+1)%10=s-9 := by omega
    have hhigh : (s+c)%10=s+c-10 := by omega
    rw [hlow,hhigh] at hout
    omega

private theorem phase15_one_zero_three_twelve (s c z : Nat)
    (hs : s≤18) (hc : c≤1) (hz : z=3 ∨ z=12)
    (hcarry : (s+c)/10=0)
    (hout : (s+1)%10+(s+c)%10=z) :
    (z=3 ∧ s=1 ∧ c=0) ∨ (z=12 ∧ s=5 ∧ c=1) := by
  have hsmall : s+c<10 := by omega
  by_cases h9 : s=9
  · subst s
    rcases hz with rfl | rfl <;> omega
  · have hlow : s+1<10 := by omega
    rw [Nat.mod_eq_of_lt hlow,Nat.mod_eq_of_lt hsmall] at hout
    rcases hz with rfl | rfl <;> omega

private theorem phase15_zero_one_three_twelve (s c z : Nat)
    (hs : s≤18) (hc : c≤1) (hz : z=3 ∨ z=12)
    (hcarry : (s+c)/10=1)
    (hout : s%10+(s+c)%10=z) :
    (s=11 ∧ c=1) ∨ (s=16 ∧ c=0) := by
  by_cases h9 : s=9
  · subst s
    rcases hz with rfl | rfl <;> omega
  · have hlarge : 10≤s := by omega
    have hlow : s%10=s-10 := by omega
    have hhigh : (s+c)%10=s+c-10 := by omega
    rw [hlow,hhigh] at hout
    rcases hz with rfl | rfl <;> omega

private theorem phase14_eleven_six_domain (p q c : Nat)
    (hp : p=3 ∨ p=12) (hq : q≤18) (hc : c≤1)
    (hout : (q+(p+1)/10)%10+(p+(q+c)/10)%10=6) :
    q=3 ∨ q=12 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · change q%10+(3+(q+c)/10)%10=6 at hout
    have hmod : (3+(q+c)/10)%10=3+(q+c)/10 := by omega
    rw [hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases bits with bit | bit <;> rw [bit] at hout <;> omega
  · change (q+1)%10+(12+(q+c)/10)%10=6 at hout
    have hmod : (12+(q+c)/10)%10=2+(q+c)/10 := by omega
    rw [hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases bits with bit | bit <;> rw [bit] at hout <;> omega

private theorem phase14_ten_domain (p q l c : Nat)
    (hp : p=3 ∨ p=12) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=10) :
    q=7 ∨ q=16 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (3+l)/10=0 := by omega
    have hmod : (3+(q+c)/10)%10=3+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases bits with bit | bit <;> rw [bit] at hout <;> omega
  · have hlow : (12+l)/10=1 := by omega
    have hmod : (12+(q+c)/10)%10=2+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases bits with bit | bit <;> rw [bit] at hout <;> omega

private theorem phase14_eleven_domain (p q l c : Nat)
    (hp : p=7 ∨ p=16) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=11) :
    q=4 ∨ q=13 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (7+l)/10=0 := by omega
    have hmod : (7+(q+c)/10)%10=7+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases bits with bit | bit <;> rw [bit] at hout <;> omega
  · have hlow : (16+l)/10=1 := by omega
    have hmod : (16+(q+c)/10)%10=6+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases bits with bit | bit <;> rw [bit] at hout <;> omega

private theorem phase14_small_target_domain (p q l c z : Nat)
    (hp : p=4 ∨ p=13) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hz : z=1 ∨ z=5)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=z) :
    z=5 ∧ (q=1 ∨ q=10) := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (4+l)/10=0 := by omega
    have hmod : (4+(q+c)/10)%10=4+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases hz with rfl | rfl <;> rcases bits with bit | bit <;> rw [bit] at hout <;> omega
  · have hlow : (13+l)/10=1 := by omega
    have hmod : (13+(q+c)/10)%10=3+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases hz with rfl | rfl <;> rcases bits with bit | bit <;> rw [bit] at hout <;> omega

private theorem phase14_last_nine (p q l c z : Nat)
    (hp : p=1 ∨ p=10) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hz : z=11 ∨ z=16)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=z) :
    p=1 ∧ q=9 ∧ c=1 ∧ z=11 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (1+l)/10=0 := by omega
    have hmod : (1+(q+c)/10)%10=1+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases hz with rfl | rfl <;> rcases bits with bit | bit <;> rw [bit] at hout <;> omega
  · have hlow : (10+l)/10=1 := by omega
    have hmod : (10+(q+c)/10)%10=(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have hsmall : (q+1)%10<10 := Nat.mod_lt _ (by decide)
    rcases hz with rfl | rfl <;> omega

private theorem scalar_carry_bound (p c : Nat) (hp : p≤18) (hc : c≤1) :
    (p+c)/10≤1 := by omega

private theorem block_before240 (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤16) : b+s<240 := by omega

private theorem nine_after_one_low_zero (l : Nat) (hl : l≤1) :
    (9+(1+l)/10)/10=0 := by omega

/-- The original16 tail forces a complementary nine on the SAME actual14 edge. -/
theorem caps_phase16_two_fourteen_three_tail_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (u v : Nat)
    (h16 : (rows.getD (b+16) []).take 7=[17,2,14,1,3,u,v])
    (hu : u=3 ∨ u=12) (hv : v=3 ∨ v=12) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 16).take 7=[17,2,14,1,3,u,v] at h16
  have hlen (s : Nat) (hs : s≤16) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (block_before240 b s hb hs)).source_length
  have hw7 : 7≤width := by
    have h := congrArg List.length h16
    simp only [List.length_take,hlen 16 (by decide),List.length_cons,List.length_nil] at h
    change min 7 width=7 at h
    have bound : min 7 width≤width := Nat.min_le_right 7 width
    rw [h] at bound
    exact bound
  have append (s : Nat) (hs : s≤16) (k : Nat) (hk : k<7) :
      (Q s).take (k+1)=(Q s).take k++[a s k] := by
    exact take_succ_getD (Q s) k (by rw [hlen s hs]; exact Nat.lt_of_lt_of_le hk hw7)
  have step (s : Nat) (hs : s≤16) (j : Nat) (hj : j<7) :
      c s j=(a s j+c s (j+1))/10 := by
    exact high_carry_step (b+s) (Q s) j (by rw [hlen s hs]; exact Nat.lt_of_lt_of_le hj hw7)
  have bulk : (leftRow (b+14)).getD (cut (b+14)%20) 0=17 ∧
      (leftRow (b+15)).getD (cut (b+15)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head14 : a 14 0=17 :=
    (caps_head_bulk_except45 width rows hc (b+14)
      (block_before240 b 14 hb (by decide))
      (by rcases hb with rfl | rfl | rfl <;> decide)).trans bulk.1
  have head15 : a 15 0=8 :=
    (caps_head_bulk_except45 width rows hc (b+15)
      (block_before240 b 15 hb (by decide))
      (by rcases hb with rfl | rfl | rfl <;> decide)).trans bulk.2
  have p16_4 : (Q 16).take 4=[17,2,14,1] := by
    have h := congrArg (fun P : List Nat => P.take 4) h16
    simpa only [List.take_take] using h
  have p16_5 : (Q 16).take 5=[17,2,14,1,3] := by
    have h := congrArg (fun P : List Nat => P.take 5) h16
    simpa only [List.take_take] using h
  have p16_6 : (Q 16).take 6=[17,2,14,1,3,u] := by
    have h := congrArg (fun P : List Nat => P.take 6) h16
    simpa only [List.take_take] using h
  have p15_4 : (Q 15).take 4=[8,a 15 1,a 15 2,a 15 3] := by
    rw [append 15 (by decide) 3 (by decide),append 15 (by decide) 2 (by decide),
      append 15 (by decide) 1 (by decide),append 15 (by decide) 0 (by decide)]
    change [a 15 0,a 15 1,a 15 2,a 15 3]=[8,a 15 1,a 15 2,a 15 3]
    rw [head15]
  have e15_4 := caps_window_partial_edge width rows hc b hb
    15 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤7) hw7)
  change partialEdgeB 15 ((Q 15).take 4) ((Q 16).take 4) (c 15 4)=true at e15_4
  rw [p15_4,p16_4] at e15_4
  have g15_4 := partial_bounds _ _ _ _ e15_4
  have out15_4 := stationary_output 15 _ _ _ (by decide) e15_4
  have e1 := congrArg (fun P : List Nat => P.getD 0 0) out15_4
  have e2 := congrArg (fun P : List Nat => P.getD 1 0) out15_4
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) out15_4
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) out15_4
  change 8+(8+(a 15 1+(a 15 2+(a 15 3+c 15 4)/10)/10)/10)%10=17 at e1
  change (a 15 1)%10+(a 15 1+(a 15 2+(a 15 3+c 15 4)/10)/10)%10=2 at e2
  change (a 15 2+(a 15 1)/10)%10+(a 15 2+(a 15 3+c 15 4)/10)%10=14 at e3
  change (a 15 3+(a 15 2+(a 15 1)/10)/10)%10+(a 15 3+c 15 4)%10=1 at e4
  have pair4 := phase15_two_fourteen_one_inverse _ _ _ _
    (g15_4.1 (a 15 1) (by simp)) (g15_4.1 (a 15 2) (by simp))
    (g15_4.1 (a 15 3) (by simp)) g15_4.2 e1 e2 e3 e4
  have known15_4 : (Q 15).take 4=[8,11,6,10] := by
    rw [p15_4,pair4.1,pair4.2.1,pair4.2.2.1]
  have p15_5 : (Q 15).take 5=[8,11,6,10,a 15 4] := by
    rw [append 15 (by decide) 4 (by decide),known15_4]
    rfl
  have e15_5 := caps_window_partial_edge width rows hc b hb
    15 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤7) hw7)
  change partialEdgeB 15 ((Q 15).take 5) ((Q 16).take 5) (c 15 5)=true at e15_5
  rw [p15_5,p16_5] at e15_5
  have g15_5 := partial_bounds _ _ _ _ e15_5
  have out15_5 := stationary_output 15 _ _ _ (by decide) e15_5
  have e5 := congrArg (fun P : List Nat => P.getD 4 0) out15_5
  change (a 15 4+1)%10+(a 15 4+c 15 5)%10=3 at e5
  have in5 : (a 15 4+c 15 5)/10=1 := by
    have h := step 15 (by decide) 4 (by decide)
    rw [pair4.2.2.2] at h
    exact h.symm
  have pair5 := phase15_one_one_three _ _ (g15_5.1 (a 15 4) (by simp)) g15_5.2 in5 e5
  have known15_5 : (Q 15).take 5=[8,11,6,10,11] := by
    rw [p15_5,pair5.1]
  have p15_6 : (Q 15).take 6=[8,11,6,10,11,a 15 5] := by
    rw [append 15 (by decide) 5 (by decide),known15_5]
    rfl
  have e15_6 := caps_window_partial_edge width rows hc b hb
    15 (by decide) 6 (by decide) (Nat.le_trans (by decide : 6≤7) hw7)
  change partialEdgeB 15 ((Q 15).take 6) ((Q 16).take 6) (c 15 6)=true at e15_6
  rw [p15_6,p16_6] at e15_6
  have g15_6 := partial_bounds _ _ _ _ e15_6
  have out15_6 := stationary_output 15 _ _ _ (by decide) e15_6
  have e6 := congrArg (fun P : List Nat => P.getD 5 0) out15_6
  change (a 15 5+1)%10+(a 15 5+c 15 6)%10=u at e6
  have in6 : (a 15 5+c 15 6)/10=0 := by
    have h := step 15 (by decide) 5 (by decide)
    rw [pair5.2] at h
    exact h.symm
  have pair6 := phase15_one_zero_three_twelve _ _ _
    (g15_6.1 (a 15 5) (by simp)) g15_6.2 hu in6 e6
  have domain15_6 : a 15 5=1 ∨ a 15 5=5 := by
    rcases pair6 with ⟨_,h,_⟩ | ⟨_,h,_⟩
    · exact Or.inl h
    · exact Or.inr h
  have p14_6 : (Q 14).take 6=[17,a 14 1,a 14 2,a 14 3,a 14 4,a 14 5] := by
    rw [append 14 (by decide) 5 (by decide),append 14 (by decide) 4 (by decide),
      append 14 (by decide) 3 (by decide),append 14 (by decide) 2 (by decide),
      append 14 (by decide) 1 (by decide),append 14 (by decide) 0 (by decide)]
    change [a 14 0,a 14 1,a 14 2,a 14 3,a 14 4,a 14 5]=
      [17,a 14 1,a 14 2,a 14 3,a 14 4,a 14 5]
    rw [head14]
  have e14_6 := caps_window_partial_edge width rows hc b hb
    14 (by decide) 6 (by decide) (Nat.le_trans (by decide : 6≤7) hw7)
  change partialEdgeB 14 ((Q 14).take 6) ((Q 15).take 6) (c 14 6)=true at e14_6
  rw [p14_6,p15_6] at e14_6
  have g14_6 := partial_bounds _ _ _ _ e14_6
  have b1 : a 14 1≤18 := g14_6.1 (a 14 1) (by simp)
  have b2 : a 14 2≤18 := g14_6.1 (a 14 2) (by simp)
  have b3 : a 14 3≤18 := g14_6.1 (a 14 3) (by simp)
  have b4 : a 14 4≤18 := g14_6.1 (a 14 4) (by simp)
  have b5 : a 14 5≤18 := g14_6.1 (a 14 5) (by simp)
  have bh6 : c 14 6≤1 := g14_6.2
  have bh5 : (a 14 5+c 14 6)/10≤1 := scalar_carry_bound _ _ b5 bh6
  have bh4 : (a 14 4+(a 14 5+c 14 6)/10)/10≤1 := scalar_carry_bound _ _ b4 bh5
  have bh3 : (a 14 3+(a 14 4+(a 14 5+c 14 6)/10)/10)/10≤1 := scalar_carry_bound _ _ b3 bh4
  have bh2 : (a 14 2+(a 14 3+(a 14 4+(a 14 5+c 14 6)/10)/10)/10)/10≤1 := scalar_carry_bound _ _ b2 bh3
  have bl2 : (a 14 1+1)/10≤1 := scalar_carry_bound _ _ b1 (by decide)
  have bl3 : (a 14 2+(a 14 1+1)/10)/10≤1 := scalar_carry_bound _ _ b2 bl2
  have bl4 : (a 14 3+(a 14 2+(a 14 1+1)/10)/10)/10≤1 := scalar_carry_bound _ _ b3 bl3
  have bl5 : (a 14 4+(a 14 3+(a 14 2+(a 14 1+1)/10)/10)/10)/10≤1 := scalar_carry_bound _ _ b4 bl4
  have out14_6 := stationary_output 14 _ _ _ (by decide) e14_6
  have f2 := congrArg (fun P : List Nat => P.getD 1 0) out14_6
  have f3 := congrArg (fun P : List Nat => P.getD 2 0) out14_6
  have f4 := congrArg (fun P : List Nat => P.getD 3 0) out14_6
  have f5 := congrArg (fun P : List Nat => P.getD 4 0) out14_6
  have f6 := congrArg (fun P : List Nat => P.getD 5 0) out14_6
  change (a 14 1+1)%10+
    (17+(a 14 1+(a 14 2+(a 14 3+(a 14 4+(a 14 5+c 14 6)/10)/10)/10)/10)/10)%10=11 at f2
  change (a 14 2+(a 14 1+1)/10)%10+
    (a 14 1+(a 14 2+(a 14 3+(a 14 4+(a 14 5+c 14 6)/10)/10)/10)/10)%10=6 at f3
  change (a 14 3+(a 14 2+(a 14 1+1)/10)/10)%10+
    (a 14 2+(a 14 3+(a 14 4+(a 14 5+c 14 6)/10)/10)/10)%10=10 at f4
  change (a 14 4+(a 14 3+(a 14 2+(a 14 1+1)/10)/10)/10)%10+
    (a 14 3+(a 14 4+(a 14 5+c 14 6)/10)/10)%10=11 at f5
  change (a 14 5+(a 14 4+(a 14 3+(a 14 2+(a 14 1+1)/10)/10)/10)/10)%10+
    (a 14 4+(a 14 5+c 14 6)/10)%10=a 15 5 at f6
  have dom14_2 := phase14_seventeen_to_eleven _ _ b1 bh2 f2
  have dom14_3 := phase14_eleven_six_domain _ _ _ dom14_2 b2 bh3 f3
  have dom14_4 := phase14_ten_domain _ _ _ _ dom14_3 b3 bl2 bh4 f4
  have dom14_5 := phase14_eleven_domain _ _ _ _ dom14_4 b4 bl3 bh5 f5
  have pair14_6 := phase14_small_target_domain _ _ _ _ _
    dom14_5 b5 bl4 bh6 domain15_6 f6
  have high15_6 : c 15 6=1 := by
    rcases pair6 with ⟨_,h,_⟩ | ⟨_,_,h⟩
    · exact False.elim ((by decide : (1 : Nat)≠5) (h.symm.trans pair14_6.1))
    · exact h
  have known15_6 : (Q 15).take 6=[8,11,6,10,11,5] := by
    rw [p15_6,pair14_6.1]
  have p15_7 : (Q 15).take 7=[8,11,6,10,11,5,a 15 6] := by
    rw [append 15 (by decide) 6 (by decide),known15_6]
    rfl
  have e15_7 := caps_window_partial_edge width rows hc b hb
    15 (by decide) 7 (by decide) hw7
  change partialEdgeB 15 ((Q 15).take 7) ((Q 16).take 7) (c 15 7)=true at e15_7
  rw [p15_7,h16] at e15_7
  have g15_7 := partial_bounds _ _ _ _ e15_7
  have out15_7 := stationary_output 15 _ _ _ (by decide) e15_7
  have e7 := congrArg (fun P : List Nat => P.getD 6 0) out15_7
  change (a 15 6)%10+(a 15 6+c 15 7)%10=v at e7
  have in7 : (a 15 6+c 15 7)/10=1 := by
    have h := step 15 (by decide) 6 (by decide)
    rw [high15_6] at h
    exact h.symm
  have pair7 := phase15_zero_one_three_twelve _ _ _
    (g15_7.1 (a 15 6) (by simp)) g15_7.2 hv in7 e7
  have domain15_7 : a 15 6=11 ∨ a 15 6=16 := by
    rcases pair7 with ⟨h,_⟩ | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr h
  have p14_7 : (Q 14).take 7=[17,a 14 1,a 14 2,a 14 3,a 14 4,a 14 5,a 14 6] := by
    rw [append 14 (by decide) 6 (by decide),p14_6]
    rfl
  have e14_7 := caps_window_partial_edge width rows hc b hb
    14 (by decide) 7 (by decide) hw7
  change partialEdgeB 14 ((Q 14).take 7) ((Q 15).take 7) (c 14 7)=true at e14_7
  rw [p14_7,p15_7] at e14_7
  have g14_7 := partial_bounds _ _ _ _ e14_7
  have out14_7 := stationary_output 14 _ _ _ (by decide) e14_7
  have f7 := congrArg (fun P : List Nat => P.getD 6 0) out14_7
  change (a 14 6+(a 14 5+(a 14 4+(a 14 3+(a 14 2+(a 14 1+1)/10)/10)/10)/10)/10)%10+
    (a 14 5+(a 14 6+c 14 7)/10)%10=a 15 6 at f7
  have last14 := phase14_last_nine _ _ _ _ _ pair14_6.2
    (g14_7.1 (a 14 6) (by simp)) bl5 g14_7.2 domain15_7 f7
  have high15_7 : c 15 7=1 := by
    rcases pair7 with ⟨_,h⟩ | ⟨h,_⟩
    · exact h
    · exact False.elim ((by decide : (16 : Nat)≠11) (h.symm.trans last14.2.2.2))
  have actual14 : edgeB width (b+14) (Q 14) (Q 15)=true := by
    have he := caps_edge width rows hc (b+14) (block_before240 b 14 hb (by decide))
    have hn : (b+14+1)%240=b+15 := by
      rcases hb with rfl | rfl | rfl <;> decide
    rw [hn] at he
    exact he
  have ports : leftLow (b+14) (cut (b+14))=0 ∧
      clock (b+14)=1 ∧ advance (b+14)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have source_low : lowCarry (b+14) (Q 14) 7=0 := by
    unfold lowCarry
    rw [p14_7,ports.1,last14.1,last14.2.1]
    change (9+(1+(a 14 4+(a 14 3+(a 14 2+(a 14 1+1)/10)/10)/10)/10)/10)/10=0
    exact nine_after_one_low_zero _ bl5
  exact StationaryNineTail.stationary_nine_tail_dual_impossible
    width (b+14) (b+15) (Q 14) (Q 15) 7 actual14
    ports.2.1 ports.2.2 (by decide) hw7 last14.2.1 source_low last14.2.2.1 high15_7

#print axioms caps_phase16_two_fourteen_three_tail_impossible

end W20ScalarT240.Terminal16TwoFourteenThreeTailCut
