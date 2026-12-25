import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail

namespace W20ScalarT240.Terminal16ElevenFourteenTwelveCut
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

private theorem phase15_eleven_fourteen_ten_inverse (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=11)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=14)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=10) :
    p=15 ∧ q=16 ∧ r=14 ∧ c=1 := by
  have hrc : (r+c)/10≤1 := by omega
  have hqc : (q+(r+c)/10)/10≤1 := by omega
  have hpc : (p+(q+(r+c)/10)/10)/10≤1 := by omega
  have hone : (p+(q+(r+c)/10)/10)/10=1 := by omega
  have pvalue : p=15 := by omega
  subst p
  have hqc_one : (q+(r+c)/10)/10=1 := by omega
  change (q+1)%10+(q+(r+c)/10)%10=14 at hthird
  have hqlarge : 10≤q := by
    by_cases hq9 : q=9
    · subst q
      omega
    · omega
  have hqlow : (q+1)%10=q-9 := by omega
  have hqhigh : (q+(r+c)/10)%10=q+(r+c)/10-10 := by omega
  rw [hqlow,hqhigh] at hthird
  have qvalue : q=16 := by omega
  have hrc_one : (r+c)/10=1 := by omega
  subst q
  change (r+1)%10+(r+c)%10=10 at hfourth
  have hrlarge : 10≤r := by
    by_cases hr9 : r=9
    · subst r
      omega
    · omega
  have hrlow : (r+1)%10=r-9 := by omega
  have hrhigh : (r+c)%10=r+c-10 := by omega
  rw [hrlow,hrhigh] at hfourth
  exact ⟨rfl,rfl,by omega,by omega⟩

private theorem phase15_one_one_twelve (s c : Nat)
    (hs : s≤18) (hc : c≤1) (hcarry : (s+c)/10=1)
    (hout : (s+1)%10+(s+c)%10=12) : s=15 ∧ c=1 := by
  by_cases h9 : s=9
  · subst s
    omega
  · have hlarge : 10≤s := by omega
    have hlow : (s+1)%10=s-9 := by omega
    have hhigh : (s+c)%10=s+c-10 := by omega
    rw [hlow,hhigh] at hout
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
 
private theorem phase14_sixteen_domain (p q c : Nat)
    (hp : p=7 ∨ p=16) (hq : q≤18) (hc : c≤1)
    (hout : (q+(p+1)/10)%10+(p+(q+c)/10)%10=16) :
    q=9 ∨ q=18 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · change q%10+(7+(q+c)/10)%10=16 at hout
    have hmod : (7+(q+c)/10)%10=7+(q+c)/10 := by omega
    rw [hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases bits with bit | bit <;> rw [bit] at hout <;> omega
  · change (q+1)%10+(16+(q+c)/10)%10=16 at hout
    have hmod : (16+(q+c)/10)%10=6+(q+c)/10 := by omega
    rw [hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases bits with bit | bit <;> rw [bit] at hout <;> omega

private theorem phase14_fourteen_domain (p q l c : Nat)
    (hp : p=9 ∨ p=18) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=14) :
    q=4 ∨ q=5 ∨ q=14 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hsmall : (q+(9+l)/10)%10<10 := Nat.mod_lt _ (by decide)
    have hzero : (q+c)/10=0 := by omega
    rw [hzero] at hout
    have hlow : (9+l)/10≤1 := by omega
    omega
  · have hlow : (18+l)/10=1 := by omega
    have hmod : (18+(q+c)/10)%10=8+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases bits with bit | bit <;> rw [bit] at hout <;> omega

private theorem phase14_fifteen_last_nine (p q l c : Nat)
    (hp : p=4 ∨ p=5 ∨ p=14) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=15) :
    p=5 ∧ q=9 ∧ c=1 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl | rfl
  · have hlow : (4+l)/10=0 := by omega
    have hmod : (4+(q+c)/10)%10=4+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have hsmall : q%10<10 := Nat.mod_lt _ (by decide)
    omega
  · have hlow : (5+l)/10=0 := by omega
    have hmod : (5+(q+c)/10)%10=5+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases bits with bit | bit <;> rw [bit] at hout <;> omega
  · have hlow : (14+l)/10=1 := by omega
    have hmod : (14+(q+c)/10)%10=4+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have hsmall : (q+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

/-- This original16 five-prefix forces a dual stationary nine on the full14 edge. -/
theorem caps_phase16_eleven_fourteen_twelve_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h16 : (rows.getD (b+16) []).take 5=[17,11,14,10,12]) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 16).take 5=[17,11,14,10,12] at h16
  have hlen (s : Nat) (hs : s≤16) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hw5 : 5≤width := by
    have h := congrArg List.length h16
    simp only [List.length_take,hlen 16 (by decide),List.length_cons,List.length_nil] at h
    omega
  have append (s : Nat) (hs : s≤16) (k : Nat) (hk : k<5) :
      (Q s).take (k+1)=(Q s).take k++[a s k] := by
    exact take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have step (s : Nat) (hs : s≤16) (j : Nat) (hj : j<5) :
      c s j=(a s j+c s (j+1))/10 := by
    exact high_carry_step (b+s) (Q s) j (by have := hlen s hs; omega)
  have bulk : (leftRow (b+14)).getD (cut (b+14)%20) 0=17 ∧
      (leftRow (b+15)).getD (cut (b+15)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head14 : a 14 0=17 :=
    (caps_head_bulk_except45 width rows hc (b+14) (by omega) (by omega)).trans bulk.1
  have head15 : a 15 0=8 :=
    (caps_head_bulk_except45 width rows hc (b+15) (by omega) (by omega)).trans bulk.2
  have p16_4 : (Q 16).take 4=[17,11,14,10] := by
    have h := congrArg (fun P : List Nat => P.take 4) h16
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
  change (a 15 2+(a 15 1)/10)%10+(a 15 2+(a 15 3+c 15 4)/10)%10=14 at e3
  change (a 15 3+(a 15 2+(a 15 1)/10)/10)%10+(a 15 3+c 15 4)%10=10 at e4
  have pair4 := phase15_eleven_fourteen_ten_inverse _ _ _ _
    (g15_4.1 _ (by simp)) (g15_4.1 _ (by simp)) (g15_4.1 _ (by simp)) g15_4.2 e1 e2 e3 e4
  have known15_4 : (Q 15).take 4=[8,15,16,14] := by
    rw [p15_4,pair4.1,pair4.2.1,pair4.2.2.1]
  have p15_5 : (Q 15).take 5=[8,15,16,14,a 15 4] := by
    rw [append 15 (by decide) 4 (by decide),known15_4]
    rfl
  have e15_5 := caps_window_partial_edge width rows hc b hb
    15 (by decide) 5 (by decide) hw5
  change partialEdgeB 15 ((Q 15).take 5) ((Q 16).take 5) (c 15 5)=true at e15_5
  rw [p15_5,h16] at e15_5
  have g15_5 := partial_bounds _ _ _ _ e15_5
  have out15_5 := stationary_output 15 _ _ _ (by decide) e15_5
  have e5 := congrArg (fun P : List Nat => P.getD 4 0) out15_5
  change (a 15 4+1)%10+(a 15 4+c 15 5)%10=12 at e5
  have in5 : (a 15 4+c 15 5)/10=1 := by
    have h := step 15 (by decide) 4 (by decide)
    rw [pair4.2.2.2] at h
    exact h.symm
  have pair5 := phase15_one_one_twelve _ _ (g15_5.1 _ (by simp)) g15_5.2 in5 e5
  have known15_5 : (Q 15).take 5=[8,15,16,14,15] := by
    rw [p15_5,pair5.1]
  have p14_5 : (Q 14).take 5=[17,a 14 1,a 14 2,a 14 3,a 14 4] := by
    rw [append 14 (by decide) 4 (by decide),append 14 (by decide) 3 (by decide),
      append 14 (by decide) 2 (by decide),append 14 (by decide) 1 (by decide),
      append 14 (by decide) 0 (by decide)]
    change [a 14 0,a 14 1,a 14 2,a 14 3,a 14 4]=[17,a 14 1,a 14 2,a 14 3,a 14 4]
    rw [head14]
  have e14_5 := caps_window_partial_edge width rows hc b hb
    14 (by decide) 5 (by decide) hw5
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
  have bl2 : (a 14 1+1)/10≤1 := by omega
  have bl3 : (a 14 2+(a 14 1+1)/10)/10≤1 := by omega
  have out14_5 := stationary_output 14 _ _ _ (by decide) e14_5
  have f2 := congrArg (fun P : List Nat => P.getD 1 0) out14_5
  have f3 := congrArg (fun P : List Nat => P.getD 2 0) out14_5
  have f4 := congrArg (fun P : List Nat => P.getD 3 0) out14_5
  have f5 := congrArg (fun P : List Nat => P.getD 4 0) out14_5
  change (a 14 1+1)%10+(17+(a 14 1+(a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)/10)/10)%10=15 at f2
  change (a 14 2+(a 14 1+1)/10)%10+(a 14 1+(a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)/10)%10=16 at f3
  change (a 14 3+(a 14 2+(a 14 1+1)/10)/10)%10+(a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)%10=14 at f4
  change (a 14 4+(a 14 3+(a 14 2+(a 14 1+1)/10)/10)/10)%10+(a 14 3+(a 14 4+c 14 5)/10)%10=15 at f5
  have dom14_2 := phase14_seventeen_to_fifteen _ _ b1 bh2 f2
  have dom14_3 := phase14_sixteen_domain _ _ _ dom14_2 b2 bh3 f3
  have dom14_4 := phase14_fourteen_domain _ _ _ _ dom14_3 b3 bl2 bh4 f4
  have last14 := phase14_fifteen_last_nine _ _ _ _ dom14_4 b4 bl3 bc5 f5
  have actual14 : edgeB width (b+14) (Q 14) (Q 15)=true := by
    have he := caps_edge width rows hc (b+14) (by omega)
    have hn : (b+14+1)%240=b+15 := by omega
    rw [hn] at he
    exact he
  have ports : leftLow (b+14) (cut (b+14))=0 ∧
      clock (b+14)=1 ∧ advance (b+14)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have source_low : lowCarry (b+14) (Q 14) 5=0 := by
    unfold lowCarry
    rw [p14_5,ports.1,last14.1,last14.2.1]
    change (9+(5+(a 14 2+(a 14 1+1)/10)/10)/10)/10=0
    omega
  exact StationaryNineTail.stationary_nine_tail_dual_impossible
    width (b+14) (b+15) (Q 14) (Q 15) 5 actual14
    ports.2.1 ports.2.2 (by decide) hw5 last14.2.1 source_low last14.2.2 pair5.2

#print axioms caps_phase16_eleven_fourteen_twelve_impossible

end W20ScalarT240.Terminal16ElevenFourteenTwelveCut
