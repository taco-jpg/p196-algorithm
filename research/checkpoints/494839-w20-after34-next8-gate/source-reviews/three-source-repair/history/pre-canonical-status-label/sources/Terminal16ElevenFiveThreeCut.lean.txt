import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail
import P196.W20ScalarT240.Terminal14SecondLowerBound

/-! Original16 fifth3 forces an actual12 moving dual-nine obstruction.
Complete source only; native elaboration, kernel replay and axiom audit remain pending. -/
namespace W20ScalarT240.Terminal16ElevenFiveThreeCut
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

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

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

private theorem phase12_five_fourteen (p c : Nat)
    (hp : p≤18) (hc : c≤1)
    (hout : p%10+(3+(p+c)/10)%10=8) : p=5 ∨ p=14 := by
  have hbit : (p+c)/10≤1 := by omega
  have hmod : (3+(p+c)/10)%10=3+(p+c)/10 := by omega
  rw [hmod] at hout
  have carry_cases : (p+c)/10=0 ∨ (p+c)/10=1 := by omega
  rcases carry_cases with hzero | hone
  · rw [hzero] at hout
    omega
  · rw [hone] at hout
    omega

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

private theorem phase15_zero_one_three (s c : Nat)
    (hs : s≤18) (hc : c≤1) (hcarry : (s+c)/10=1)
    (hout : s%10+(s+c)%10=3) : s=11 ∧ c=1 := by
  by_cases h9 : s=9
  · subst s
    omega
  · have hlarge : 10≤s := by omega
    have hlow : s%10=s-10 := by omega
    have hhigh : (s+c)%10=s+c-10 := by omega
    rw [hlow,hhigh] at hout
    omega

private theorem phase15_eleven_five_three_inverse (p q r s c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+(s+c)/10)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+(s+c)/10)/10)/10)%10=11)
    (hthird : (q+p/10)%10+(q+(r+(s+c)/10)/10)%10=5)
    (hfourth : (r+(q+p/10)/10)%10+(r+(s+c)/10)%10=10)
    (hfifth : (s+(r+(q+p/10)/10)/10)%10+(s+c)%10=3) :
    p=15 ∧ q=12 ∧ r=4 ∧ s=11 ∧ c=1 := by
  have hsc : (s+c)/10≤1 := by omega
  have v := phase15_eleven_five_ten_inverse p q r ((s+c)/10)
    hp hq hr hsc hhead hsecond hthird hfourth
  rcases v with ⟨rfl,rfl,rfl,hcarry⟩
  change s%10+(s+c)%10=3 at hfifth
  have v := phase15_zero_one_three s c hs hc hcarry hfifth
  exact ⟨rfl,rfl,rfl,v.1,v.2⟩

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

private theorem phase14_eleven_after_nine (s c : Nat)
    (hs : s≤18) (hc : c≤1) (hcarry : (s+c)/10=0)
    (hout : (s+1)%10+9=11) : s=1 := by
  omega

private theorem phase13_sixteen_fourteen_nine_one_inverse (p q r s c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (hhead : 9+(8+(p+(q+(r+(s+c)/10)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+(s+c)/10)/10)/10)%10=16)
    (hthird : (q+p/10)%10+(q+(r+(s+c)/10)/10)%10=14)
    (hfourth : (r+(q+p/10)/10)%10+(r+(s+c)/10)%10=9)
    (hfifth : (s+(r+(q+p/10)/10)/10)%10+(s+c)%10=1) :
    p=8 ∧ q=7 ∧ r=4 ∧ s=10 ∧ c=1 := by
  have b4 : (s+c)/10≤1 := by omega
  have b3 : (r+(s+c)/10)/10≤1 := by omega
  have b2 : (q+(r+(s+c)/10)/10)/10≤1 := by omega
  have b1 : (p+(q+(r+(s+c)/10)/10)/10)/10≤1 := by omega
  have h1 : (p+(q+(r+(s+c)/10)/10)/10)/10=0 := by omega
  have psmall : p<10 := by omega
  have phigh : p+(q+(r+(s+c)/10)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt psmall,Nat.mod_eq_of_lt phigh] at hsecond
  have vp : p=8 := by omega
  have h2 : (q+(r+(s+c)/10)/10)/10=0 := by omega
  subst p
  change q%10+(q+(r+(s+c)/10)/10)%10=14 at hthird
  have qsmall : q<10 := by omega
  have qhigh : q+(r+(s+c)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt qsmall,Nat.mod_eq_of_lt qhigh] at hthird
  have vq : q=7 := by omega
  have h3 : (r+(s+c)/10)/10=0 := by omega
  subst q
  change r%10+(r+(s+c)/10)%10=9 at hfourth
  have rsmall : r<10 := by omega
  have rhigh : r+(s+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt rsmall,Nat.mod_eq_of_lt rhigh] at hfourth
  have vr : r=4 := by omega
  have h4 : (s+c)/10=1 := by omega
  subst r
  change s%10+(s+c)%10=1 at hfifth
  have slarge : 10≤s := by
    by_cases h9 : s=9
    · subst s
      omega
    · omega
  have slow : s%10=s-10 := by omega
  have shigh : (s+c)%10=s+c-10 := by omega
  rw [slow,shigh] at hfifth
  exact ⟨rfl,rfl,rfl,by omega,by omega⟩

private theorem phase12_eight_domain (p q c : Nat)
    (hp : p=5 ∨ p=14) (hq : q≤18) (hc : c≤1)
    (hout : (q+p/10)%10+(p+(q+c)/10)%10=8) : q=3 ∨ q=12 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · change q%10+(5+(q+c)/10)%10=8 at hout
    have hmod : (5+(q+c)/10)%10=5+(q+c)/10 := by omega
    rw [hmod] at hout
    have carry_cases : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases carry_cases with hzero | hone
    · rw [hzero] at hout
      omega
    · rw [hone] at hout
      omega
  · change (q+1)%10+(14+(q+c)/10)%10=8 at hout
    have hmod : (14+(q+c)/10)%10=4+(q+c)/10 := by omega
    rw [hmod] at hout
    have carry_cases : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases carry_cases with hzero | hone
    · rw [hzero] at hout
      omega
    · rw [hone] at hout
      omega

private theorem phase12_seven_domain (p q l c : Nat)
    (hp : p=3 ∨ p=12) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=7) : q=4 ∨ q=13 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (3+l)/10=0 := by omega
    have hmod : (3+(q+c)/10)%10=3+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have carry_cases : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases carry_cases with hzero | hone
    · rw [hzero] at hout
      omega
    · rw [hone] at hout
      omega
  · have hlow : (12+l)/10=1 := by omega
    have hmod : (12+(q+c)/10)%10=2+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have carry_cases : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases carry_cases with hzero | hone
    · rw [hzero] at hout
      omega
    · rw [hone] at hout
      omega

private theorem phase12_four_domain (p q l c : Nat)
    (hp : p=4 ∨ p=13) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=4) :
    q=0 ∨ (q=9 ∧ c=1) := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (4+l)/10=0 := by omega
    have hmod : (4+(q+c)/10)%10=4+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have carry_cases : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases carry_cases with hzero | hone
    · rw [hzero] at hout
      omega
    · rw [hone] at hout
      omega
  · have hlow : (13+l)/10=1 := by omega
    have hmod : (13+(q+c)/10)%10=3+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have carry_cases : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases carry_cases with hzero | hone
    · rw [hzero] at hout
      omega
    · rw [hone] at hout
      omega

private theorem phase12_ten_corner (p q l c : Nat)
    (hp : p=0 ∨ (p=9 ∧ (q+c)/10=1))
    (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=10) :
    p=0 ∧ q=9 ∧ c=1 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with hzero | ⟨hnine,hcarry⟩
  · subst p
    have hlow : (0+l)/10=0 := by omega
    have hmod : (0+(q+c)/10)%10=(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have carry_cases : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases carry_cases with hzero | hone
    · rw [hzero] at hout
      omega
    · rw [hone] at hout
      omega
  · subst p
    rw [hcarry] at hout
    have hsmall : (q+(9+l)/10)%10<10 := Nat.mod_lt _ (by decide)
    omega

private theorem carry_quotient_bound (p c : Nat) (hp : p≤18) (hc : c≤1) :
    (p+c)/10≤1 := by
  omega

private theorem phase12_corner_low_zero (l : Nat) (hl : l≤1) :
    (9+(0+l)/10)/10=0 := by
  omega

private theorem caps_fifth_three_prior14
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h16 : (rows.getD (b+16) []).take 5=[17,11,5,10,3]) :
    (rows.getD (b+14) []).take 5=[17,16,14,9,1] := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 16).take 5=[17,11,5,10,3] at h16
  change (Q 14).take 5=[17,16,14,9,1]
  have hlen (s : Nat) (hs : s≤16) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hw5 : 5≤width := by
    have h := congrArg List.length h16
    simp only [List.length_take,hlen 16 (by decide),List.length_cons,List.length_nil] at h
    omega
  have append (s : Nat) (hs : s≤16) (k : Nat) (hk : k<5) :
      (Q s).take (k+1)=(Q s).take k++[a s k] := by
    exact take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have bulk : (leftRow (b+14)).getD (cut (b+14)%20) 0=17 ∧
      (leftRow (b+15)).getD (cut (b+15)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head14 : a 14 0=17 :=
    (caps_head_bulk_except45 width rows hc (b+14) (by omega) (by omega)).trans bulk.1
  have head15 : a 15 0=8 :=
    (caps_head_bulk_except45 width rows hc (b+15) (by omega) (by omega)).trans bulk.2
  have p15 : (Q 15).take 5=[8,a 15 1,a 15 2,a 15 3,a 15 4] := by
    rw [append 15 (by decide) 4 (by decide),append 15 (by decide) 3 (by decide),
      append 15 (by decide) 2 (by decide),append 15 (by decide) 1 (by decide),
      append 15 (by decide) 0 (by decide)]
    change [a 15 0,a 15 1,a 15 2,a 15 3,a 15 4]=[8,a 15 1,a 15 2,a 15 3,a 15 4]
    rw [head15]
  have e15 := caps_window_partial_edge width rows hc b hb
    15 (by decide) 5 (by decide) hw5
  change partialEdgeB 15 ((Q 15).take 5) ((Q 16).take 5) (c 15 5)=true at e15
  rw [p15,h16] at e15
  have g15 := partial_bounds _ _ _ _ e15
  have out15 := stationary_output 15 _ _ _ (by decide) e15
  have e1 := congrArg (fun P : List Nat => P.getD 0 0) out15
  have e2 := congrArg (fun P : List Nat => P.getD 1 0) out15
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) out15
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) out15
  have e5 := congrArg (fun P : List Nat => P.getD 4 0) out15
  change 8+(8+(a 15 1+(a 15 2+(a 15 3+(a 15 4+c 15 5)/10)/10)/10)/10)%10=17 at e1
  change (a 15 1)%10+(a 15 1+(a 15 2+(a 15 3+(a 15 4+c 15 5)/10)/10)/10)%10=11 at e2
  change (a 15 2+(a 15 1)/10)%10+(a 15 2+(a 15 3+(a 15 4+c 15 5)/10)/10)%10=5 at e3
  change (a 15 3+(a 15 2+(a 15 1)/10)/10)%10+(a 15 3+(a 15 4+c 15 5)/10)%10=10 at e4
  change (a 15 4+(a 15 3+(a 15 2+(a 15 1)/10)/10)/10)%10+(a 15 4+c 15 5)%10=3 at e5
  have v15 := phase15_eleven_five_three_inverse _ _ _ _ _
    (g15.1 _ (by simp)) (g15.1 _ (by simp)) (g15.1 _ (by simp)) (g15.1 _ (by simp)) g15.2
    e1 e2 e3 e4 e5
  have known15 : (Q 15).take 5=[8,15,12,4,11] := by
    rw [p15,v15.1,v15.2.1,v15.2.2.1,v15.2.2.2.1]
  have p14 : (Q 14).take 5=[17,a 14 1,a 14 2,a 14 3,a 14 4] := by
    rw [append 14 (by decide) 4 (by decide),append 14 (by decide) 3 (by decide),
      append 14 (by decide) 2 (by decide),append 14 (by decide) 1 (by decide),
      append 14 (by decide) 0 (by decide)]
    change [a 14 0,a 14 1,a 14 2,a 14 3,a 14 4]=[17,a 14 1,a 14 2,a 14 3,a 14 4]
    rw [head14]
  have e14 := caps_window_partial_edge width rows hc b hb
    14 (by decide) 5 (by decide) hw5
  change partialEdgeB 14 ((Q 14).take 5) ((Q 15).take 5) (c 14 5)=true at e14
  rw [p14,known15] at e14
  have g14 := partial_bounds _ _ _ _ e14
  have b1 : a 14 1≤18 := g14.1 _ (by simp)
  have b2 : a 14 2≤18 := g14.1 _ (by simp)
  have b3 : a 14 3≤18 := g14.1 _ (by simp)
  have b4 : a 14 4≤18 := g14.1 _ (by simp)
  have bc5 : c 14 5≤1 := g14.2
  have bh4 : (a 14 4+c 14 5)/10≤1 := by omega
  have bh3 : (a 14 3+(a 14 4+c 14 5)/10)/10≤1 := by omega
  have bh2 : (a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)/10≤1 := by omega
  have out14 := stationary_output 14 _ _ _ (by decide) e14
  have f2 := congrArg (fun P : List Nat => P.getD 1 0) out14
  have f3 := congrArg (fun P : List Nat => P.getD 2 0) out14
  have f4 := congrArg (fun P : List Nat => P.getD 3 0) out14
  have f5 := congrArg (fun P : List Nat => P.getD 4 0) out14
  change (a 14 1+1)%10+(17+(a 14 1+(a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)/10)/10)%10=15 at f2
  change (a 14 2+(a 14 1+1)/10)%10+(a 14 1+(a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)/10)%10=12 at f3
  change (a 14 3+(a 14 2+(a 14 1+1)/10)/10)%10+(a 14 2+(a 14 3+(a 14 4+c 14 5)/10)/10)%10=4 at f4
  change (a 14 4+(a 14 3+(a 14 2+(a 14 1+1)/10)/10)/10)%10+(a 14 3+(a 14 4+c 14 5)/10)%10=11 at f5
  have dom14_2 := phase14_seventeen_to_fifteen _ _ b1 bh2 f2
  have vp : a 14 1=16 := by
    have lower := Terminal14SecondLowerBound.caps_phase14_second_ge_eight width rows hc b hb
    change 8≤a 14 1 at lower
    omega
  rw [vp] at f3 f4 f5
  have dom14_3 := phase14_twelve_domain _ _ b2 bh3 f3
  have last4 := phase14_four_inverse _ _ _ dom14_3 b3 bh4 f4
  rw [last4.1,last4.2.1,last4.2.2] at f5
  change (a 14 4+1)%10+9=11 at f5
  have vs := phase14_eleven_after_nine _ _ b4 bc5 last4.2.2 f5
  rw [p14,vp,last4.1,last4.2.1,vs]

private theorem caps_fourteen_to_thirteen_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h14 : (rows.getD (b+14) []).take 5=[17,16,14,9,1]) :
    (rows.getD (b+13) []).take 5=[8,8,7,4,10] ∧
      highCarry (b+13) (rows.getD (b+13) []) 5=1 := by
  let Q := rows.getD (b+13) []
  let Z := rows.getD (b+14) []
  let a (j : Nat) := Q.getD j 0
  let c := highCarry (b+13) Q 5
  change Z.take 5=[17,16,14,9,1] at h14
  change Q.take 5=[8,8,7,4,10] ∧ c=1
  have hw6 := caps_width_six width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+13) (by omega)).source_length
  have append (j : Nat) (hj : j<5) : Q.take (j+1)=Q.take j++[a j] := by
    exact take_succ_getD Q j (by omega)
  have bulk : (leftRow (b+13)).getD (cut (b+13)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head : a 0=8 :=
    (caps_head_bulk_except45 width rows hc (b+13) (by omega) (by omega)).trans bulk
  have hprefix : Q.take 5=[8,a 1,a 2,a 3,a 4] := by
    rw [append 4 (by decide),append 3 (by decide),append 2 (by decide),
      append 1 (by decide),append 0 (by decide)]
    change [a 0,a 1,a 2,a 3,a 4]=[8,a 1,a 2,a 3,a 4]
    rw [head]
  have he := caps_window_partial_edge width rows hc b hb
    13 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 13 (Q.take 5) (Z.take 5) c=true at he
  rw [hprefix,h14] at he
  have g := partial_bounds _ _ _ _ he
  have out := stationary_output 13 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 9+(8+(a 1+(a 2+(a 3+(a 4+c)/10)/10)/10)/10)%10=17 at e1
  change (a 1)%10+(a 1+(a 2+(a 3+(a 4+c)/10)/10)/10)%10=16 at e2
  change (a 2+(a 1)/10)%10+(a 2+(a 3+(a 4+c)/10)/10)%10=14 at e3
  change (a 3+(a 2+(a 1)/10)/10)%10+(a 3+(a 4+c)/10)%10=9 at e4
  change (a 4+(a 3+(a 2+(a 1)/10)/10)/10)%10+(a 4+c)%10=1 at e5
  have v := phase13_sixteen_fourteen_nine_one_inverse _ _ _ _ _
    (g.1 _ (by simp)) (g.1 _ (by simp)) (g.1 _ (by simp)) (g.1 _ (by simp)) g.2
    e1 e2 e3 e4 e5
  constructor
  · rw [hprefix,v.1,v.2.1,v.2.2.1,v.2.2.2.1]
  · exact v.2.2.2.2

private theorem caps_thirteen_prefix_carry_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h13 : (rows.getD (b+13) []).take 5=[8,8,7,4,10])
    (hc13 : highCarry (b+13) (rows.getD (b+13) []) 5=1) : False := by
  let Q := rows.getD (b+12) []
  let Z := rows.getD (b+13) []
  let a (j : Nat) := Q.getD j 0
  let c := highCarry (b+12) Q 6
  change Z.take 5=[8,8,7,4,10] at h13
  change highCarry (b+13) Z 5=1 at hc13
  have hw6 := caps_width_six width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+12) (by omega)).source_length
  have append (j : Nat) (hj : j<6) : Q.take (j+1)=Q.take j++[a j] := by
    exact take_succ_getD Q j (by omega)
  have bulk : (leftRow (b+12)).getD (cut (b+12)%20) 0=3 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head : a 0=3 :=
    (caps_head_bulk_except45 width rows hc (b+12) (by omega) (by omega)).trans bulk
  have hprefix : Q.take 6=[3,a 1,a 2,a 3,a 4,a 5] := by
    rw [append 5 (by decide),append 4 (by decide),append 3 (by decide),
      append 2 (by decide),append 1 (by decide),append 0 (by decide)]
    change [a 0,a 1,a 2,a 3,a 4,a 5]=[3,a 1,a 2,a 3,a 4,a 5]
    rw [head]
  have he := caps_window_partial_edge width rows hc b hb
    12 (by decide) 6 (by decide) hw6
  change partialEdgeB 12 (Q.take 6) (Z.take 5) c=true at he
  rw [hprefix,h13] at he
  have g := partial_bounds _ _ _ _ he
  have b1 : a 1≤18 := g.1 _ (by simp)
  have b2 : a 2≤18 := g.1 _ (by simp)
  have b3 : a 3≤18 := g.1 _ (by simp)
  have b4 : a 4≤18 := g.1 _ (by simp)
  have b5 : a 5≤18 := g.1 _ (by simp)
  have bc : c≤1 := g.2
  have bh5 : (a 5+c)/10≤1 := carry_quotient_bound _ _ b5 bc
  have bh4 : (a 4+(a 5+c)/10)/10≤1 := carry_quotient_bound _ _ b4 bh5
  have bh3 : (a 3+(a 4+(a 5+c)/10)/10)/10≤1 := carry_quotient_bound _ _ b3 bh4
  have bh2 : (a 2+(a 3+(a 4+(a 5+c)/10)/10)/10)/10≤1 := carry_quotient_bound _ _ b2 bh3
  have bl2 : (a 1)/10≤1 := carry_quotient_bound (a 1) 0 b1 (by decide)
  have bl3 : (a 2+(a 1)/10)/10≤1 := carry_quotient_bound _ _ b2 bl2
  have bl4 : (a 3+(a 2+(a 1)/10)/10)/10≤1 := carry_quotient_bound _ _ b3 bl3
  have out := moving_output 12 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 4 0) out
  change (a 1)%10+(3+(a 1+(a 2+(a 3+(a 4+(a 5+c)/10)/10)/10)/10)/10)%10=8 at e1
  change (a 2+(a 1)/10)%10+(a 1+(a 2+(a 3+(a 4+(a 5+c)/10)/10)/10)/10)%10=8 at e2
  change (a 3+(a 2+(a 1)/10)/10)%10+(a 2+(a 3+(a 4+(a 5+c)/10)/10)/10)%10=7 at e3
  change (a 4+(a 3+(a 2+(a 1)/10)/10)/10)%10+(a 3+(a 4+(a 5+c)/10)/10)%10=4 at e4
  change (a 5+(a 4+(a 3+(a 2+(a 1)/10)/10)/10)/10)%10+(a 4+(a 5+c)/10)%10=10 at e5
  have d2 := phase12_five_fourteen _ _ b1 bh2 e1
  have d3 := phase12_eight_domain _ _ _ d2 b2 bh3 e2
  have d4 := phase12_seven_domain _ _ _ _ d3 b3 bl2 bh4 e3
  have d5 := phase12_four_domain _ _ _ _ d4 b4 bl3 bh5 e4
  have last := phase12_ten_corner _ _ _ _ d5 b5 bl4 bc e5
  have actual12 : edgeB width (b+12) Q Z=true := by
    have h := caps_edge width rows hc (b+12)
      (by rcases hb with rfl | rfl | rfl <;> decide)
    have next : (b+12+1)%240=b+13 := by
      rcases hb with rfl | rfl | rfl <;> decide
    rw [next] at h
    exact h
  have ports : leftLow (b+12) (cut (b+12))=0 ∧
      clock (b+12)=1 ∧ advance (b+12)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have source_low : lowCarry (b+12) Q 6=0 := by
    unfold lowCarry
    rw [hprefix,ports.1,last.1,last.2.1]
    change (9+(0+(a 3+(a 2+(a 1)/10)/10)/10)/10)/10=0
    exact phase12_corner_low_zero _ bl4
  exact MovingNineTail.moving_nine_tail_dual_impossible
    width (b+12) (b+13) Q Z 6 actual12
    ports.2.1 ports.2.2 (by decide) hw6 last.2.1 source_low last.2.2 hc13

/-- The original16 five-prefix [17,11,5,10,3] contradicts its actual12 moving edge. -/
theorem caps_phase16_eleven_five_three_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h16 : (rows.getD (b+16) []).take 5=[17,11,5,10,3]) : False := by
  have h14 := caps_fifth_three_prior14 width rows hc b hb h16
  obtain ⟨h13,hc13⟩ := caps_fourteen_to_thirteen_history width rows hc b hb h14
  exact caps_thirteen_prefix_carry_impossible width rows hc b hb h13 hc13

#print axioms caps_phase16_eleven_five_three_impossible

end W20ScalarT240.Terminal16ElevenFiveThreeCut
