import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail
import P196.W20ScalarT240.Terminal14SecondLowerBound

/-! Original16 [17,11,14,1] forces an actual12 moving regular-nine obstruction.
Complete source only; native elaboration, kernel replay and axiom audit remain pending. -/
namespace W20ScalarT240.Terminal16ElevenFourteenOneCut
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

private theorem phase15_eleven_fourteen_one_inverse (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=11)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=14)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=1) :
    p=15 ∧ q=16 ∧ r=10 ∧ c=0 := by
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
  change (r+1)%10+(r+c)%10=1 at hfourth
  have hrlarge : 10≤r := by
    by_cases hr9 : r=9
    · subst r
      omega
    · omega
  have hrlow : (r+1)%10=r-9 := by omega
  have hrhigh : (r+c)%10=r+c-10 := by omega
  rw [hrlow,hrhigh] at hfourth
  exact ⟨rfl,rfl,by omega,by omega⟩

private theorem phase14_sixteen_forces_eighteen (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (hout : (q+1)%10+(16+(q+c)/10)%10=16) : q=18 := by
  have hbit : (q+c)/10≤1 := by omega
  have hmod : (16+(q+c)/10)%10=6+(q+c)/10 := by omega
  rw [hmod] at hout
  omega

private theorem phase14_ten_domain (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (hout : (q+1)%10+(18+(q+c)/10)%10=10) : q=1 ∨ q=10 := by
  have hbit : (q+c)/10≤1 := by omega
  have hmod : (18+(q+c)/10)%10=8+(q+c)/10 := by omega
  rw [hmod] at hout
  have carry_cases : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases carry_cases with hzero | hone
  · rw [hzero] at hout
    omega
  · rw [hone] at hout
    omega

private theorem phase13_sixteen_eighteen_pair (p q r c z : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hz : z=1 ∨ z=10)
    (hhead : 9+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=16)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=18)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=z) :
    p=8 ∧ q=9 ∧ ((z=1 ∧ r=0 ∧ c=1) ∨ (z=10 ∧ r=5 ∧ c=0)) := by
  have hrc : (r+c)/10≤1 := by omega
  have hqc : (q+(r+c)/10)/10≤1 := by omega
  have hpc : (p+(q+(r+c)/10)/10)/10≤1 := by omega
  have hzero : (p+(q+(r+c)/10)/10)/10=0 := by omega
  have psmall : p<10 := by omega
  have pcsmall : p+(q+(r+c)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt psmall,Nat.mod_eq_of_lt pcsmall] at hsecond
  have pvalue : p=8 := by omega
  have hqc_zero : (q+(r+c)/10)/10=0 := by omega
  subst p
  change q%10+(q+(r+c)/10)%10=18 at hthird
  have qsmall : q<10 := by omega
  have qcsmall : q+(r+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt qsmall,Nat.mod_eq_of_lt qcsmall] at hthird
  have qvalue : q=9 := by omega
  have hrc_zero : (r+c)/10=0 := by omega
  subst q
  change r%10+(r+c)%10=z at hfourth
  have rsmall : r<10 := by omega
  have rcsmall : r+c<10 := by omega
  rw [Nat.mod_eq_of_lt rsmall,Nat.mod_eq_of_lt rcsmall] at hfourth
  refine ⟨rfl,rfl,?_⟩
  rcases hz with hz | hz
  · exact Or.inl ⟨hz,by omega,by omega⟩
  · exact Or.inr ⟨hz,by omega,by omega⟩

private theorem phase12_nine_domain (p q l c : Nat)
    (hp : p=3 ∨ p=12) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=9) : q=6 ∨ q=15 := by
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

private theorem phase12_zero_five_corner (p q l c z : Nat)
    (hp : p=6 ∨ p=15) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hz : z=0 ∨ z=5)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=z) :
    z=5 ∧ p=15 ∧ q=9 ∧ c=0 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (6+l)/10=0 := by omega
    have hmod : (6+(q+c)/10)%10=6+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    omega
  · have hlow : (15+l)/10=1 := by omega
    have hmod : (15+(q+c)/10)%10=5+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have zvalue : z=5 := by omega
    have hzero : (q+c)/10=0 := by omega
    exact ⟨zvalue,rfl,by omega,by omega⟩

private theorem caps_sixteen_one_prior14
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h16 : (rows.getD (b+16) []).take 4=[17,11,14,1]) :
    ∃ z, (z=1 ∨ z=10) ∧
      (rows.getD (b+14) []).take 4=[17,16,18,z] := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 16).take 4=[17,11,14,1] at h16
  change ∃ z, (z=1 ∨ z=10) ∧ (Q 14).take 4=[17,16,18,z]
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hlen (s : Nat) (hs : s≤16) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤16) (k : Nat) (hk : k<4) :
      (Q s).take (k+1)=(Q s).take k++[a s k] := by
    exact take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have bulk : (leftRow (b+14)).getD (cut (b+14)%20) 0=17 ∧
      (leftRow (b+15)).getD (cut (b+15)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head14 : a 14 0=17 :=
    (caps_head_bulk_except45 width rows hc (b+14) (by omega) (by omega)).trans bulk.1
  have head15 : a 15 0=8 :=
    (caps_head_bulk_except45 width rows hc (b+15) (by omega) (by omega)).trans bulk.2
  have p15 : (Q 15).take 4=[8,a 15 1,a 15 2,a 15 3] := by
    rw [append 15 (by decide) 3 (by decide),append 15 (by decide) 2 (by decide),
      append 15 (by decide) 1 (by decide),append 15 (by decide) 0 (by decide)]
    change [a 15 0,a 15 1,a 15 2,a 15 3]=[8,a 15 1,a 15 2,a 15 3]
    rw [head15]
  have e15 := caps_window_partial_edge width rows hc b hb
    15 (by decide) 4 (by decide) hw4
  change partialEdgeB 15 ((Q 15).take 4) ((Q 16).take 4) (c 15 4)=true at e15
  rw [p15,h16] at e15
  have g15 := partial_bounds _ _ _ _ e15
  have out15 := stationary_output 15 _ _ _ (by decide) e15
  have e1 := congrArg (fun P : List Nat => P.getD 0 0) out15
  have e2 := congrArg (fun P : List Nat => P.getD 1 0) out15
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) out15
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) out15
  change 8+(8+(a 15 1+(a 15 2+(a 15 3+c 15 4)/10)/10)/10)%10=17 at e1
  change (a 15 1)%10+(a 15 1+(a 15 2+(a 15 3+c 15 4)/10)/10)%10=11 at e2
  change (a 15 2+(a 15 1)/10)%10+(a 15 2+(a 15 3+c 15 4)/10)%10=14 at e3
  change (a 15 3+(a 15 2+(a 15 1)/10)/10)%10+(a 15 3+c 15 4)%10=1 at e4
  have v15 := phase15_eleven_fourteen_one_inverse _ _ _ _
    (g15.1 _ (by simp)) (g15.1 _ (by simp)) (g15.1 _ (by simp)) g15.2
    e1 e2 e3 e4
  have known15 : (Q 15).take 4=[8,15,16,10] := by
    rw [p15,v15.1,v15.2.1,v15.2.2.1]
  have p14 : (Q 14).take 4=[17,a 14 1,a 14 2,a 14 3] := by
    rw [append 14 (by decide) 3 (by decide),append 14 (by decide) 2 (by decide),
      append 14 (by decide) 1 (by decide),append 14 (by decide) 0 (by decide)]
    change [a 14 0,a 14 1,a 14 2,a 14 3]=[17,a 14 1,a 14 2,a 14 3]
    rw [head14]
  have e14 := caps_window_partial_edge width rows hc b hb
    14 (by decide) 4 (by decide) hw4
  change partialEdgeB 14 ((Q 14).take 4) ((Q 15).take 4) (c 14 4)=true at e14
  rw [p14,known15] at e14
  have g14 := partial_bounds _ _ _ _ e14
  have b1 : a 14 1≤18 := g14.1 _ (by simp)
  have b2 : a 14 2≤18 := g14.1 _ (by simp)
  have b3 : a 14 3≤18 := g14.1 _ (by simp)
  have bc4 : c 14 4≤1 := g14.2
  have bh3 : (a 14 3+c 14 4)/10≤1 := by omega
  have bh2 : (a 14 2+(a 14 3+c 14 4)/10)/10≤1 := by omega
  have out14 := stationary_output 14 _ _ _ (by decide) e14
  have f2 := congrArg (fun P : List Nat => P.getD 1 0) out14
  have f3 := congrArg (fun P : List Nat => P.getD 2 0) out14
  have f4 := congrArg (fun P : List Nat => P.getD 3 0) out14
  change (a 14 1+1)%10+(17+(a 14 1+(a 14 2+(a 14 3+c 14 4)/10)/10)/10)%10=15 at f2
  change (a 14 2+(a 14 1+1)/10)%10+(a 14 1+(a 14 2+(a 14 3+c 14 4)/10)/10)%10=16 at f3
  change (a 14 3+(a 14 2+(a 14 1+1)/10)/10)%10+(a 14 2+(a 14 3+c 14 4)/10)%10=10 at f4
  have dom14_2 := phase14_seventeen_to_fifteen _ _ b1 bh2 f2
  have vp : a 14 1=16 := by
    have lower := Terminal14SecondLowerBound.caps_phase14_second_ge_eight width rows hc b hb
    change 8≤a 14 1 at lower
    omega
  rw [vp] at f3 f4
  change (a 14 2+1)%10+(16+(a 14 2+(a 14 3+c 14 4)/10)/10)%10=16 at f3
  have vq := phase14_sixteen_forces_eighteen _ _ b2 bh3 f3
  rw [vq] at f4
  change (a 14 3+1)%10+(18+(a 14 3+c 14 4)/10)%10=10 at f4
  have vr := phase14_ten_domain _ _ b3 bc4 f4
  refine ⟨a 14 3,vr,?_⟩
  rw [p14,vp,vq]

private theorem caps_fourteen_one_ten_prior13
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (z : Nat) (hz : z=1 ∨ z=10)
    (h14 : (rows.getD (b+14) []).take 4=[17,16,18,z]) :
    ∃ d, (rows.getD (b+13) []).take 4=[8,8,9,d] ∧
      ((d=0 ∧ highCarry (b+13) (rows.getD (b+13) []) 4=1) ∨
       (d=5 ∧ highCarry (b+13) (rows.getD (b+13) []) 4=0)) := by
  let Q := rows.getD (b+13) []
  let Z := rows.getD (b+14) []
  let a (j : Nat) := Q.getD j 0
  let c := highCarry (b+13) Q 4
  change Z.take 4=[17,16,18,z] at h14
  change ∃ d, Q.take 4=[8,8,9,d] ∧ ((d=0 ∧ c=1) ∨ (d=5 ∧ c=0))
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+13) (by omega)).source_length
  have append (j : Nat) (hj : j<4) : Q.take (j+1)=Q.take j++[a j] := by
    exact take_succ_getD Q j (by omega)
  have bulk : (leftRow (b+13)).getD (cut (b+13)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head : a 0=8 :=
    (caps_head_bulk_except45 width rows hc (b+13) (by omega) (by omega)).trans bulk
  have hprefix : Q.take 4=[8,a 1,a 2,a 3] := by
    rw [append 3 (by decide),append 2 (by decide),
      append 1 (by decide),append 0 (by decide)]
    change [a 0,a 1,a 2,a 3]=[8,a 1,a 2,a 3]
    rw [head]
  have he := caps_window_partial_edge width rows hc b hb
    13 (by decide) 4 (by decide) hw4
  change partialEdgeB 13 (Q.take 4) (Z.take 4) c=true at he
  rw [hprefix,h14] at he
  have g := partial_bounds _ _ _ _ he
  have out := stationary_output 13 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 9+(8+(a 1+(a 2+(a 3+c)/10)/10)/10)%10=17 at e1
  change (a 1)%10+(a 1+(a 2+(a 3+c)/10)/10)%10=16 at e2
  change (a 2+(a 1)/10)%10+(a 2+(a 3+c)/10)%10=18 at e3
  change (a 3+(a 2+(a 1)/10)/10)%10+(a 3+c)%10=z at e4
  have v := phase13_sixteen_eighteen_pair _ _ _ _ z
    (g.1 _ (by simp)) (g.1 _ (by simp)) (g.1 _ (by simp)) g.2 hz
    e1 e2 e3 e4
  refine ⟨a 3,?_,?_⟩
  · rw [hprefix,v.1,v.2.1]
  · rcases v.2.2 with ⟨_,hd,hc4⟩ | ⟨_,hd,hc4⟩
    · exact Or.inl ⟨hd,hc4⟩
    · exact Or.inr ⟨hd,hc4⟩

private theorem caps_thirteen_eight_eight_nine_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (d : Nat) (hd : d=0 ∨ d=5)
    (h13 : (rows.getD (b+13) []).take 4=[8,8,9,d])
    (hcarry : d=5 → highCarry (b+13) (rows.getD (b+13) []) 4=0) : False := by
  let Q := rows.getD (b+12) []
  let Z := rows.getD (b+13) []
  let a (j : Nat) := Q.getD j 0
  let c := highCarry (b+12) Q 5
  change Z.take 4=[8,8,9,d] at h13
  change d=5 → highCarry (b+13) Z 4=0 at hcarry
  have hw6 := caps_width_six width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+12) (by omega)).source_length
  have append (j : Nat) (hj : j<5) : Q.take (j+1)=Q.take j++[a j] := by
    exact take_succ_getD Q j (by omega)
  have bulk : (leftRow (b+12)).getD (cut (b+12)%20) 0=3 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head : a 0=3 :=
    (caps_head_bulk_except45 width rows hc (b+12) (by omega) (by omega)).trans bulk
  have hprefix : Q.take 5=[3,a 1,a 2,a 3,a 4] := by
    rw [append 4 (by decide),append 3 (by decide),append 2 (by decide),
      append 1 (by decide),append 0 (by decide)]
    change [a 0,a 1,a 2,a 3,a 4]=[3,a 1,a 2,a 3,a 4]
    rw [head]
  have he := caps_window_partial_edge width rows hc b hb
    12 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 12 (Q.take 5) (Z.take 4) c=true at he
  rw [hprefix,h13] at he
  have g := partial_bounds _ _ _ _ he
  have b1 : a 1≤18 := g.1 _ (by simp)
  have b2 : a 2≤18 := g.1 _ (by simp)
  have b3 : a 3≤18 := g.1 _ (by simp)
  have b4 : a 4≤18 := g.1 _ (by simp)
  have bc : c≤1 := g.2
  have bh4 : (a 4+c)/10≤1 := by omega
  have bh3 : (a 3+(a 4+c)/10)/10≤1 := by omega
  have bh2 : (a 2+(a 3+(a 4+c)/10)/10)/10≤1 := by omega
  have bl2 : (a 1)/10≤1 := by omega
  have bl3 : (a 2+(a 1)/10)/10≤1 := by omega
  have out := moving_output 12 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (a 1)%10+(3+(a 1+(a 2+(a 3+(a 4+c)/10)/10)/10)/10)%10=8 at e1
  change (a 2+(a 1)/10)%10+(a 1+(a 2+(a 3+(a 4+c)/10)/10)/10)%10=8 at e2
  change (a 3+(a 2+(a 1)/10)/10)%10+(a 2+(a 3+(a 4+c)/10)/10)%10=9 at e3
  change (a 4+(a 3+(a 2+(a 1)/10)/10)/10)%10+(a 3+(a 4+c)/10)%10=d at e4
  have d2 := phase12_five_fourteen _ _ b1 bh2 e1
  have d3 := phase12_eight_domain _ _ _ d2 b2 bh3 e2
  have d4 := phase12_nine_domain _ _ _ _ d3 b3 bl2 bh4 e3
  have last := phase12_zero_five_corner _ _ _ _ _ d4 b4 bl3 bc hd e4
  have actual12 : edgeB width (b+12) Q Z=true := by
    have h := caps_edge width rows hc (b+12) (by omega)
    have next : (b+12+1)%240=b+13 := by omega
    rw [next] at h
    exact h
  have ports : leftLow (b+12) (cut (b+12))=0 ∧
      clock (b+12)=1 ∧ advance (b+12)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have source_low : lowCarry (b+12) Q 5=1 := by
    unfold lowCarry
    rw [hprefix,ports.1,last.2.1,last.2.2.1]
    change (9+(15+(a 2+(a 1)/10)/10)/10)/10=1
    omega
  exact MovingNineTail.moving_nine_tail_impossible
    width (b+12) (b+13) Q Z 5 actual12
    ports.2.1 ports.2.2 (by decide) (by omega)
    last.2.2.1 source_low last.2.2.2 (hcarry last.1)

/-- The original16 four-prefix [17,11,14,1] contradicts the same moving12 edge. -/
theorem caps_phase16_eleven_fourteen_one_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h16 : (rows.getD (b+16) []).take 4=[17,11,14,1]) : False := by
  obtain ⟨z,hz,h14⟩ := caps_sixteen_one_prior14 width rows hc b hb h16
  obtain ⟨d,h13,hd⟩ := caps_fourteen_one_ten_prior13 width rows hc b hb z hz h14
  have dom : d=0 ∨ d=5 := by
    rcases hd with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have target : d=5 → highCarry (b+13) (rows.getD (b+13) []) 4=0 := by
    intro hfive
    rcases hd with h | h
    · omega
    · exact h.2
  exact caps_thirteen_eight_eight_nine_impossible width rows hc b hb d dom h13 target

#print axioms caps_phase16_eleven_fourteen_one_impossible

end W20ScalarT240.Terminal16ElevenFourteenOneCut
