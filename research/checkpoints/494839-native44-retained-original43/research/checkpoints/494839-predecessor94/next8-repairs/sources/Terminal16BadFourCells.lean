import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

namespace W20ScalarT240.Terminal16BadFourCells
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

private theorem phase15_two_fourteen_ten_inverse (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=2)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=14)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=10) :
    p=11 ∧ q=6 ∧ r=15 ∧ c=0 := by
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
  change r%10+(r+c)%10=10 at hfourth
  have hrlarge : 10≤r := by
    by_cases hr9 : r=9
    · subst r
      omega
    · omega
  have hrmod : r%10=r-10 := by omega
  have hrcmod : (r+c)%10=r+c-10 := by omega
  rw [hrmod,hrcmod] at hfourth
  exact ⟨rfl,rfl,by omega,by omega⟩

private theorem phase15_eleven_five_one_inverse (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=11)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=5)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=1) :
    p=15 ∧ q=12 ∧ r=0 ∧ c=0 := by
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
  change (r+1)%10+(r+c)%10=1 at hfourth
  have hsmall : r+c<10 := by omega
  have hlow : r+1<10 := by
    by_cases hr9 : r=9
    · subst r
      omega
    · omega
  rw [Nat.mod_eq_of_lt hlow,Nat.mod_eq_of_lt hsmall] at hfourth
  exact ⟨rfl,rfl,by omega,by omega⟩

private theorem phase14_eleven_six_fifteen_impossible (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hsecond : (p+1)%10+(17+(p+(q+(r+c)/10)/10)/10)%10=11)
    (hthird : (q+(p+1)/10)%10+(p+(q+(r+c)/10)/10)%10=6)
    (hfourth : (r+(q+(p+1)/10)/10)%10+(q+(r+c)/10)%10=15) :
    False := by
  have hrc : (r+c)/10≤1 := by omega
  have hqc : (q+(r+c)/10)/10≤1 := by omega
  have pdom := phase14_seventeen_to_eleven p ((q+(r+c)/10)/10) hp hqc hsecond
  have qdom : q=3 ∨ q=12 := by
    clear hfourth
    rcases pdom with rfl | rfl
    · change q%10+(3+(q+(r+c)/10)/10)%10=6 at hthird
      have hmod : (3+(q+(r+c)/10)/10)%10=3+(q+(r+c)/10)/10 := by omega
      rw [hmod] at hthird
      have bits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
      rcases bits with bit | bit <;> rw [bit] at hthird <;> omega
    · change (q+1)%10+(12+(q+(r+c)/10)/10)%10=6 at hthird
      have hmod : (12+(q+(r+c)/10)/10)%10=2+(q+(r+c)/10)/10 := by omega
      rw [hmod] at hthird
      have bits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
      rcases bits with bit | bit <;> rw [bit] at hthird <;> omega
  have high_le : (q+(r+c)/10)%10≤4 := by
    rcases qdom with rfl | rfl <;> omega
  have low_lt : (r+(q+(p+1)/10)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  omega

private theorem phase14_fifteen_twelve_zero_impossible (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hsecond : (p+1)%10+(17+(p+(q+(r+c)/10)/10)/10)%10=15)
    (hthird : (q+(p+1)/10)%10+(p+(q+(r+c)/10)/10)%10=12)
    (hfourth : (r+(q+(p+1)/10)/10)%10+(q+(r+c)/10)%10=0) :
    False := by
  have hrc : (r+c)/10≤1 := by omega
  have hqc : (q+(r+c)/10)/10≤1 := by omega
  have pdom : p=7 ∨ p=16 := by
    clear hthird hfourth
    have bits : (p+(q+(r+c)/10)/10)/10=0 ∨
        (p+(q+(r+c)/10)/10)/10=1 := by omega
    rcases bits with bit | bit
    · rw [bit] at hsecond
      change (p+1)%10+7=15 at hsecond
      exact Or.inl (by omega)
    · rw [bit] at hsecond
      change (p+1)%10+8=15 at hsecond
      exact Or.inr (by omega)
  have qdom : q=5 ∨ q=14 := by
    clear hfourth
    rcases pdom with rfl | rfl
    · change q%10+(7+(q+(r+c)/10)/10)%10=12 at hthird
      have hmod : (7+(q+(r+c)/10)/10)%10=7+(q+(r+c)/10)/10 := by omega
      rw [hmod] at hthird
      have bits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
      rcases bits with bit | bit <;> rw [bit] at hthird <;> omega
    · change (q+1)%10+(16+(q+(r+c)/10)/10)%10=12 at hthird
      have hmod : (16+(q+(r+c)/10)/10)%10=6+(q+(r+c)/10)/10 := by omega
      rw [hmod] at hthird
      have bits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
      rcases bits with bit | bit <;> rw [bit] at hthird <;> omega
  have high_ge : 4≤(q+(r+c)/10)%10 := by
    rcases qdom with rfl | rfl <;> omega
  omega

/-- Two original16 four-cell profiles contradict the SAME actual14/15 edges. -/
theorem caps_phase16_bad_four_cells_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (x y z : Nat)
    (h16 : (rows.getD (b+16) []).take 4=[17,x,y,z])
    (hbad : (x=2 ∧ y=14 ∧ z=10) ∨ (x=11 ∧ y=5 ∧ z=1)) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 16).take 4=[17,x,y,z] at h16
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
  have p14 : (Q 14).take 4=[17,a 14 1,a 14 2,a 14 3] := by
    rw [append 14 (by decide) 3 (by decide),append 14 (by decide) 2 (by decide),
      append 14 (by decide) 1 (by decide),append 14 (by decide) 0 (by decide)]
    change [a 14 0,a 14 1,a 14 2,a 14 3]=[17,a 14 1,a 14 2,a 14 3]
    rw [head14]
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
  have first15 := congrArg (fun P : List Nat => P.getD 0 0) out15
  have second15 := congrArg (fun P : List Nat => P.getD 1 0) out15
  have third15 := congrArg (fun P : List Nat => P.getD 2 0) out15
  have fourth15 := congrArg (fun P : List Nat => P.getD 3 0) out15
  change 8+(8+(a 15 1+(a 15 2+(a 15 3+c 15 4)/10)/10)/10)%10=17 at first15
  change (a 15 1)%10+(a 15 1+(a 15 2+(a 15 3+c 15 4)/10)/10)%10=x at second15
  change (a 15 2+(a 15 1)/10)%10+(a 15 2+(a 15 3+c 15 4)/10)%10=y at third15
  change (a 15 3+(a 15 2+(a 15 1)/10)/10)%10+(a 15 3+c 15 4)%10=z at fourth15
  have prior15 : (Q 15).take 4=[8,11,6,15] ∨ (Q 15).take 4=[8,15,12,0] := by
    rcases hbad with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · have v := phase15_two_fourteen_ten_inverse _ _ _ _
        (g15.1 _ (by simp)) (g15.1 _ (by simp)) (g15.1 _ (by simp)) g15.2
        first15 second15 third15 fourth15
      left
      rw [p15,v.1,v.2.1,v.2.2.1]
    · have v := phase15_eleven_five_one_inverse _ _ _ _
        (g15.1 _ (by simp)) (g15.1 _ (by simp)) (g15.1 _ (by simp)) g15.2
        first15 second15 third15 fourth15
      right
      rw [p15,v.1,v.2.1,v.2.2.1]
  have e14 := caps_window_partial_edge width rows hc b hb
    14 (by decide) 4 (by decide) hw4
  change partialEdgeB 14 ((Q 14).take 4) ((Q 15).take 4) (c 14 4)=true at e14
  rw [p14] at e14
  have g14 := partial_bounds _ _ _ _ e14
  have out14 := stationary_output 14 _ _ _ (by decide) e14
  rcases prior15 with oldA | oldB
  · rw [oldA] at out14
    have second14 := congrArg (fun P : List Nat => P.getD 1 0) out14
    have third14 := congrArg (fun P : List Nat => P.getD 2 0) out14
    have fourth14 := congrArg (fun P : List Nat => P.getD 3 0) out14
    change (a 14 1+1)%10+(17+(a 14 1+(a 14 2+(a 14 3+c 14 4)/10)/10)/10)%10=11 at second14
    change (a 14 2+(a 14 1+1)/10)%10+(a 14 1+(a 14 2+(a 14 3+c 14 4)/10)/10)%10=6 at third14
    change (a 14 3+(a 14 2+(a 14 1+1)/10)/10)%10+(a 14 2+(a 14 3+c 14 4)/10)%10=15 at fourth14
    exact phase14_eleven_six_fifteen_impossible _ _ _ _
      (g14.1 _ (by simp)) (g14.1 _ (by simp)) (g14.1 _ (by simp)) g14.2
      second14 third14 fourth14
  · rw [oldB] at out14
    have second14 := congrArg (fun P : List Nat => P.getD 1 0) out14
    have third14 := congrArg (fun P : List Nat => P.getD 2 0) out14
    have fourth14 := congrArg (fun P : List Nat => P.getD 3 0) out14
    change (a 14 1+1)%10+(17+(a 14 1+(a 14 2+(a 14 3+c 14 4)/10)/10)/10)%10=15 at second14
    change (a 14 2+(a 14 1+1)/10)%10+(a 14 1+(a 14 2+(a 14 3+c 14 4)/10)/10)%10=12 at third14
    change (a 14 3+(a 14 2+(a 14 1+1)/10)/10)%10+(a 14 2+(a 14 3+c 14 4)/10)%10=0 at fourth14
    exact phase14_fifteen_twelve_zero_impossible _ _ _ _
      (g14.1 _ (by simp)) (g14.1 _ (by simp)) (g14.1 _ (by simp)) g14.2
      second14 third14 fourth14

#print axioms caps_phase16_bad_four_cells_impossible

end W20ScalarT240.Terminal16BadFourCells
