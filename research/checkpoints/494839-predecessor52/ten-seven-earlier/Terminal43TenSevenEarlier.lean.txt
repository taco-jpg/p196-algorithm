import P196.W20ScalarT240.Terminal40ZeroThird
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.ExceptionalPrefix

/-! The same original43 prefix [11,10,7,3,10] fixes its earlier40..42 history.
The original private inverse calculations are preserved from root's partial
22d77e13. List, physical and initial-second projections are credited copies of
Terminal43TenSixHistory04e5a291. Only the same original-row prefix observations
and their actual normalization suffix carries are composed here.
SOURCE ONLY: compilation, official replay and endpoint audit are pending. -/
namespace W20ScalarT240.Terminal43TenSevenEarlier
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem phase40_case_a_fifth_upper (p q f c : Nat) (dst : List Nat)
    (hp : p≤18) (hf : f≤18) (hc : c≤1) (hq : q=3 ∨ q=12)
    (he : partialEdgeB 40 [2,0,3,p,q,f] dst c=true) :
    dst.getD 4 0≤13 := by
  have h := congrArg (fun P : List Nat => P.getD 4 0)
    (moving_output 40 _ _ _ (by decide) he)
  change (f+(q+p/10)/10)%10+(q+(f+c)/10)%10=dst.getD 4 0 at h
  have hpbit : p/10≤1 := by omega
  have hbit : (f+c)/10≤1 := by omega
  have hlo : (f+(q+p/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hq with hq3 | hq12
  · rw [hq3] at h hlo
    have hhi : (3+(f+c)/10)%10≤4 := by omega
    omega
  · rw [hq12] at h hlo
    have hhi : (12+(f+c)/10)%10≤3 := by omega
    omega

private theorem phase40_case_b_fifth_upper (p q f c : Nat) (dst : List Nat)
    (hp : p≤18) (hf : f≤18) (hc : c≤1) (hq : q=7 ∨ q=16)
    (he : partialEdgeB 40 [2,0,7,p,q,f] dst c=true) :
    dst.getD 4 0≤17 := by
  have h := congrArg (fun P : List Nat => P.getD 4 0)
    (moving_output 40 _ _ _ (by decide) he)
  change (f+(q+p/10)/10)%10+(q+(f+c)/10)%10=dst.getD 4 0 at h
  have hpbit : p/10≤1 := by omega
  have hbit : (f+c)/10≤1 := by omega
  have hlo : (f+(q+p/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hq with hq7 | hq16
  · rw [hq7] at h hlo
    have hhi : (7+(f+c)/10)%10≤8 := by omega
    omega
  · rw [hq16] at h hlo
    have hhi : (16+(f+c)/10)%10≤7 := by omega
    omega

private theorem phase41_case_a_fifth_lower (w c y : Nat)
    (hw : w≤18) (hc : c≤1) (hy : y=8 ∨ y=17)
    (he : partialEdgeB 41 [2,3,5,5,w] [4,6,10,11,y] c=true) :
    14≤w := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 5+(5+(w+c)/10)%10=11 at h3
  change w%10+(w+c)%10=y at h4
  have hbit : (w+c)/10≤1 := by omega
  have hone : (w+c)/10=1 := by omega
  rcases hy with hy8 | hy17 <;> omega

private theorem phase41_case_b_fifth (w c y : Nat)
    (hw : w≤18) (hc : c≤1) (hy : y=8 ∨ y=17)
    (he : partialEdgeB 41 [2,7,10,10,w] [4,15,1,2,y] c=true) :
    (w=13 ∧ c=1 ∧ y=8) ∨ (w=18 ∧ c=0 ∧ y=17) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 1+(10+(w+c)/10)%10=2 at h3
  change (w+1)%10+(w+c)%10=y at h4
  have hbit : (w+c)/10≤1 := by omega
  have hone : (w+c)/10=1 := by omega
  rcases hy with hy8 | hy17
  · exact Or.inl ⟨by omega,by omega,hy8⟩
  · exact Or.inr ⟨by omega,by omega,hy17⟩

private theorem phase42_case_a_fifth (y c : Nat)
    (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,6,10,11,y] [11,10,7,3,10] c=true) :
    y=8 ∨ y=17 := by
  have h := congrArg (fun P : List Nat => P.getD 4 0)
    (stationary_output 42 _ _ _ (by decide) he)
  change (y+1)%10+(11+(y+c)/10)%10=10 at h
  have hbit : (y+c)/10≤1 := by omega
  omega

private theorem phase42_case_b_fifth (y c : Nat)
    (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,15,1,2,y] [11,10,7,3,10] c=true) :
    y=8 ∨ y=17 := by
  have h := congrArg (fun P : List Nat => P.getD 4 0)
    (stationary_output 42 _ _ _ (by decide) he)
  change y%10+(2+(y+c)/10)%10=10 at h
  have hbit : (y+c)/10≤1 := by omega
  omega


/- The next lemmas preserve both source42 second alternatives. These are new
local inverse calculations for output43 third seven, not accepted endpoints. -/
private theorem phase42_ten_seven_choices (a z c : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a,z] [11,10,7] c=true) :
    (a=6 ∨ a=15) ∧ (z=1 ∨ z=10) := by
  have out := stationary_output 42 _ _ _ (by decide) he
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change a%10+(4+(a+(z+c)/10)/10)%10=10 at h1
  change (z+a/10)%10+(a+(z+c)/10)%10=7 at h2
  have hc2 : (z+c)/10≤1 := by omega
  have hc1 : (a+(z+c)/10)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 4+(a+(z+c)/10)/10<10 by omega)] at h1
  have ha' : a=6 ∨ a=15 := by omega
  refine ⟨ha',?_⟩
  rcases ha' with rfl | rfl <;> omega

private theorem phase41_three_case_a (z c y : Nat)
    (hz : z≤18) (hc : c≤1) (hy : y=1 ∨ y=10)
    (he : partialEdgeB 41 [2,3,z] [4,6,y] c=true) :
    (z=0 ∧ c=1 ∧ y=1) ∨ (z=5 ∧ c=0 ∧ y=10) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 3+(3+(z+c)/10)%10=6 at h1
  change z%10+(z+c)%10=y at h2
  have hbit : (z+c)/10≤1 := by omega
  have hzero : (z+c)/10=0 := by omega
  rcases hy with hy1 | hy10
  · exact Or.inl ⟨by omega,by omega,hy1⟩
  · exact Or.inr ⟨by omega,by omega,hy10⟩

private theorem phase41_three_case_bc (z c y : Nat)
    (hz : z≤18) (hc : c≤1) (hy : y=1 ∨ y=10)
    (he : partialEdgeB 41 [2,7,z] [4,15,y] c=true) :
    (z=10 ∧ c=1 ∧ y=1) ∨ (z=15 ∧ c=0 ∧ y=10) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 7+(7+(z+c)/10)%10=15 at h1
  change z%10+(z+c)%10=y at h2
  have hbit : (z+c)/10≤1 := by omega
  have hone : (z+c)/10=1 := by omega
  rcases hy with hy1 | hy10
  · exact Or.inl ⟨by omega,by omega,hy1⟩
  · exact Or.inr ⟨by omega,by omega,hy10⟩

private theorem phase40_case_a_third_inverse (p c : Nat)
    (hp : p≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,3,p] [2,3,5] c=true) :
    p=2 ∨ p=11 := by
  have h := congrArg (fun P : List Nat => P.getD 2 0)
    (moving_output 40 _ _ _ (by decide) he)
  change p%10+(3+(p+c)/10)%10=5 at h
  have hbit : (p+c)/10≤1 := by omega
  omega

private theorem phase40_case_bc_third_inverse (p c y : Nat)
    (hp : p≤18) (hc : c≤1) (hy : y=10 ∨ y=15)
    (he : partialEdgeB 40 [2,0,7,p] [2,7,y] c=true) :
    (y=10 ∧ (p=3 ∨ p=12)) ∨ (y=15 ∧ (p=8 ∨ p=17)) := by
  have h := congrArg (fun P : List Nat => P.getD 2 0)
    (moving_output 40 _ _ _ (by decide) he)
  change p%10+(7+(p+c)/10)%10=y at h
  have hbit : (p+c)/10≤1 := by omega
  rcases hy with hy10 | hy15
  · refine Or.inl ⟨hy10,?_⟩
    rw [hy10] at h
    omega
  · refine Or.inr ⟨hy15,?_⟩
    rw [hy15] at h
    omega

private theorem phase42_case_a_fourth (d c : Nat)
    (hd : d≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,6,10,d] [11,10,7,3] c=true) :
    d=2 ∨ d=11 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (stationary_output 42 _ _ _ (by decide) he)
  change (d+1)%10+(10+(d+c)/10)%10=3 at h
  have hbit : (d+c)/10≤1 := by omega
  omega

private theorem phase42_case_b_fourth (d c : Nat)
    (hd : d≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,15,1,d] [11,10,7,3] c=true) :
    d=2 ∨ d=11 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (stationary_output 42 _ _ _ (by decide) he)
  change d%10+(1+(d+c)/10)%10=3 at h
  have hbit : (d+c)/10≤1 := by omega
  omega

private theorem phase42_case_c_fourth (d c : Nat)
    (hd : d≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,15,10,d] [11,10,7,3] c=true) :
    d=2 ∨ d=11 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (stationary_output 42 _ _ _ (by decide) he)
  change (d+1)%10+(10+(d+c)/10)%10=3 at h
  have hbit : (d+c)/10≤1 := by omega
  omega

private theorem phase41_case_a_fourth (w c d : Nat)
    (hw : w≤18) (hc : c≤1) (hd : d=2 ∨ d=11)
    (he : partialEdgeB 41 [2,3,5,w] [4,6,10,d] c=true) :
    (w=1 ∧ c=0 ∧ d=2) ∨ (w=5 ∧ c=1 ∧ d=11) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 5+(5+(w+c)/10)%10=10 at h2
  change w%10+(w+c)%10=d at h3
  have hbit : (w+c)/10≤1 := by omega
  have hzero : (w+c)/10=0 := by omega
  rcases hd with hd2 | hd11
  · exact Or.inl ⟨by omega,by omega,hd2⟩
  · exact Or.inr ⟨by omega,by omega,hd11⟩

private theorem phase41_case_b_fourth (w c d : Nat)
    (hw : w≤18) (hc : c≤1) (hd : d=2 ∨ d=11)
    (he : partialEdgeB 41 [2,7,10,w] [4,15,1,d] c=true) :
    (w=10 ∧ c=1 ∧ d=2) ∨ (w=15 ∧ c=0 ∧ d=11) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (10+(w+c)/10)%10=1 at h2
  change (w+1)%10+(w+c)%10=d at h3
  have hbit : (w+c)/10≤1 := by omega
  have hone : (w+c)/10=1 := by omega
  rcases hd with hd2 | hd11
  · exact Or.inl ⟨by omega,by omega,hd2⟩
  · exact Or.inr ⟨by omega,by omega,hd11⟩

private theorem phase41_case_c_fourth (w c d : Nat)
    (hw : w≤18) (hc : c≤1) (hd : d=2 ∨ d=11)
    (he : partialEdgeB 41 [2,7,15,w] [4,15,10,d] c=true) :
    (w=0 ∧ c=1 ∧ d=2) ∨ (w=5 ∧ c=0 ∧ d=11) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 5+(15+(w+c)/10)%10=10 at h2
  change (w+1)%10+(w+c)%10=d at h3
  have hbit : (w+c)/10≤1 := by omega
  have hzero : (w+c)/10=0 := by omega
  rcases hd with hd2 | hd11
  · exact Or.inl ⟨by omega,by omega,hd2⟩
  · exact Or.inr ⟨by omega,by omega,hd11⟩

private theorem phase40_case_b_fourth_upper (p q c : Nat) (dst : List Nat)
    (hq : q≤18) (hc : c≤1) (hp : p=3 ∨ p=12)
    (he : partialEdgeB 40 [2,0,7,p,q] dst c=true) :
    dst.getD 3 0≤13 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 40 _ _ _ (by decide) he)
  change (q+p/10)%10+(p+(q+c)/10)%10=dst.getD 3 0 at h
  have hbit : (q+c)/10≤1 := by omega
  have hlo : (q+p/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hp with hp3 | hp12
  · rw [hp3] at h hlo
    have hhi : (3+(q+c)/10)%10≤4 := by omega
    omega
  · rw [hp12] at h hlo
    have hhi : (12+(q+c)/10)%10≤3 := by omega
    omega

private theorem phase40_case_c_fourth_lower (p q c : Nat) (dst : List Nat)
    (hq : q≤18) (hc : c≤1) (hp : p=8 ∨ p=17)
    (he : partialEdgeB 40 [2,0,7,p,q] dst c=true) :
    7≤dst.getD 3 0 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 40 _ _ _ (by decide) he)
  change (q+p/10)%10+(p+(q+c)/10)%10=dst.getD 3 0 at h
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with hp8 | hp17
  · rw [hp8] at h
    have hhi : 8≤(8+(q+c)/10)%10 := by omega
    omega
  · rw [hp17] at h
    have hhi : 7≤(17+(q+c)/10)%10 := by omega
    omega

private theorem phase40_case_a_one_tail (p q c : Nat)
    (hq : q≤18) (hc : c≤1) (hp : p=2 ∨ p=11)
    (he : partialEdgeB 40 [2,0,3,p,q] [2,3,5,1] c=true) :
    p=11 ∧ q=9 ∧ c=0 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 40 _ _ _ (by decide) he)
  change (q+p/10)%10+(p+(q+c)/10)%10=1 at h
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with hp2 | hp11
  · rw [hp2] at h
    have hhi : 2≤(2+(q+c)/10)%10 := by omega
    omega
  · rw [hp11] at h
    exact ⟨hp11,by omega,by omega⟩


private theorem phase40_case_a_fourth_inverse (p q c : Nat)
    (hq : q≤18) (hc : c≤1) (hp : p=2 ∨ p=11)
    (he : partialEdgeB 40 [2,0,3,p,q] [2,3,5,5] c=true) :
    q=3 ∨ q=12 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 40 _ _ _ (by decide) he)
  change (q+p/10)%10+(p+(q+c)/10)%10=5 at h
  have hbit : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases hp with hp2 | hp11 <;> rcases hbit with hb0 | hb1
  · simp [hp2,hb0] at h
    omega
  · simp [hp2,hb1] at h
    omega
  · simp [hp11,hb0] at h
    omega
  · simp [hp11,hb1] at h
    omega

private theorem phase40_case_b_fourth_inverse (p q c : Nat)
    (hq : q≤18) (hc : c≤1) (hp : p=3 ∨ p=12)
    (he : partialEdgeB 40 [2,0,7,p,q] [2,7,10,10] c=true) :
    q=7 ∨ q=16 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 40 _ _ _ (by decide) he)
  change (q+p/10)%10+(p+(q+c)/10)%10=10 at h
  have hbit : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases hp with hp3 | hp12 <;> rcases hbit with hb0 | hb1
  · simp [hp3,hb0] at h
    omega
  · simp [hp3,hb1] at h
    omega
  · simp [hp12,hb0] at h
    omega
  · simp [hp12,hb1] at h
    omega

private theorem phase40_case_b_fifth_inverse (p q f c : Nat)
    (hf : f≤18) (hc : c≤1)
    (hp : p=3 ∨ p=12) (hq : q=7 ∨ q=16)
    (he : partialEdgeB 40 [2,0,7,p,q,f] [2,7,10,10,13] c=true) :
    f=6 ∨ f=15 := by
  have h := congrArg (fun P : List Nat => P.getD 4 0)
    (moving_output 40 _ _ _ (by decide) he)
  change (f+(q+p/10)/10)%10+(q+(f+c)/10)%10=13 at h
  have hbit : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
  rcases hp with hp3 | hp12 <;> rcases hq with hq7 | hq16 <;>
    rcases hbit with hb0 | hb1
  · simp [hp3,hq7,hb0] at h
    omega
  · simp [hp3,hq7,hb1] at h
    omega
  · simp [hp3,hq16,hb0] at h
    omega
  · simp [hp3,hq16,hb1] at h
    omega
  · simp [hp12,hq7,hb0] at h
    omega
  · simp [hp12,hq7,hb1] at h
    omega
  · simp [hp12,hq16,hb0] at h
    omega
  · simp [hp12,hq16,hb1] at h
    omega


/- Reused projections from Terminal43TenSixHistory04e5a291. -/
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

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  rw [take_succ_getD Q 1 (by omega),take_succ_getD Q 0 (by omega)] <;> rfl

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem phase41_second_double (a c out : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 41 [2,a] [4,out] c=true) :
    a<10 ∧ out=2*a+c := by
  have hout := stationary_output 41 [2,a] [4,out] c (by decide) he
  have h0 := congrArg (fun P : List Nat => P.getD 0 0) hout
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) hout
  change 2+(2+(a+c)/10)%10=4 at h0
  change a%10+(a+c)%10=out at h1
  have hbit : (a+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 2+(a+c)/10<10 by omega)] at h0
  have hsmall : a+c<10 := by omega
  rw [Nat.mod_eq_of_lt (show a<10 by omega),Nat.mod_eq_of_lt hsmall] at h1
  exact ⟨by omega,by omega⟩

private theorem phase40_second_zero_and_third (a z c out : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,a,z] [2,out] c=true) :
    a=0 ∧ (z≤7 → z=out) := by
  have hout := moving_output 40 [2,a,z] [2,out] c (by decide) he
  have h0 := congrArg (fun P : List Nat => P.getD 0 0) hout
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) hout
  change a%10+(2+(a+(z+c)/10)/10)%10=2 at h0
  change (z+a/10)%10+(a+(z+c)/10)%10=out at h1
  have h2 : (z+c)/10≤1 := by omega
  have h1bit : (a+(z+c)/10)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 2+(a+(z+c)/10)/10<10 by omega)] at h0
  have h10 : (a+(z+c)/10)/10=0 := by omega
  have ha9 : a<10 := by omega
  rw [Nat.mod_eq_of_lt ha9] at h0
  have ha0 : a=0 := by omega
  rw [ha0] at h1
  change z%10+((z+c)/10)%10=out at h1
  refine ⟨ha0,?_⟩
  intro hz7
  have hzc : z+c<10 := by omega
  rw [Nat.div_eq_of_lt hzc,Nat.mod_eq_of_lt (show z<10 by omega)] at h1
  omega

private theorem phase40_third_lower_three (d c target : Nat)
    (hd : d≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,3,d] [2,3,target] c=true) :
    3≤target := by
  have h := congrArg (fun P : List Nat => P.getD 2 0)
    (moving_output 40 [2,0,3,d] [2,3,target] c (by decide) he)
  change d%10+(3+(d+c)/10)%10=target at h
  have hbit : (d+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 3+(d+c)/10<10 by omega)] at h
  omega

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem six_prefix (Q : List Nat) (hQ : 6≤Q.length) :
    Q.take 6=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0,Q.getD 5 0] := by
  rw [take_succ_getD Q 5 (by omega),five_prefix Q (by omega)] <;> rfl

private theorem phase42_case_a_two_fifth (y c : Nat)
    (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,6,10,2,y] [11,10,7,3,10] c=true) :
    y=8 ∨ y=17 := by
  have h := congrArg (fun P : List Nat => P.getD 4 0)
    (stationary_output 42 _ _ _ (by decide) he)
  change y%10+(2+(y+c)/10)%10=10 at h
  have hbits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  rcases hbits with hbit | hbit <;> simp [hbit] at h <;> omega

private theorem phase41_case_a_one_fifth_upper (w c y : Nat)
    (hw : w≤18) (hc : c≤1) (hy : y=8 ∨ y=17)
    (he : partialEdgeB 41 [2,3,5,1,w] [4,6,10,2,y] c=true) :
    w≤8 := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 1+(1+(w+c)/10)%10=2 at h3
  change w%10+(w+c)%10=y at h4
  have hbits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have hzero : (w+c)/10=0 := by
    rcases hbits with hbit | hbit
    · exact hbit
    · simp [hbit] at h3
  have hsmall : w+c<10 := by omega
  rw [Nat.mod_eq_of_lt (show w<10 by omega),Nat.mod_eq_of_lt hsmall] at h4
  rcases hy with hy8 | hy17 <;> omega

private theorem phase40_case_a_one_fifth_lower (f c w : Nat)
    (hf : f≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,3,11,9,f] [2,3,5,1,w] c=true) :
    9≤w := by
  have out := moving_output 40 _ _ _ (by decide) he
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change (9+1)%10+(11+(9+(f+c)/10)/10)%10=1 at h3
  change (f+1)%10+(9+(f+c)/10)%10=w at h4
  have hbits : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
  rcases hbits with hbit | hbit
  · rw [hbit] at h4
    change (f+1)%10+9=w at h4
    omega
  · simp [hbit] at h3

/-- The same original43 five-prefix fixes the earlier41/42 prefixes and
restricts all three deeper cells of the same actual40 six-prefix. -/
theorem caps_phase43_ten_seven_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 5=[11,10,7,3,10]) :
    (rows.getD (b+41) []).take 5=[2,7,10,10,13] ∧
    highCarry (b+41) (rows.getD (b+41) []) 5=1 ∧
    (rows.getD (b+42) []).take 5=[4,15,1,2,8] ∧
    ∃ p q f : Nat,
      (rows.getD (b+40) []).take 6=[2,0,7,p,q,f] ∧
      (p=3 ∨ p=12) ∧ (q=7 ∨ q=16) ∧ (f=6 ∨ f=15) := by
  let Q (j : Nat) := rows.getD (b+j) []
  let a (j : Nat) := (Q j).getD 1 0
  let z (j : Nat) := (Q j).getD 2 0
  let d (j : Nat) := (Q j).getD 3 0
  let y (j : Nat) := (Q j).getD 4 0
  let f (j : Nat) := (Q j).getD 5 0
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  change (Q 43).take 5=[11,10,7,3,10] at h43
  have h43three : (Q 43).take 3=[11,10,7] := by
    have h := congrArg (fun P : List Nat => P.take 3) h43
    simpa only [List.take_take] using h
  have h43four : (Q 43).take 4=[11,10,7,3] := by
    have h := congrArg (fun P : List Nat => P.take 4) h43
    simpa only [List.take_take] using h
  have hw6 := caps_width_six width rows hc
  have hw2 : 2≤width := by omega
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤43) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  have hhead (j : Nat) (hj0 : 40≤j) (hj1 : j≤42) :
      (Q j).getD 0 0=(leftRow (b+j)).getD (cut (b+j)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+j)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+40)).getD (cut (b+40)%20) 0=2 ∧
      (leftRow (b+41)).getD (cut (b+41)%20) 0=2 ∧
      (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have h40 := (hhead 40 (by decide) (by decide)).trans ports.1
  have h41 := (hhead 41 (by decide) (by decide)).trans ports.2.1
  have h42 := (hhead 42 (by decide) (by decide)).trans ports.2.2
  have p2 (j h : Nat) (hj : j≤43) (hh : (Q j).getD 0 0=h) :
      (Q j).take 2=[h,a j] := by
    have hp := two_prefix (Q j) (by have := hlen j hj; omega)
    change (Q j).take 2=[(Q j).getD 0 0,a j] at hp
    rw [hh] at hp
    exact hp
  have p3 (j h : Nat) (hj : j≤43) (hh : (Q j).getD 0 0=h) :
      (Q j).take 3=[h,a j,z j] := by
    have hp := three_prefix (Q j) (by have := hlen j hj; omega)
    change (Q j).take 3=[(Q j).getD 0 0,a j,z j] at hp
    rw [hh] at hp
    exact hp
  have p4 (j h : Nat) (hj : j≤43) (hh : (Q j).getD 0 0=h) :
      (Q j).take 4=[h,a j,z j,d j] := by
    have hp := four_prefix (Q j) (by have := hlen j hj; omega)
    change (Q j).take 4=[(Q j).getD 0 0,a j,z j,d j] at hp
    rw [hh] at hp
    exact hp
  have p5 (j h : Nat) (hj : j≤43) (hh : (Q j).getD 0 0=h) :
      (Q j).take 5=[h,a j,z j,d j,y j] := by
    have hp := five_prefix (Q j) (by have := hlen j hj; omega)
    change (Q j).take 5=[(Q j).getD 0 0,a j,z j,d j,y j] at hp
    rw [hh] at hp
    exact hp
  have p6 (j h : Nat) (hj : j≤43) (hh : (Q j).getD 0 0=h) :
      (Q j).take 6=[h,a j,z j,d j,y j,f j] := by
    have hp := six_prefix (Q j) (by have := hlen j hj; omega)
    change (Q j).take 6=[(Q j).getD 0 0,a j,z j,d j,y j,f j] at hp
    rw [hh] at hp
    exact hp
  have observe40 (k : Nat) (hk : 0<k) (hkw : k≤width) :
      partialEdgeB 40 ((Q 40).take k) ((Q 41).take (k-1)) (c 40 k)=true := by
    have h := caps_window_partial_edge width rows hc b hb 40 (by decide) k hk hkw
    change partialEdgeB 40 ((Q 40).take k) ((Q 41).take (k-1)) (c 40 k)=true at h
    exact h
  have observe41 (k : Nat) (hk : 0<k) (hkw : k≤width) :
      partialEdgeB 41 ((Q 41).take k) ((Q 42).take k) (c 41 k)=true := by
    have h := caps_window_partial_edge width rows hc b hb 41 (by decide) k hk hkw
    change partialEdgeB 41 ((Q 41).take k) ((Q 42).take k) (c 41 k)=true at h
    exact h
  have observe42 (k : Nat) (hk : 0<k) (hkw : k≤width) :
      partialEdgeB 42 ((Q 42).take k) ((Q 43).take k) (c 42 k)=true := by
    have h := caps_window_partial_edge width rows hc b hb 42 (by decide) k hk hkw
    change partialEdgeB 42 ((Q 42).take k) ((Q 43).take k) (c 42 k)=true at h
    exact h
  have e40three := observe40 3 (by decide) hw3
  rw [p3 40 2 (by decide) h40,p2 41 2 (by decide) h41] at e40three
  have e40four := observe40 4 (by decide) hw4
  rw [p4 40 2 (by decide) h40,p3 41 2 (by decide) h41] at e40four
  have e40five := observe40 5 (by decide) hw5
  rw [p5 40 2 (by decide) h40,p4 41 2 (by decide) h41] at e40five
  have e40six := observe40 6 (by decide) hw6
  rw [p6 40 2 (by decide) h40,p5 41 2 (by decide) h41] at e40six
  have e41two := observe41 2 (by decide) hw2
  rw [p2 41 2 (by decide) h41,p2 42 4 (by decide) h42] at e41two
  have e41three := observe41 3 (by decide) hw3
  rw [p3 41 2 (by decide) h41,p3 42 4 (by decide) h42] at e41three
  have e41four := observe41 4 (by decide) hw4
  rw [p4 41 2 (by decide) h41,p4 42 4 (by decide) h42] at e41four
  have e41five := observe41 5 (by decide) hw5
  rw [p5 41 2 (by decide) h41,p5 42 4 (by decide) h42] at e41five
  have e42three := observe42 3 (by decide) hw3
  rw [p3 42 4 (by decide) h42,h43three] at e42three
  have e42four := observe42 4 (by decide) hw4
  rw [p4 42 4 (by decide) h42,h43four] at e42four
  have e42five := observe42 5 (by decide) hw5
  rw [p5 42 4 (by decide) h42,h43] at e42five
  have g40three := partial_bounds 40 _ _ _ e40three
  have g40four := partial_bounds 40 _ _ _ e40four
  have g40five := partial_bounds 40 _ _ _ e40five
  have g40six := partial_bounds 40 _ _ _ e40six
  have g41two := partial_bounds 41 _ _ _ e41two
  have g41three := partial_bounds 41 _ _ _ e41three
  have g41four := partial_bounds 41 _ _ _ e41four
  have g41five := partial_bounds 41 _ _ _ e41five
  have g42three := partial_bounds 42 _ _ _ e42three
  have g42four := partial_bounds 42 _ _ _ e42four
  have g42five := partial_bounds 42 _ _ _ e42five
  have choices42 := phase42_ten_seven_choices (a 42) (z 42) (c 42 3)
    (g42three.1 _ (by simp)) (g42three.1 _ (by simp)) g42three.2 e42three
  have double41 := phase41_second_double (a 41) (c 41 2) (a 42)
    (g41two.1 _ (by simp)) g41two.2 e41two
  obtain ⟨ha400,hz40eq⟩ := phase40_second_zero_and_third
    (a 40) (z 40) (c 40 3) (a 41)
    (g40three.1 _ (by simp)) (g40three.1 _ (by simp)) g40three.2 e40three
  have small40 := Terminal40ZeroThird.caps_phase40_second_zero_third_le_seven
    width rows hc b hb ha400
  change z 40≤7 at small40
  have same40 : z 40=a 41 := hz40eq small40
  rcases choices42.1 with ha426 | ha4215
  · have ha413 : a 41=3 := by have := g41two.2; omega
    have hz403 : z 40=3 := same40.trans ha413
    have e41a3 := e41three
    rw [ha413,ha426] at e41a3
    have third41 := phase41_three_case_a (z 41) (c 41 3) (z 42)
      (g41three.1 _ (by simp)) g41three.2 choices42.2 e41a3
    rcases third41 with ⟨hz410,hc4131,hz421⟩ | ⟨hz415,hc4130,hz4210⟩
    · have e40a4 := e40four
      rw [ha400,hz403,ha413,hz410] at e40a4
      have lower := phase40_third_lower_three (d 40) (c 40 4) 0
        (g40four.1 _ (by simp)) g40four.2 e40a4
      omega
    · have e40a4 := e40four
      rw [ha400,hz403,ha413,hz415] at e40a4
      have pdomain := phase40_case_a_third_inverse (d 40) (c 40 4)
        (g40four.1 _ (by simp)) g40four.2 e40a4
      have e42a4 := e42four
      rw [ha426,hz4210] at e42a4
      have ddomain := phase42_case_a_fourth (d 42) (c 42 4)
        (g42four.1 _ (by simp)) g42four.2 e42a4
      have e41a4 := e41four
      rw [ha413,hz415,ha426,hz4210] at e41a4
      have fourth41 := phase41_case_a_fourth (d 41) (c 41 4) (d 42)
        (g41four.1 _ (by simp)) g41four.2 ddomain e41a4
      rcases fourth41 with ⟨hd411,hc4140,hd422⟩ | ⟨hd415,hc4141,hd4211⟩
      · have e40a5 := e40five
        rw [ha400,hz403,ha413,hz415,hd411] at e40a5
        obtain ⟨hd4011,hy409,hc4050⟩ := phase40_case_a_one_tail
          (d 40) (y 40) (c 40 5) (g40five.1 _ (by simp))
          g40five.2 pdomain e40a5
        have e42a5 := e42five
        rw [ha426,hz4210,hd422] at e42a5
        have ydomain := phase42_case_a_two_fifth (y 42) (c 42 5)
          (g42five.1 _ (by simp)) g42five.2 e42a5
        have e41a5 := e41five
        rw [ha413,hz415,hd411,ha426,hz4210,hd422] at e41a5
        have upper := phase41_case_a_one_fifth_upper (y 41) (c 41 5) (y 42)
          (g41five.1 _ (by simp)) g41five.2 ydomain e41a5
        have e40a6 := e40six
        rw [ha400,hz403,hd4011,hy409,ha413,hz415,hd411] at e40a6
        have lower := phase40_case_a_one_fifth_lower (f 40) (c 40 6) (y 41)
          (g40six.1 _ (by simp)) g40six.2 e40a6
        omega
      · have e40a5 := e40five
        rw [ha400,hz403,ha413,hz415,hd415] at e40a5
        have qdomain := phase40_case_a_fourth_inverse (d 40) (y 40) (c 40 5)
          (g40five.1 _ (by simp)) g40five.2 pdomain e40a5
        have e42a5 := e42five
        rw [ha426,hz4210,hd4211] at e42a5
        have ydomain := phase42_case_a_fifth (y 42) (c 42 5)
          (g42five.1 _ (by simp)) g42five.2 e42a5
        have e41a5 := e41five
        rw [ha413,hz415,hd415,ha426,hz4210,hd4211] at e41a5
        have lower := phase41_case_a_fifth_lower (y 41) (c 41 5) (y 42)
          (g41five.1 _ (by simp)) g41five.2 ydomain e41a5
        have e40a6 := e40six
        rw [ha400,hz403,ha413,hz415,hd415] at e40a6
        have upper := phase40_case_a_fifth_upper (d 40) (y 40) (f 40) (c 40 6)
          [2,3,5,5,y 41] (g40six.1 _ (by simp)) (g40six.1 _ (by simp))
          g40six.2 qdomain e40a6
        change y 41≤13 at upper
        omega
  · have ha417 : a 41=7 := by have := g41two.2; omega
    have hz407 : z 40=7 := same40.trans ha417
    have e41bc3 := e41three
    rw [ha417,ha4215] at e41bc3
    have third41 := phase41_three_case_bc (z 41) (c 41 3) (z 42)
      (g41three.1 _ (by simp)) g41three.2 choices42.2 e41bc3
    rcases third41 with ⟨hz4110,hc4131,hz421⟩ | ⟨hz4115,hc4130,hz4210⟩
    · have e40b4 := e40four
      rw [ha400,hz407,ha417,hz4110] at e40b4
      have pchoices := phase40_case_bc_third_inverse (d 40) (c 40 4) 10
        (g40four.1 _ (by simp)) g40four.2 (Or.inl rfl) e40b4
      have pdomain : d 40=3 ∨ d 40=12 := by
        rcases pchoices with ⟨_,hp⟩ | ⟨hbad,_⟩
        · exact hp
        · omega
      have e42b4 := e42four
      rw [ha4215,hz421] at e42b4
      have ddomain := phase42_case_b_fourth (d 42) (c 42 4)
        (g42four.1 _ (by simp)) g42four.2 e42b4
      have e41b4 := e41four
      rw [ha417,hz4110,ha4215,hz421] at e41b4
      have fourth41 := phase41_case_b_fourth (d 41) (c 41 4) (d 42)
        (g41four.1 _ (by simp)) g41four.2 ddomain e41b4
      have e40b5 := e40five
      rw [ha400,hz407,ha417,hz4110] at e40b5
      have upper4 := phase40_case_b_fourth_upper (d 40) (y 40) (c 40 5)
        [2,7,10,d 41] (g40five.1 _ (by simp)) g40five.2 pdomain e40b5
      change d 41≤13 at upper4
      rcases fourth41 with ⟨hd4110,hc4141,hd422⟩ | ⟨hd4115,hc4140,hd4211⟩
      · rw [hd4110] at e40b5
        have qdomain := phase40_case_b_fourth_inverse (d 40) (y 40) (c 40 5)
          (g40five.1 _ (by simp)) g40five.2 pdomain e40b5
        have e42b5 := e42five
        rw [ha4215,hz421,hd422] at e42b5
        have ydomain := phase42_case_b_fifth (y 42) (c 42 5)
          (g42five.1 _ (by simp)) g42five.2 e42b5
        have e41b5 := e41five
        rw [ha417,hz4110,hd4110,ha4215,hz421,hd422] at e41b5
        have fifth41 := phase41_case_b_fifth (y 41) (c 41 5) (y 42)
          (g41five.1 _ (by simp)) g41five.2 ydomain e41b5
        have e40b6 := e40six
        rw [ha400,hz407,ha417,hz4110,hd4110] at e40b6
        have upper5 := phase40_case_b_fifth_upper (d 40) (y 40) (f 40) (c 40 6)
          [2,7,10,10,y 41] (g40six.1 _ (by simp)) (g40six.1 _ (by simp))
          g40six.2 qdomain e40b6
        change y 41≤17 at upper5
        rcases fifth41 with ⟨hy4113,hc4151,hy428⟩ | ⟨hy4118,hc4150,hy4217⟩
        · rw [hy4113] at e40b6
          have fdomain := phase40_case_b_fifth_inverse (d 40) (y 40) (f 40) (c 40 6)
            (g40six.1 _ (by simp)) g40six.2 pdomain qdomain e40b6
          have final41 : (Q 41).take 5=[2,7,10,10,13] := by
            simpa only [ha417,hz4110,hd4110,hy4113] using p5 41 2 (by decide) h41
          have final42 : (Q 42).take 5=[4,15,1,2,8] := by
            simpa only [ha4215,hz421,hd422,hy428] using p5 42 4 (by decide) h42
          have final40 : (Q 40).take 6=[2,0,7,d 40,y 40,f 40] := by
            simpa only [ha400,hz407] using p6 40 2 (by decide) h40
          exact ⟨final41,hc4151,final42,
            ⟨d 40,y 40,f 40,final40,pdomain,qdomain,fdomain⟩⟩
        · omega
      · omega
    · have e40c4 := e40four
      rw [ha400,hz407,ha417,hz4115] at e40c4
      have pchoices := phase40_case_bc_third_inverse (d 40) (c 40 4) 15
        (g40four.1 _ (by simp)) g40four.2 (Or.inr rfl) e40c4
      have pdomain : d 40=8 ∨ d 40=17 := by
        rcases pchoices with ⟨hbad,_⟩ | ⟨_,hp⟩
        · omega
        · exact hp
      have e42c4 := e42four
      rw [ha4215,hz4210] at e42c4
      have ddomain := phase42_case_c_fourth (d 42) (c 42 4)
        (g42four.1 _ (by simp)) g42four.2 e42c4
      have e41c4 := e41four
      rw [ha417,hz4115,ha4215,hz4210] at e41c4
      have fourth41 := phase41_case_c_fourth (d 41) (c 41 4) (d 42)
        (g41four.1 _ (by simp)) g41four.2 ddomain e41c4
      have e40c5 := e40five
      rw [ha400,hz407,ha417,hz4115] at e40c5
      have lower := phase40_case_c_fourth_lower (d 40) (y 40) (c 40 5)
        [2,7,15,d 41] (g40five.1 _ (by simp)) g40five.2 pdomain e40c5
      change 7≤d 41 at lower
      rcases fourth41 with ⟨hd410,hc4141,hd422⟩ | ⟨hd415,hc4140,hd4211⟩ <;> omega

#print axioms caps_phase43_ten_seven_earlier_history
end W20ScalarT240.Terminal43TenSevenEarlier
