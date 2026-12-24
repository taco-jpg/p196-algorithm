import P196.W20ScalarT240.Terminal45DHeadNine
import P196.W20ScalarT240.Terminal48D14BackFinite
import P196.W20ScalarT240.WidthSix

/-!
Earlier original D14 history without an actual49 premise.
The accepted caps_width_six theorem supplies the observed sixth cell.
The D head9 four-profile plus SAME moving44 fifth bounds leaves four
actual45 five-prefixes with their actual depth-five suffix carries.
Coordinate/list adapters are credited to D14Back, D5BackFinite and
Terminal45DHeadNine. No census or finite table is generated.
SOURCE ONLY: canonical compilation, replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal48D14Earlier
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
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

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  rw [take_succ_getD Q 2 (by omega),take_succ_getD Q 1 (by omega),
    take_succ_getD Q 0 (by omega)] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j<Q.length) :
    Q.getD j 0=Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j<Q.length) :
    highCarry t Q j=(Q.getD j 0+highCarry t Q (j+1))/10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj,List.reverse_cons,norm_append_eq,
    getD_at Q j hj]
  rfl

private theorem coordinates46 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 46 [9,a,z,x,y] dst c=true) :
    dst.getD 1 0=a%10+(9+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 4 0=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := stationary_output 46 [9,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase46_d_sixteen_predecessor (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 46 [9,a,z,x,y] [13,5,12,14,16] c=true) :
    a=15 ∧ (z=6 ∨ z=15) ∧ (x=8 ∨ x=17) ∧ (y=8 ∨ y=17) := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  have b4 : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  have b3 : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
  have b2 : (z+(x+(y+c)/10)/10)/10=0 ∨
      (z+(x+(y+c)/10)/10)/10=1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates46 a z x y c [13,5,12,14,16] he
  change 5=a%10+(9+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e1
  change 12=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e2
  change 14=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 at e3
  change 16=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 at e4
  have ha15 : a=15 := by omega
  subst a
  have hz' : z=6 ∨ z=15 := by
    rcases b2 with h | h <;> rw [h] at e2 <;> omega
  have hx' : x=8 ∨ x=17 := by
    rcases hz' with rfl | rfl <;> rcases b3 with h | h <;>
      simp [h] at e3 <;> omega
  have hy' : y=8 ∨ y=17 := by
    rcases hz' with rfl | rfl <;> rcases hx' with rfl | rfl <;>
      rcases b4 with h | h <;> simp [h] at e4 <;> omega
  exact ⟨rfl,hz',hx',hy'⟩

private theorem unshifted_fifth_choices (v c y : Nat)
    (hv : v≤18) (hc : c≤1) (hy : y=8 ∨ y=17)
    (he : v%10+(v+c)%10=y) :
    ((v+c)/10=0 → (v=4 ∧ c=0) ∨ (v=8 ∧ c=1)) ∧
    ((v+c)/10=1 → (v=14 ∧ c=0) ∨ (v=18 ∧ c=1)) := by
  constructor
  · intro hq
    rcases hy with rfl | rfl
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  · intro hq
    rcases hy with rfl | rfl
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩

private theorem phase44_three_eight_fifth (z x y c : Nat)
    (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,6,z,x,y] [9,7,3,8] c=true) :
    y=6 ∨ y=15 := by
  have hout := moving_output 44 [3,6,z,x,y] [9,7,3,8] c (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) hout
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) hout
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) hout
  change z%10+(6+(z+(x+(y+c)/10)/10)/10)%10=7 at e1
  change (x+z/10)%10+(z+(x+(y+c)/10)/10)%10=3 at e2
  change (y+(x+z/10)/10)%10+(x+(y+c)/10)%10=8 at e3
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have b3 : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
  have b2 : (z+(x+(y+c)/10)/10)/10=0 ∨
      (z+(x+(y+c)/10)/10)/10=1 := by omega
  have hz' : z=1 ∨ z=10 := by
    rcases b2 with h | h <;> rw [h] at e1 <;> omega
  have hx' : x=2 ∨ x=11 := by
    rcases hz' with rfl | rfl <;> rcases b3 with h | h <;>
      simp [h] at e2 <;> omega
  rcases hx' with rfl | rfl
  · have hl : (2+z/10)/10=0 := by omega
    have hh : (2+(y+c)/10)%10=2+(y+c)/10 := by omega
    rw [hl,hh] at e3
    omega
  · have hl : (11+z/10)/10=1 := by omega
    have hh : (11+(y+c)/10)%10=1+(y+c)/10 := by omega
    rw [hl,hh] at e3
    omega

private theorem phase44_next_fifth_upper (z x y w c : Nat) (dst : List Nat)
    (hy : y=6 ∨ y=15) (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,6,z,x,y,w] dst c=true) :
    dst.getD 4 0≤16 := by
  have hout := moving_output 44 [3,6,z,x,y,w] dst c (by decide) he
  have e := congrArg (fun P : List Nat => P.getD 4 0) hout
  change (w+(y+(x+z/10)/10)/10)%10+(y+(w+c)/10)%10=dst.getD 4 0 at e
  have hbit : (w+c)/10≤1 := by omega
  have hlo : (w+(y+(x+z/10)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hhi : (y+(w+c)/10)%10≤7 := by
    rcases hy with rfl | rfl <;> omega
  omega

/-- Same-row moving44 upper bound for the third3/fourth8 branch. -/
private theorem caps_head_nine_three_eight_fifth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (hw6 : 6≤width) (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h45 : (rows.getD (b+45) []).take 4=[9,7,3,8]) :
    (rows.getD (b+45) []).getD 4 0≤16 := by
  let Q := rows.getD (b+44) []
  let Z := rows.getD (b+45) []
  let a (j : Nat) := Q.getD j 0
  let c (k : Nat) := highCarry (b+44) Q k
  change Z.take 4=[9,7,3,8] at h45
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+44) (by omega)).source_length
  have hhead45 : Z.getD 0 0=9 := by
    have hp := congrArg (fun P : List Nat => P.getD 0 0) h45
    simpa only [getD_take_lt Z 4 0 (by decide)] using hp
  have ha : a 1=6 :=
    (Head45EarlierSeconds.caps_head45_nine_forces_earlier_seconds
      width rows hc b hb hhead45).2.1
  have hhead44 : a 0=3 := by
    have hh := caps_head_bulk_except45 width rows hc (b+44) (by omega) (by omega)
    have hp : (leftRow (b+44)).getD (cut (b+44)%20) 0=3 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact hh.trans hp
  have p5 : Q.take 5=[3,6,a 2,a 3,a 4] := by
    have hp := five_prefix Q (by omega)
    change Q.take 5=[a 0,a 1,a 2,a 3,a 4] at hp
    rw [hhead44,ha] at hp
    exact hp
  have p6 : Q.take 6=[3,6,a 2,a 3,a 4,a 5] := by
    rw [take_succ_getD Q 5 (by omega),p5] <;> rfl
  have e5 := caps_window_partial_edge width rows hc b hb
    44 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 44 (Q.take 5) (Z.take 4) (c 5)=true at e5
  rw [p5,h45] at e5
  have g5 := partial_bounds 44 _ _ _ e5
  have hy := phase44_three_eight_fifth (a 2) (a 3) (a 4) (c 5)
    (g5.1 _ (by simp)) (g5.1 _ (by simp)) (g5.1 _ (by simp)) g5.2 e5
  have e6 := caps_window_partial_edge width rows hc b hb
    44 (by decide) 6 (by decide) hw6
  change partialEdgeB 44 (Q.take 6) (Z.take 5) (c 6)=true at e6
  rw [p6] at e6
  have g6 := partial_bounds 44 _ _ _ e6
  have upper := phase44_next_fifth_upper (a 2) (a 3) (a 4) (a 5) (c 6)
    (Z.take 5) hy (g6.1 _ (by simp)) g6.2 e6
  simpa only [getD_take_lt Z 5 4 (by decide)] using upper

/-- Original D14 fixes the shared47 prefix and preceding46 family,
without the actual49 fifth premise used by the later sixth-branch theorem. -/
theorem caps_phase48_d_fourteen_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,10,14]) :
    let Q (s : Nat) := rows.getD (b+s) []
    6≤width ∧ (Q 47).take 5=[13,5,12,14,16] ∧
      highCarry (b+47) (Q 47) 5=1 ∧
      (Q 46).getD 1 0=15 ∧
      ((Q 46).getD 2 0=6 ∨ (Q 46).getD 2 0=15) ∧
      ((Q 46).getD 3 0=8 ∨ (Q 46).getD 3 0=17) ∧
      ((Q 46).getD 4 0=8 ∨ (Q 46).getD 4 0=17) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 48).take 5=[7,12,5,10,14] at h48
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤48) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p5 (s : Nat) (hs : s≤48) :
      (Q s).take 5=[(Q s).getD 0 0,(Q s).getD 1 0,(Q s).getD 2 0,
        (Q s).getD 3 0,(Q s).getD 4 0] :=
    five_prefix (Q s) (by have := hlen s hs; omega)
  have heads : (Q 46).getD 0 0=9 ∧ (Q 47).getD 0 0=13 := by
    have h46 := caps_head_bulk_except45 width rows hc (b+46) (by omega) (by omega)
    have h47 := caps_head_bulk_except45 width rows hc (b+47) (by omega) (by omega)
    have ports : (leftRow (b+46)).getD (cut (b+46)%20) 0=9 ∧
        (leftRow (b+47)).getD (cut (b+47)%20) 0=13 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact ⟨h46.trans ports.1,h47.trans ports.2⟩
  have e47 := caps_window_partial_edge width rows hc b hb
    47 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 47 ((Q 47).take 5) ((Q 48).take 5) (c 47 5)=true at e47
  rw [p5 47 (by decide),heads.2,h48] at e47
  have g47 := partial_bounds 47 _ _ _ e47
  obtain ⟨ha,hz,hx,hy,hc47⟩ :=
    Terminal48D14Back.phase47_d_fourteen_predecessor
      ((Q 47).getD 1 0) ((Q 47).getD 2 0) ((Q 47).getD 3 0)
      ((Q 47).getD 4 0) (c 47 5)
      (g47.1 _ (by simp)) (g47.1 _ (by simp))
      (g47.1 _ (by simp)) (g47.1 _ (by simp)) g47.2 e47
  have h47 : (Q 47).take 5=[13,5,12,14,16] := by
    rw [p5 47 (by decide),heads.2,ha,hz,hx,hy]
  have e46 := caps_window_partial_edge width rows hc b hb
    46 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 46 ((Q 46).take 5) ((Q 47).take 5) (c 46 5)=true at e46
  rw [p5 46 (by decide),heads.1,h47] at e46
  have g46 := partial_bounds 46 _ _ _ e46
  obtain ⟨ha46,hz46,hx46,hy46⟩ := phase46_d_sixteen_predecessor
    ((Q 46).getD 1 0) ((Q 46).getD 2 0) ((Q 46).getD 3 0)
    ((Q 46).getD 4 0) (c 46 5)
    (g46.1 _ (by simp)) (g46.1 _ (by simp))
    (g46.1 _ (by simp)) (g46.1 _ (by simp)) g46.2 e46
  exact ⟨hw6,h47,hc47,ha46,hz46,hx46,hy46⟩

/-- Under original D14 and actual head45=9, the shared45 five-prefix
and its actual depth-five suffix carry lie in this four-element relation.
No actual49 or independent depth-four carry premise is used. -/
theorem caps_phase48_d_fourteen_head_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,10,14])
    (hhead45 : (rows.getD (b+45) []).getD 0 0=9) :
    let Q := rows.getD (b+45) []
    (Q.take 5=[9,7,3,4,4] ∧ highCarry (b+45) Q 5=0) ∨
    (Q.take 5=[9,7,3,4,8] ∧ highCarry (b+45) Q 5=1) ∨
    (Q.take 5=[9,7,3,8,14] ∧ highCarry (b+45) Q 5=0) ∨
    (Q.take 5=[9,7,7,14,8] ∧ highCarry (b+45) Q 5=0) := by
  obtain ⟨hw6,_,_,ha46,hz46,hx46,hy46⟩ :=
    caps_phase48_d_fourteen_history width rows hc b hb h48
  let Q := rows.getD (b+45) []
  let Z := rows.getD (b+46) []
  let v := Q.getD 4 0
  let c := highCarry (b+45) Q 5
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+45) (by omega)).source_length
  have extend (P : List Nat) (hp : Q.take 4=P) :
      Q.take 5=P++[v] := by
    rw [take_succ_getD Q 4 (by omega),hp] <;> rfl
  have ee := caps_window_partial_edge width rows hc b hb
    45 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 45 (Q.take 5) (Z.take 5) c=true at ee
  have gg := partial_bounds 45 _ _ _ ee
  have hv : v≤18 := gg.1 v (by
    rw [five_prefix Q (by omega)]
    simp [v])
  have step := high_carry_step (b+45) Q 4 (by omega)
  change highCarry (b+45) Q 4=(v+c)/10 at step
  have target : (Z.take 5).getD 4 0=8 ∨ (Z.take 5).getD 4 0=17 := by
    simpa only [getD_take_lt Z 5 4 (by decide)] using hy46
  have cases45 := Terminal45DHeadNine.caps_d_head_nine_four_profile
    width rows hc b hb hhead45 ha46 hz46 hx46
  rcases cases45 with hA | hB | hC
  · have ep := ee
    rw [extend _ hA.1] at ep
    change partialEdgeB 45 [9,7,3,4,v] (Z.take 5) c=true at ep
    have hout := stationary_output 45 _ _ _ (by decide) ep
    have e := congrArg (fun P : List Nat => P.getD 4 0) hout
    change v%10+(v+c)%10=(Z.take 5).getD 4 0 at e
    have hq : (v+c)/10=0 := step.symm.trans hA.2
    rcases (unshifted_fifth_choices v c _ hv gg.2 target e).1 hq with
      ⟨hv4,hc0⟩ | ⟨hv8,hc1⟩
    · apply Or.inl
      refine ⟨?_,hc0⟩
      rw [extend _ hA.1,hv4]
    · apply Or.inr
      apply Or.inl
      refine ⟨?_,hc1⟩
      rw [extend _ hA.1,hv8]
  · have ep := ee
    rw [extend _ hB.1] at ep
    change partialEdgeB 45 [9,7,3,8,v] (Z.take 5) c=true at ep
    have hout := stationary_output 45 _ _ _ (by decide) ep
    have e := congrArg (fun P : List Nat => P.getD 4 0) hout
    change v%10+(v+c)%10=(Z.take 5).getD 4 0 at e
    have hq : (v+c)/10=1 := step.symm.trans hB.2
    have upper := caps_head_nine_three_eight_fifth_upper
      width rows hc hw6 b hb hB.1
    change v≤16 at upper
    rcases (unshifted_fifth_choices v c _ hv gg.2 target e).2 hq with
      ⟨hv14,hc0⟩ | ⟨hv18,_⟩
    · apply Or.inr
      apply Or.inr
      apply Or.inl
      refine ⟨?_,hc0⟩
      rw [extend _ hB.1,hv14]
    · omega
  · have ep := ee
    rw [extend _ hC.1] at ep
    change partialEdgeB 45 [9,7,7,14,v] (Z.take 5) c=true at ep
    have hout := stationary_output 45 _ _ _ (by decide) ep
    have e := congrArg (fun P : List Nat => P.getD 4 0) hout
    change (v+1)%10+(v+c)%10=(Z.take 5).getD 4 0 at e
    have hq : (v+c)/10=0 := step.symm.trans hC.2
    have lower := Terminal45DHeadNine.caps_head_nine_seven_fourteen_fifth_lower
      width rows hc hw6 b hb hC.1
    change 7≤v at lower
    have hcbit : c≤1 := gg.2
    have forced : v=8 ∧ c=0 := by
      rcases target with h | h <;> omega
    apply Or.inr
    apply Or.inr
    apply Or.inr
    refine ⟨?_,forced.2⟩
    rw [extend _ hC.1,forced.1]

#print axioms caps_phase48_d_fourteen_history
#print axioms caps_phase48_d_fourteen_head_nine_profile
end W20ScalarT240.Terminal48D14Earlier
