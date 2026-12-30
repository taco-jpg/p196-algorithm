import P196.W20ScalarT240.Head45EarlierSeconds
import P196.W20ScalarT240.Terminal48D5Back
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.JointPhysical

/-!
The D phase46 family with original head45=9 has three four-prefixes.
The [9,7,7,14] branch forces actual45 fifth>=7 on the SAME moving44
edge, contradicting the D5 phase46 fifth family. No actual49 premise is
used; no whole D5 or D14 exclusion is claimed.

Structural helpers are copied/credited from Head45EarlierSeconds,
Terminal45DHeadFour, Terminal48C5Earlier and JointPhysical. All new
arithmetic is symbolic, with actual suffix carries retained.
SOURCE ONLY: canonical compilation, official replay and audit pending.
-/
namespace W20ScalarT240.Terminal45DHeadNine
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

private theorem coordinates45 (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 45 [9,a,z,x] dst c=true) :
    dst.getD 0 0=(9+(a+(z+(x+c)/10)/10)/10)%10 ∧
    dst.getD 1 0=(a+1)%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 2 0=(z+(a+1)/10)%10+(z+(x+c)/10)%10 ∧
    dst.getD 3 0=(x+(z+(a+1)/10)/10)%10+(x+c)%10 := by
  have hout := stationary_output 45 [9,a,z,x] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase45_choices (a z x c u v : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hc : c≤1)
    (hu : u=6 ∨ u=15) (hv : v=8 ∨ v=17)
    (he : partialEdgeB 45 [9,a,z,x] [9,15,u,v] c=true) :
    a=7 ∧
      ((z=3 ∧ x=4 ∧ c=0) ∨
       (z=3 ∧ x=8 ∧ c=1) ∨
       (z=7 ∧ x=14 ∧ c=0) ∨
       (z=7 ∧ x=18 ∧ c=1)) := by
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+c)/10)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2,e3⟩ := coordinates45 a z x c [9,15,u,v] he
  change 9=(9+(a+(z+(x+c)/10)/10)/10)%10 at e0
  change 15=(a+1)%10+(a+(z+(x+c)/10)/10)%10 at e1
  change u=(z+(a+1)/10)%10+(z+(x+c)/10)%10 at e2
  change v=(x+(z+(a+1)/10)/10)%10+(x+c)%10 at e3
  have h1zero : (a+(z+(x+c)/10)/10)/10=0 := by omega
  have ha7 : a=7 := by omega
  subst a
  have h2zero : (z+(x+c)/10)/10=0 := by omega
  change u=z%10+(z+(x+c)/10)%10 at e2
  have bz : (z=3 ∧ (x+c)/10=0) ∨ (z=7 ∧ (x+c)/10=1) := by
    rcases hu with rfl | rfl
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  refine ⟨rfl,?_⟩
  rcases bz with ⟨rfl,hx0⟩ | ⟨rfl,hx1⟩
  · change v=x%10+(x+c)%10 at e3
    rcases hv with rfl | rfl
    · exact Or.inl ⟨rfl,by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨rfl,by omega,by omega⟩)
  · change v=x%10+(x+c)%10 at e3
    rcases hv with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))

private theorem coordinates44 (z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 44 [3,6,z,x,y] dst c=true) :
    dst.getD 1 0=z%10+(6+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 2 0=(x+z/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0=(y+(x+z/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := moving_output 44 [3,6,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

private theorem phase44_seven_data (z x y c T : Nat)
    (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,6,z,x,y] [9,7,7,T] c=true) :
    T≤16 ∧ (T=14 → y=8 ∨ y=17) := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have b3 : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
  have b2 : (z+(x+(y+c)/10)/10)/10=0 ∨
      (z+(x+(y+c)/10)/10)/10=1 := by omega
  obtain ⟨e1,e2,e3⟩ := coordinates44 z x y c [9,7,7,T] he
  change 7=z%10+(6+(z+(x+(y+c)/10)/10)/10)%10 at e1
  change 7=(x+z/10)%10+(z+(x+(y+c)/10)/10)%10 at e2
  change T=(y+(x+z/10)/10)%10+(x+(y+c)/10)%10 at e3
  have hz' : z=1 ∨ z=10 := by
    rcases b2 with h | h <;> rw [h] at e1 <;> omega
  have hx' : x=6 ∨ x=15 := by
    rcases hz' with rfl | rfl <;>
      rcases b3 with h | h <;> simp [h] at e2 <;> omega
  have hlo : (y+(x+z/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hhi : (x+(y+c)/10)%10≤7 := by
    rcases hx' with rfl | rfl <;> omega
  refine ⟨by omega,?_⟩
  intro hT
  rw [hT] at e3
  rcases hx' with rfl | rfl
  · have hl : (6+z/10)/10=0 := by omega
    have hh : (6+(y+c)/10)%10=6+(y+c)/10 := by omega
    rw [hl,hh] at e3
    omega
  · have hl : (15+z/10)/10=1 := by omega
    have hh : (15+(y+c)/10)%10=5+(y+c)/10 := by omega
    rw [hl,hh] at e3
    omega

private theorem phase44_next_fifth_lower (z x y w c : Nat) (dst : List Nat)
    (hy : y=8 ∨ y=17) (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,6,z,x,y,w] dst c=true) :
    7≤dst.getD 4 0 := by
  have hout := moving_output 44 [3,6,z,x,y,w] dst c (by decide) he
  have e := congrArg (fun P : List Nat => P.getD 4 0) hout
  change (w+(y+(x+z/10)/10)/10)%10+(y+(w+c)/10)%10=dst.getD 4 0 at e
  have hbit : (w+c)/10≤1 := by omega
  have hhigh : 7≤(y+(w+c)/10)%10 := by
    rcases hy with rfl | rfl <;> omega
  omega

private theorem phase45_seven_fifth_small (v c : Nat) (dst : List Nat)
    (hv : v≤18) (hc : c≤1) (hcarry : (v+c)/10=0)
    (hy : dst.getD 4 0=4 ∨ dst.getD 4 0=13)
    (he : partialEdgeB 45 [9,7,7,14,v] dst c=true) :
    v≤6 := by
  have hout := stationary_output 45 [9,7,7,14,v] dst c (by decide) he
  have e := congrArg (fun P : List Nat => P.getD 4 0) hout
  change (v+1)%10+(v+c)%10=dst.getD 4 0 at e
  rcases hy with hy | hy <;> rw [hy] at e <;> omega

/-- Three necessary original45 four-prefixes for the D phase46 family
when the actual original45 head is9. -/
theorem caps_d_head_nine_four_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hhead45 : (rows.getD (b+45) []).getD 0 0=9)
    (hsecond46 : (rows.getD (b+46) []).getD 1 0=15)
    (hthird46 : (rows.getD (b+46) []).getD 2 0=6 ∨
      (rows.getD (b+46) []).getD 2 0=15)
    (hfourth46 : (rows.getD (b+46) []).getD 3 0=8 ∨
      (rows.getD (b+46) []).getD 3 0=17) :
    let Q := rows.getD (b+45) []
    (Q.take 4=[9,7,3,4] ∧ highCarry (b+45) Q 4=0) ∨
    (Q.take 4=[9,7,3,8] ∧ highCarry (b+45) Q 4=1) ∨
    (Q.take 4=[9,7,7,14] ∧ highCarry (b+45) Q 4=0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s j : Nat) := (Q s).getD j 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have hw5 := caps_width_five width rows hc
  change a 45 0=9 at hhead45
  change a 46 1=15 at hsecond46
  change a 46 2=6 ∨ a 46 2=15 at hthird46
  change a 46 3=8 ∨ a 46 3=17 at hfourth46
  have hlen (s : Nat) (hs : s≤46) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p4 (s : Nat) (hs : s≤46) :
      (Q s).take 4=[a s 0,a s 1,a s 2,a s 3] :=
    four_prefix (Q s) (by have := hlen s hs; omega)
  have p5 : (Q 44).take 5=[a 44 0,a 44 1,a 44 2,a 44 3,a 44 4] :=
    five_prefix (Q 44) (by have := hlen 44 (by decide); omega)
  have heads : a 44 0=3 ∧ a 46 0=9 := by
    have h44 := caps_head_bulk_except45 width rows hc (b+44) (by omega) (by omega)
    have h46 := caps_head_bulk_except45 width rows hc (b+46) (by omega) (by omega)
    have ports : (leftRow (b+44)).getD (cut (b+44)%20) 0=3 ∧
        (leftRow (b+46)).getD (cut (b+46)%20) 0=9 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact ⟨h44.trans ports.1,h46.trans ports.2⟩
  have ha44 : a 44 1=6 :=
    (Head45EarlierSeconds.caps_head45_nine_forces_earlier_seconds
      width rows hc b hb hhead45).2.1
  have e45 := caps_window_partial_edge width rows hc b hb
    45 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 45 ((Q 45).take 4) ((Q 46).take 4) (c 45 4)=true at e45
  rw [p4 45 (by decide),p4 46 (by decide),hhead45,heads.2,hsecond46] at e45
  have g45 := partial_bounds 45 _ _ _ e45
  obtain ⟨ha45,hchoices⟩ := phase45_choices
    (a 45 1) (a 45 2) (a 45 3) (c 45 4) (a 46 2) (a 46 3)
    (g45.1 _ (by simp)) (g45.1 _ (by simp)) (g45.1 _ (by simp))
    g45.2 hthird46 hfourth46 e45
  have e44 := caps_window_partial_edge width rows hc b hb
    44 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 44 ((Q 44).take 5) ((Q 45).take 4) (c 44 5)=true at e44
  rw [p5,p4 45 (by decide),heads.1,ha44,hhead45,ha45] at e44
  rcases hchoices with ⟨hz,hx,hc4⟩ | ⟨hz,hx,hc4⟩ |
    ⟨hz,hx,hc4⟩ | ⟨hz,hx,hc4⟩
  · apply Or.inl
    refine ⟨?_,hc4⟩
    rw [p4 45 (by decide),hhead45,ha45,hz,hx]
  · apply Or.inr
    apply Or.inl
    refine ⟨?_,hc4⟩
    rw [p4 45 (by decide),hhead45,ha45,hz,hx]
  · apply Or.inr
    apply Or.inr
    refine ⟨?_,hc4⟩
    rw [p4 45 (by decide),hhead45,ha45,hz,hx]
  · exfalso
    rw [hz,hx] at e44
    have g44 := partial_bounds 44 _ _ _ e44
    have bad := (phase44_seven_data (a 44 2) (a 44 3) (a 44 4) (c 44 5) 18
      (g44.1 _ (by simp)) (g44.1 _ (by simp)) (g44.1 _ (by simp)) g44.2 e44).1
    omega

/-- The actual moving44 edge forces the next omitted coefficient high
enough for the D phase45 third7/fourth14 branch. -/
theorem caps_head_nine_seven_fourteen_fifth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (hw6 : 6≤width) (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h45 : (rows.getD (b+45) []).take 4=[9,7,7,14]) :
    7≤(rows.getD (b+45) []).getD 4 0 := by
  let Q := rows.getD (b+44) []
  let Z := rows.getD (b+45) []
  let a (j : Nat) := Q.getD j 0
  let c (k : Nat) := highCarry (b+44) Q k
  change Z.take 4=[9,7,7,14] at h45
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
  have hy := (phase44_seven_data (a 2) (a 3) (a 4) (c 5) 14
    (g5.1 _ (by simp)) (g5.1 _ (by simp)) (g5.1 _ (by simp)) g5.2 e5).2 rfl
  have e6 := caps_window_partial_edge width rows hc b hb
    44 (by decide) 6 (by decide) hw6
  change partialEdgeB 44 (Q.take 6) (Z.take 5) (c 6)=true at e6
  rw [p6] at e6
  have g6 := partial_bounds 44 _ _ _ e6
  have lower := phase44_next_fifth_lower (a 2) (a 3) (a 4) (a 5) (c 6)
    (Z.take 5) hy (g6.1 _ (by simp)) g6.2 e6
  simpa only [getD_take_lt Z 5 4 (by decide)] using lower

/-- Under the actual D5 row and original head45=9, only the two third3
four-prefixes remain. No actual49 or mask premise is required. -/
theorem caps_phase48_d_five_head_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,10,5])
    (hhead45 : (rows.getD (b+45) []).getD 0 0=9) :
    let Q := rows.getD (b+45) []
    (Q.take 4=[9,7,3,4] ∧ highCarry (b+45) Q 4=0) ∨
    (Q.take 4=[9,7,3,8] ∧ highCarry (b+45) Q 4=1) := by
  obtain ⟨hw6,_,_,ha46,hz46,hx46,hy46,_⟩ :=
    Terminal48D5Back.caps_phase48_d_five_history width rows hc b hb h48
  have cases45 := caps_d_head_nine_four_profile width rows hc b hb
    hhead45 ha46 hz46 hx46
  rcases cases45 with hA | hB | hC
  · exact Or.inl hA
  · exact Or.inr hB
  · exfalso
    let Q := rows.getD (b+45) []
    let Z := rows.getD (b+46) []
    let v := Q.getD 4 0
    let c := highCarry (b+45) Q 5
    have hlen : Q.length=width :=
      (caps_head_data width rows hc (b+45) (by omega)).source_length
    have lower := caps_head_nine_seven_fourteen_fifth_lower
      width rows hc hw6 b hb hC.1
    change 7≤v at lower
    have p5 : Q.take 5=[9,7,7,14,v] := by
      rw [take_succ_getD Q 4 (by omega),hC.1] <;> rfl
    have ee := caps_window_partial_edge width rows hc b hb
      45 (by decide) 5 (by decide) (by omega)
    change partialEdgeB 45 (Q.take 5) (Z.take 5) c=true at ee
    rw [p5] at ee
    have gg := partial_bounds 45 _ _ _ ee
    have step := high_carry_step (b+45) Q 4 (by omega)
    rw [hC.2] at step
    change 0=(v+c)/10 at step
    have target : (Z.take 5).getD 4 0=4 ∨ (Z.take 5).getD 4 0=13 := by
      simpa only [getD_take_lt Z 5 4 (by decide)] using hy46
    have upper := phase45_seven_fifth_small v c (Z.take 5)
      (gg.1 _ (by simp)) gg.2 step.symm target ee
    omega

#print axioms caps_d_head_nine_four_profile
#print axioms caps_head_nine_seven_fourteen_fifth_lower
#print axioms caps_phase48_d_five_head_nine_profile
end W20ScalarT240.Terminal45DHeadNine
