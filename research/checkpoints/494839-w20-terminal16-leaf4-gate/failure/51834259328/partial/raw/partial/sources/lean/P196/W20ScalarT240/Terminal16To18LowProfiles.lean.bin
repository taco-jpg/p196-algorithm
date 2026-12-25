import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail

/-!
Common original16--18 low profiles for the same caps instance and independent
b=0/80/160. The complete private original16--19 core and its dependencies are
copied exactly from source c951119abe7ca917a10d6c62a8c38de93c3de3b3.
The actual19 third9 premise selects its low history. Source16 is moving:
depth4 produces target17 depth3, and depth5 produces target17 depth4.
The actual17 depth4 carry is obtained separately from its actual depth3
zero carry. No arbitrary inlet, additional width premise, or realization is
assumed. Three scalar bodies are exact copies of the root's unpublished
phase20-three-three-earlier-working/SCALARS.lean.txt stage.
Source only: no compiler, checker, solver, census or replay has been executed.
-/
namespace W20ScalarT240.Terminal16To18LowProfiles
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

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

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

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

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem phase19_second_fifteen (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (e1 : 6+(6+(a+c)/10)%10=12)
    (e2 : a%10+(a+c)%10=15) :
    a=7 ∧ c=1 := by
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  have qzero : (a+c)/10=0 := by
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e1
  have cbits : c=0 ∨ c=1 := by omega
  rcases cbits with rfl | rfl <;> omega

private theorem phase19_third_nine (z c : Nat)
    (hz : z≤18) (hc : c≤1) (hq : (z+c)/10=1)
    (he : z%10+(z+c)%10=9) :
    (z=9 ∨ z=14) ∧ c=1 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase18_second_seven (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : a%10+(1+(a+c)/10)%10=7) :
    a=6 ∨ a=15 := by
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase18_third_domains (a z c T : Nat)
    (ha : a=6 ∨ a=15) (hz : z≤18) (hc : c≤1)
    (hT : T=9 ∨ T=14)
    (he : (z+a/10)%10+(a+(z+c)/10)%10=T) :
    (T=9 ∧ (z=3 ∨ z=12)) ∨ (T=14 ∧ (z=8 ∨ z=17)) := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases ha with rfl | rfl <;> rcases hT with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase17_second_six_fifteen (a c A : Nat)
    (ha : a≤18) (hc : c≤1) (hA : A=6 ∨ A=15)
    (e1 : 1+(10+(a+c)/10)%10=1)
    (e2 : (a+1)%10+(a+c)%10=A) :
    (A=6 ∧ a=2 ∧ c=1) ∨ (A=15 ∧ a=7 ∧ c=0) := by
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  have qzero : (a+c)/10=0 := by
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e1
  have cbits : c=0 ∨ c=1 := by omega
  rcases hA with rfl | rfl <;> rcases cbits with rfl | rfl <;> omega

private theorem phase17_high_third_lower (z c Z : Nat)
    (hz : z≤18) (hc : c≤1)
    (hZ : Z=3 ∨ Z=12 ∨ Z=8 ∨ Z=17)
    (hq : (z+c)/10=1) (he : z%10+(z+c)%10=Z) :
    11≤z := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hZ with rfl | rfl | rfl | rfl <;>
    rcases bits with rfl | rfl <;> omega

private theorem phase17_low_third_pairs (z c Z : Nat)
    (hz : z≤18) (hc : c≤1)
    (hZ : Z=3 ∨ Z=12 ∨ Z=8 ∨ Z=17)
    (hq : (z+c)/10=0) (he : z%10+(z+c)%10=Z) :
    (Z=3 ∧ z=1 ∧ c=1) ∨ (Z=12 ∧ z=6 ∧ c=0) ∨
    (Z=8 ∧ z=4 ∧ c=0) ∨ (Z=17 ∧ z=8 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hZ with rfl | rfl | rfl | rfl <;>
    rcases bits with rfl | rfl <;> omega

private theorem phase16_head_ten (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : (a+1)%10+(17+(a+c)/10)%10=10) :
    a=2 ∨ a=11 := by
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase16_second_two (a q c : Nat)
    (ha : a=2 ∨ a=11) (hq : q≤18) (hc : c≤1)
    (he : (q+(a+1)/10)%10+(a+(q+c)/10)%10=2) :
    q=0 ∨ (a=11 ∧ q=9 ∧ c=1) := by
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases ha with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase16_two_third_upper (a q r c h T : Nat)
    (hr : r≤18) (hc : c≤1)
    (hd : q=0 ∨ (a=11 ∧ q=9 ∧ h=1))
    (hstep : h=(r+c)/10)
    (he : (r+(q+(a+1)/10)/10)%10+(q+(r+c)/10)%10=T) :
    T≤10 := by
  have inner : (r+c)/10≤1 := by omega
  have rembound : (r+(q+(a+1)/10)/10)%10≤9 := by omega
  have small : (r+c)/10<10 := by omega
  rcases hd with zero | nine
  · rw [zero] at he rembound
    simp only [Nat.zero_add,Nat.mod_eq_of_lt small] at he
    omega
  · rcases nine with ⟨ha,hq,hh⟩
    have bit : (r+c)/10=1 := by omega
    rw [hq] at rembound
    simp only [hq,bit] at he
    simp at he
    omega

private theorem phase16_second_seven (a q c : Nat)
    (ha : a=2 ∨ a=11) (hq : q≤18) (hc : c≤1)
    (he : (q+(a+1)/10)%10+(a+(q+c)/10)%10=7) :
    q=5 ∨ q=14 := by
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases ha with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase16_seven_third_lower (a q r c T : Nat)
    (hq : q=5 ∨ q=14) (hr : r≤18) (hc : c≤1)
    (he : (r+(q+(a+1)/10)/10)%10+(q+(r+c)/10)%10=T) :
    4≤T := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase16_four_nine_witness (a q r c : Nat)
    (ha : a=2 ∨ a=11) (hq : q=5 ∨ q=14)
    (hr : r≤18) (hc : c≤1)
    (he : (r+(q+(a+1)/10)/10)%10+(q+(r+c)/10)%10=4) :
    q=14 ∧ r=9 ∧ c=0 := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases ha with rfl | rfl <;> rcases hq with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase16_eight_fourth_domains (a q r c : Nat)
    (ha : a=2 ∨ a=11) (hq : q=5 ∨ q=14)
    (hr : r≤18) (hc : c≤1)
    (he : (r+(q+(a+1)/10)/10)%10+(q+(r+c)/10)%10=8) :
    r=3 ∨ r=12 := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases ha with rfl | rfl <;> rcases hq with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem caps_original16_to19_core
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h20 : (rows.getD (b+20) []).take 3=[12,15,9]) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    (Q 16).take 3=[17,a 16 1,a 16 2] ∧
    (a 16 1=2 ∨ a 16 1=11) ∧ (a 16 2=5 ∨ a 16 2=14) ∧ c 19 3=1 ∧
    (((Q 19).take 3=[6,7,9] ∧ (Q 18).take 3=[1,15,12] ∧
        (Q 17).take 3=[10,7,6] ∧ c 17 3=0) ∨
     ((Q 19).take 3=[6,7,14] ∧ (Q 18).take 3=[1,15,17] ∧
        (Q 17).take 3=[10,7,8] ∧ c 17 3=1 ∧ (a 16 3=3 ∨ a 16 3=12))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 20).take 3=[12,15,9] at h20
  change (Q 16).take 3=[17,a 16 1,a 16 2] ∧
    (a 16 1=2 ∨ a 16 1=11) ∧ (a 16 2=5 ∨ a 16 2=14) ∧ c 19 3=1 ∧
    (((Q 19).take 3=[6,7,9] ∧ (Q 18).take 3=[1,15,12] ∧
        (Q 17).take 3=[10,7,6] ∧ c 17 3=0) ∨
     ((Q 19).take 3=[6,7,14] ∧ (Q 18).take 3=[1,15,17] ∧
        (Q 17).take 3=[10,7,8] ∧ c 17 3=1 ∧ (a 16 3=3 ∨ a 16 3=12)))
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤20) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 16≤s) (hs1 : s≤19) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have heads :
      (leftRow (b+16)).getD (cut (b+16)%20) 0=17 ∧
      (leftRow (b+17)).getD (cut (b+17)%20) 0=10 ∧
      (leftRow (b+18)).getD (cut (b+18)%20) 0=1 ∧
      (leftRow (b+19)).getD (cut (b+19)%20) 0=6 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head16 := (hhead 16 (by decide) (by decide)).trans heads.1
  have head17 := (hhead 17 (by decide) (by decide)).trans heads.2.1
  have head18 := (hhead 18 (by decide) (by decide)).trans heads.2.2.1
  have head19 := (hhead 19 (by decide) (by decide)).trans heads.2.2.2
  have p16three : (Q 16).take 3=[17,a 16 1,a 16 2] := by
    have hh := three_prefix (Q 16) (by have := hlen 16 (by decide); omega)
    change (Q 16).take 3=[a 16 0,a 16 1,a 16 2] at hh
    simpa only [head16] using hh
  have p16two : (Q 16).take 2=[17,a 16 1] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 2) p16three
  have p16four : (Q 16).take 4=[17,a 16 1,a 16 2,a 16 3] := by
    rw [take_succ_getD (Q 16) 3
      (by have := hlen 16 (by decide); omega),p16three] <;> rfl
  have p17three : (Q 17).take 3=[10,a 17 1,a 17 2] := by
    have hh := three_prefix (Q 17) (by have := hlen 17 (by decide); omega)
    change (Q 17).take 3=[a 17 0,a 17 1,a 17 2] at hh
    simpa only [head17] using hh
  have p17two : (Q 17).take 2=[10,a 17 1] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 2) p17three
  have p17one : (Q 17).take 1=[10] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 1) p17three
  have p18three : (Q 18).take 3=[1,a 18 1,a 18 2] := by
    have hh := three_prefix (Q 18) (by have := hlen 18 (by decide); omega)
    change (Q 18).take 3=[a 18 0,a 18 1,a 18 2] at hh
    simpa only [head18] using hh
  have p18two : (Q 18).take 2=[1,a 18 1] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 2) p18three
  have p19three : (Q 19).take 3=[6,a 19 1,a 19 2] := by
    have hh := three_prefix (Q 19) (by have := hlen 19 (by decide); omega)
    change (Q 19).take 3=[a 19 0,a 19 1,a 19 2] at hh
    simpa only [head19] using hh
  have p19two : (Q 19).take 2=[6,a 19 1] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 2) p19three
  have p20two : (Q 20).take 2=[12,15] := by
    simpa only [List.take_take] using congrArg (List.take 2) h20
  have p20three : (Q 20).take 3=[12,15,9] := h20

  have e19two := caps_window_partial_edge width rows hc b hb
    19 (by decide) 2 (by decide) (by omega)
  change partialEdgeB 19 ((Q 19).take 2) ((Q 20).take 2) (c 19 2)=true at e19two
  rw [p19two,p20two] at e19two
  have g19two := partial_bounds _ _ _ _ e19two
  have out19two := stationary_output 19 _ _ _ (by decide) e19two
  have head19eq := congrArg (fun P : List Nat => P.getD 0 0) out19two
  have second19eq := congrArg (fun P : List Nat => P.getD 1 0) out19two
  change 6+(6+(a 19 1+c 19 2)/10)%10=12 at head19eq
  change (a 19 1)%10+(a 19 1+c 19 2)%10=15 at second19eq
  have second19data := phase19_second_fifteen (a 19 1) (c 19 2)
    (g19two.1 _ (by simp)) g19two.2 head19eq second19eq
  have second19 : a 19 1=7 := second19data.1
  have high19two : c 19 2=1 := second19data.2
  have e19three := caps_window_partial_edge width rows hc b hb
    19 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 19 ((Q 19).take 3) ((Q 20).take 3) (c 19 3)=true at e19three
  rw [p19three,p20three,second19] at e19three
  have g19three := partial_bounds _ _ _ _ e19three
  have out19three := stationary_output 19 _ _ _ (by decide) e19three
  have third19eq := congrArg (fun P : List Nat => P.getD 2 0) out19three
  change (a 19 2)%10+(a 19 2+c 19 3)%10=9 at third19eq
  have step19two := high_carry_step (b+19) (Q 19) 2
    (by have := hlen 19 (by decide); omega)
  change c 19 2=(a 19 2+c 19 3)/10 at step19two
  have third19data := phase19_third_nine (a 19 2) (c 19 3)
    (g19three.1 _ (by simp)) g19three.2
    (step19two.symm.trans high19two) third19eq
  have e18two := caps_window_partial_edge width rows hc b hb
    18 (by decide) 2 (by decide) (by omega)
  change partialEdgeB 18 ((Q 18).take 2) ((Q 19).take 2) (c 18 2)=true at e18two
  rw [p18two,p19two,second19] at e18two
  have g18two := partial_bounds _ _ _ _ e18two
  have out18two := stationary_output 18 _ _ _ (by decide) e18two
  have second18eq := congrArg (fun P : List Nat => P.getD 1 0) out18two
  change (a 18 1)%10+(1+(a 18 1+c 18 2)/10)%10=7 at second18eq
  have second18domain := phase18_second_seven (a 18 1) (c 18 2)
    (g18two.1 _ (by simp)) g18two.2 second18eq
  have e18three := caps_window_partial_edge width rows hc b hb
    18 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 18 ((Q 18).take 3) ((Q 19).take 3) (c 18 3)=true at e18three
  rw [p18three,p19three,second19] at e18three
  have g18three := partial_bounds _ _ _ _ e18three
  have out18three := stationary_output 18 _ _ _ (by decide) e18three
  have third18eq := congrArg (fun P : List Nat => P.getD 2 0) out18three
  change (a 18 2+(a 18 1)/10)%10+
    (a 18 1+(a 18 2+c 18 3)/10)%10=a 19 2 at third18eq
  have third18data := phase18_third_domains
    (a 18 1) (a 18 2) (c 18 3) (a 19 2)
    second18domain (g18three.1 _ (by simp)) g18three.2
    third19data.1 third18eq
  have third18domain : a 18 2=3 ∨ a 18 2=12 ∨ a 18 2=8 ∨ a 18 2=17 := by
    rcases third18data with ⟨ht,hs | hs⟩ | ⟨ht,hs | hs⟩ <;> omega

  have e17two := caps_window_partial_edge width rows hc b hb
    17 (by decide) 2 (by decide) (by omega)
  change partialEdgeB 17 ((Q 17).take 2) ((Q 18).take 2) (c 17 2)=true at e17two
  rw [p17two,p18two] at e17two
  have g17two := partial_bounds _ _ _ _ e17two
  have out17two := stationary_output 17 _ _ _ (by decide) e17two
  have head17eq := congrArg (fun P : List Nat => P.getD 0 0) out17two
  have second17eq := congrArg (fun P : List Nat => P.getD 1 0) out17two
  change 1+(10+(a 17 1+c 17 2)/10)%10=1 at head17eq
  change (a 17 1+1)%10+(a 17 1+c 17 2)%10=a 18 1 at second17eq
  have second17data := phase17_second_six_fifteen
    (a 17 1) (c 17 2) (a 18 1)
    (g17two.1 _ (by simp)) g17two.2 second18domain head17eq second17eq
  have second17low : (a 17 1+1)/10=0 := by
    rcases second17data with six | fifteen <;> omega
  have e17three := caps_window_partial_edge width rows hc b hb
    17 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 17 ((Q 17).take 3) ((Q 18).take 3) (c 17 3)=true at e17three
  rw [p17three,p18three] at e17three
  have g17three := partial_bounds _ _ _ _ e17three
  have out17three := stationary_output 17 _ _ _ (by decide) e17three
  have third17eq := congrArg (fun P : List Nat => P.getD 2 0) out17three
  change (a 17 2+(a 17 1+1)/10)%10+
    (a 17 2+c 17 3)%10=a 18 2 at third17eq
  simp only [second17low,Nat.add_zero] at third17eq
  have step17two := high_carry_step (b+17) (Q 17) 2
    (by have := hlen 17 (by decide); omega)
  change c 17 2=(a 17 2+c 17 3)/10 at step17two

  have e16two := caps_window_partial_edge width rows hc b hb
    16 (by decide) 2 (by decide) (by omega)
  change partialEdgeB 16 ((Q 16).take 2) ((Q 17).take 1) (c 16 2)=true at e16two
  rw [p16two,p17one] at e16two
  have g16two := partial_bounds _ _ _ _ e16two
  have out16two := moving_output 16 _ _ _ (by decide) e16two
  have first16eq := congrArg (fun P : List Nat => P.getD 0 0) out16two
  change (a 16 1+1)%10+(17+(a 16 1+c 16 2)/10)%10=10 at first16eq
  have second16domain := phase16_head_ten (a 16 1) (c 16 2)
    (g16two.1 _ (by simp)) g16two.2 first16eq
  have e16three := caps_window_partial_edge width rows hc b hb
    16 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 16 ((Q 16).take 3) ((Q 17).take 2) (c 16 3)=true at e16three
  rw [p16three,p17two] at e16three
  have g16three := partial_bounds _ _ _ _ e16three
  have out16three := moving_output 16 _ _ _ (by decide) e16three
  have second16eq := congrArg (fun P : List Nat => P.getD 1 0) out16three
  change (a 16 2+(a 16 1+1)/10)%10+
    (a 16 1+(a 16 2+c 16 3)/10)%10=a 17 1 at second16eq
  have e16four := caps_window_partial_edge width rows hc b hb
    16 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 16 ((Q 16).take 4) ((Q 17).take 3) (c 16 4)=true at e16four
  rw [p16four,p17three] at e16four
  have g16four := partial_bounds _ _ _ _ e16four
  have out16four := moving_output 16 _ _ _ (by decide) e16four
  have third16eq := congrArg (fun P : List Nat => P.getD 2 0) out16four
  change (a 16 3+(a 16 2+(a 16 1+1)/10)/10)%10+
    (a 16 2+(a 16 3+c 16 4)/10)%10=a 17 2 at third16eq
  have step16three := high_carry_step (b+16) (Q 16) 3
    (by have := hlen 16 (by decide); omega)
  change c 16 3=(a 16 3+c 16 4)/10 at step16three

  have not_six : a 18 1≠6 := by
    intro six
    have second17two : a 17 1=2 := by
      rcases second17data with low | high <;> omega
    have high17two : c 17 2=1 := by
      rcases second17data with low | high <;> omega
    have lower := phase17_high_third_lower (a 17 2) (c 17 3) (a 18 2)
      (g17three.1 _ (by simp)) g17three.2 third18domain
      (step17two.symm.trans high17two) third17eq
    have eq := second16eq
    rw [second17two] at eq
    have qchoices := phase16_second_two (a 16 1) (a 16 2) (c 16 3)
      second16domain (g16three.1 _ (by simp)) g16three.2 eq
    have upper := phase16_two_third_upper
      (a 16 1) (a 16 2) (a 16 3) (c 16 4) (c 16 3) (a 17 2)
      (g16four.1 _ (by simp)) g16four.2 qchoices step16three third16eq
    omega
  have second18 : a 18 1=15 := by
    rcases second18domain with six | fifteen
    · exact False.elim (not_six six)
    · exact fifteen
  have second17 : a 17 1=7 := by
    rcases second17data with low | high <;> omega
  have high17two : c 17 2=0 := by
    rcases second17data with low | high <;> omega
  have lowthirds := phase17_low_third_pairs
    (a 17 2) (c 17 3) (a 18 2)
    (g17three.1 _ (by simp)) g17three.2 third18domain
    (step17two.symm.trans high17two) third17eq
  have eq16seven := second16eq
  rw [second17] at eq16seven
  have third16domain := phase16_second_seven (a 16 1) (a 16 2) (c 16 3)
    second16domain (g16three.1 _ (by simp)) g16three.2 eq16seven
  have lower17 := phase16_seven_third_lower
    (a 16 1) (a 16 2) (a 16 3) (c 16 4) (a 17 2)
    third16domain (g16four.1 _ (by simp)) g16four.2 third16eq

  have not_four : a 17 2≠4 := by
    intro four
    have targetzero : c 17 3=0 := by
      rcases lowthirds with one | two | three | fourcase <;> omega
    have eq := third16eq
    rw [four] at eq
    have witness := phase16_four_nine_witness
      (a 16 1) (a 16 2) (a 16 3) (c 16 4)
      second16domain third16domain (g16four.1 _ (by simp)) g16four.2 eq
    have ports : leftLow (b+16) (cut (b+16))=1 ∧
        clock (b+16)=1 ∧ advance (b+16)=1 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    have full : edgeB width (b+16) (Q 16) (Q 17)=true := by
      have hh := caps_edge width rows hc (b+16) (by omega)
      have hn : (b+16+1)%240=b+17 := by omega
      simpa only [hn] using hh
    have source_nine : (Q 16).getD (4-1) 0=9 := by
      change a 16 3=9
      exact witness.2.1
    have source_low : lowCarry (b+16) (Q 16) 4=1 := by
      change (norm ((Q 16).take 4) (leftLow (b+16) (cut (b+16)))).2=1
      rw [p16four,ports.1,witness.1,witness.2.1]
      rcases second16domain with two | eleven
      · rw [two] <;> rfl
      · rw [eleven] <;> rfl
    exact MovingNineTail.moving_nine_tail_impossible
      width (b+16) (b+17) (Q 16) (Q 17) 4 full
      ports.2.1 ports.2.2 (by decide) (by omega)
      source_nine source_low witness.2.2 targetzero
  have thirdhistories :
      (a 19 2=9 ∧ a 18 2=12 ∧ a 17 2=6 ∧ c 17 3=0) ∨
      (a 19 2=14 ∧ a 18 2=17 ∧ a 17 2=8 ∧ c 17 3=1) := by
    rcases third18data with ⟨ht,hs | hs⟩ | ⟨ht,hs | hs⟩ <;>
      rcases lowthirds with one | two | three | four <;> omega

  refine ⟨p16three,second16domain,third16domain,third19data.2,?_⟩
  rcases thirdhistories with low | high
  · refine Or.inl ⟨?_,?_,?_,low.2.2.2⟩
    · simpa only [second19,low.1] using p19three
    · simpa only [second18,low.2.1] using p18three
    · simpa only [second17,low.2.2.1] using p17three
  · have eq := third16eq
    rw [high.2.2.1] at eq
    have fourth16 := phase16_eight_fourth_domains
      (a 16 1) (a 16 2) (a 16 3) (c 16 4)
      second16domain third16domain (g16four.1 _ (by simp)) g16four.2 eq
    refine Or.inr ⟨?_,?_,?_,high.2.2.2,fourth16⟩
    · simpa only [second19,high.1] using p19three
    · simpa only [second18,high.2.1] using p18three
    · simpa only [second17,high.2.2.1] using p17three

private theorem phase16_five_fourteen_to_six (s z c : Nat)
    (hs : s=5 ∨ s=14) (hz : z≤18) (hc : c≤1)
    (he : (z+s/10)%10+(s+(z+c)/10)%10=6) : z=1 ∨ z=10 := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase17_zero_fourth_pairs (z c R : Nat)
    (hz : z≤18) (hc : c≤1) (hR : R=8 ∨ R=17)
    (zero : (z+c)/10=0)
    (he : z%10+(z+c)%10=R) :
    (z=4 ∧ c=0 ∧ R=8) ∨ (z=8 ∧ c=1 ∧ R=17) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hR with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase16_one_ten_to_four_eight (s z c U : Nat)
    (hs : s=1 ∨ s=10) (hz : z≤18) (hc : c≤1)
    (hU : U=4 ∨ U=8)
    (he : (z+s/10)%10+(s+(z+c)/10)%10=U) :
    (U=4 ∧ (z=3 ∨ z=12)) ∨ (U=8 ∧ (z=7 ∨ z=16)) := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases hU with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

/-- Actual original16--18 low profiles, with source16 moving crops and
actual17 carries kept at their own depths. -/
theorem caps_phase16_to18_low_profiles
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (R18 : Nat) (hR18 : R18=8 ∨ R18=17)
    (h20 : (rows.getD (b+20) []).take 3=[12,15,9])
    (h19 : (rows.getD (b+19) []).take 3=[6,7,9])
    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,R18]) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    (Q 16).take 5=[17,a 16 1,a 16 2,a 16 3,a 16 4] ∧
    (a 16 1=2 ∨ a 16 1=11) ∧ (a 16 2=5 ∨ a 16 2=14) ∧
    (a 16 3=1 ∨ a 16 3=10) ∧
    (((Q 17).take 4=[10,7,6,4] ∧ c 17 4=0 ∧ R18=8 ∧
        (a 16 4=3 ∨ a 16 4=12)) ∨
     ((Q 17).take 4=[10,7,6,8] ∧ c 17 4=1 ∧ R18=17 ∧
        (a 16 4=7 ∨ a 16 4=16))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 20).take 3=[12,15,9] at h20
  change (Q 19).take 3=[6,7,9] at h19
  change (Q 18).take 4=[1,15,12,R18] at h18
  change (Q 16).take 5=[17,a 16 1,a 16 2,a 16 3,a 16 4] ∧
    (a 16 1=2 ∨ a 16 1=11) ∧ (a 16 2=5 ∨ a 16 2=14) ∧
    (a 16 3=1 ∨ a 16 3=10) ∧
    (((Q 17).take 4=[10,7,6,4] ∧ c 17 4=0 ∧ R18=8 ∧
        (a 16 4=3 ∨ a 16 4=12)) ∨
     ((Q 17).take 4=[10,7,6,8] ∧ c 17 4=1 ∧ R18=17 ∧
        (a 16 4=7 ∨ a 16 4=16)))
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤20) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have core := caps_original16_to19_core width rows hc b hb h20
  have p16three : (Q 16).take 3=[17,a 16 1,a 16 2] := core.1
  have second16 : a 16 1=2 ∨ a 16 1=11 := core.2.1
  have third16 : a 16 2=5 ∨ a 16 2=14 := core.2.2.1
  have lowdata : (Q 18).take 3=[1,15,12] ∧
      (Q 17).take 3=[10,7,6] ∧ c 17 3=0 := by
    rcases core.2.2.2.2 with low | high
    · exact ⟨low.2.1,low.2.2.1,low.2.2.2⟩
    · have conflict := congrArg (fun P : List Nat => P.getD 2 0)
        (h19.symm.trans high.1)
      change (9 : Nat)=14 at conflict
      omega
  have p16four : (Q 16).take 4=[17,a 16 1,a 16 2,a 16 3] := by
    rw [take_succ_getD (Q 16) 3
      (by have := hlen 16 (by decide); omega),p16three] <;> rfl
  have p16five : (Q 16).take 5=[17,a 16 1,a 16 2,a 16 3,a 16 4] := by
    rw [take_succ_getD (Q 16) 4
      (by have := hlen 16 (by decide); omega),p16four] <;> rfl
  have p17three : (Q 17).take 3=[10,7,6] := lowdata.2.1
  have p17four : (Q 17).take 4=[10,7,6,a 17 3] := by
    rw [take_succ_getD (Q 17) 3
      (by have := hlen 17 (by decide); omega),p17three] <;> rfl
  have high17three : c 17 3=0 := lowdata.2.2
  have low16three : (a 16 2+(a 16 1+1)/10)/10=(a 16 2)/10 := by
    rcases second16 with hs | hs <;> rcases third16 with ht | ht <;> simp [hs,ht]

  have e16four := caps_window_partial_edge width rows hc b hb
    16 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 16 ((Q 16).take 4) ((Q 17).take 3) (c 16 4)=true at e16four
  rw [p16four,p17three] at e16four
  have g16four := partial_bounds _ _ _ _ e16four
  have out16four := moving_output 16 _ _ _ (by decide) e16four
  have eq16four := congrArg (fun P : List Nat => P.getD 2 0) out16four
  change (a 16 3+(a 16 2+(a 16 1+1)/10)/10)%10+
    (a 16 2+(a 16 3+c 16 4)/10)%10=6 at eq16four
  rw [low16three] at eq16four
  have fourth16 := phase16_five_fourteen_to_six
    (a 16 2) (a 16 3) (c 16 4)
    third16 (g16four.1 _ (by simp)) g16four.2 eq16four

  have e17four := caps_window_partial_edge width rows hc b hb
    17 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 17 ((Q 17).take 4) ((Q 18).take 4) (c 17 4)=true at e17four
  rw [p17four,h18] at e17four
  have g17four := partial_bounds _ _ _ _ e17four
  have out17four := stationary_output 17 _ _ _ (by decide) e17four
  have eq17four := congrArg (fun P : List Nat => P.getD 3 0) out17four
  change (a 17 3)%10+(a 17 3+c 17 4)%10=R18 at eq17four
  have step17three := high_carry_step (b+17) (Q 17) 3
    (by have := hlen 17 (by decide); omega)
  change c 17 3=(a 17 3+c 17 4)/10 at step17three
  have paired17 := phase17_zero_fourth_pairs (a 17 3) (c 17 4) R18
    (g17four.1 _ (by simp)) g17four.2 hR18
    (step17three.symm.trans high17three) eq17four
  have fourth17 : a 17 3=4 ∨ a 17 3=8 := by
    rcases paired17 with low | high <;> omega
  have low16four :
      (a 16 3+(a 16 2+(a 16 1+1)/10)/10)/10=(a 16 3)/10 := by
    rw [low16three]
    rcases fourth16 with hs | hs <;> rcases third16 with ht | ht <;> simp [hs,ht]

  have e16five := caps_window_partial_edge width rows hc b hb
    16 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 16 ((Q 16).take 5) ((Q 17).take 4) (c 16 5)=true at e16five
  rw [p16five,p17four] at e16five
  have g16five := partial_bounds _ _ _ _ e16five
  have out16five := moving_output 16 _ _ _ (by decide) e16five
  have eq16five := congrArg (fun P : List Nat => P.getD 3 0) out16five
  change (a 16 4+(a 16 3+(a 16 2+(a 16 1+1)/10)/10)/10)%10+
    (a 16 3+(a 16 4+c 16 5)/10)%10=a 17 3 at eq16five
  rw [low16four] at eq16five
  have paired16 := phase16_one_ten_to_four_eight
    (a 16 3) (a 16 4) (c 16 5) (a 17 3)
    fourth16 (g16five.1 _ (by simp)) g16five.2 fourth17 eq16five

  refine ⟨p16five,second16,third16,fourth16,?_⟩
  rcases paired17 with low | high
  · have fifth16 : a 16 4=3 ∨ a 16 4=12 := by
      rcases paired16 with four | eight
      · exact four.2
      · omega
    refine Or.inl ⟨?_,low.2.1,low.2.2,fifth16⟩
    simpa only [low.1] using p17four
  · have fifth16 : a 16 4=7 ∨ a 16 4=16 := by
      rcases paired16 with four | eight
      · omega
      · exact eight.2
    refine Or.inr ⟨?_,high.2.1,high.2.2,fifth16⟩
    simpa only [high.1] using p17four

end W20ScalarT240.Terminal16To18LowProfiles

#print axioms W20ScalarT240.Terminal16To18LowProfiles.caps_phase16_to18_low_profiles
