import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal25SecondTwelve

/-!
Original caps force a joint actual25/26 third-coefficient profile.
The new second-coefficient core12/5/13/7 is consumed directly.
The SAME actual27->28 edge bounds actual27 third by9; the SAME26
edge restricts actual26 third to0..4 or10..13. The actual25 edge then
gives six exact source/carry cases. Original offsets0/80/160 remain
independent. Six private declarations are exact credited source copies.
SOURCE ONLY: independent review, compilation, official replay pending.
-/
namespace W20ScalarT240.Terminal25ThirdProfile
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

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem digit_high_one (x c T : Nat)
    (hx : x≤18) (hc : c≤1) (hhigh : (x+c)/10=1) (hT : T≠0)
    (he : (x+1)%10+(x+c)%10=T) :
    10≤x ∧ T+19=2*x+c := by
  have xne9 : x≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    omega
  have large : 10≤x := by omega
  have low : (x+1)%10=x-9 := by omega
  have high : (x+c)%10=x+c-10 := by omega
  rw [low,high] at he
  exact ⟨large,by omega⟩

private theorem phase27_seven_inverse (a z c q : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 27 [14,a,z] [9,7,q] c=true) :
    a=13 ∧ (z+c)/10=0 ∧ (z+1)%10+(z+c)%10=q := by
  have out := stationary_output 27 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 4+(14+(a+(z+c)/10)/10)%10=9 at e0
  change (a+1)%10+(a+(z+c)/10)%10=7 at e1
  change (z+(a+1)/10)%10+(z+c)%10=q at e2
  have hj : (z+c)/10≤1 := by omega
  have hm : (a+(z+c)/10)/10≤1 := by omega
  have outer : (a+(z+c)/10)/10=1 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have first := digit_high_one a ((z+c)/10) 7 ha hj outer (by decide) e1
  have pair : a=13 ∧ (z+c)/10=0 := by omega
  rw [pair.1] at e2
  change (z+1)%10+(z+c)%10=q at e2
  exact ⟨pair.1,pair.2,e2⟩

private theorem phase26_five_third_range (x c T : Nat)
    (hx : x≤18) (hc : c≤1) (hT : T≤9)
    (he : partialEdgeB 26 [17,5,x] [14,13,T] c=true) :
    x≤4 ∨ (10≤x ∧ x≤13) := by
  have out := stationary_output 26 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change x%10+(5+(x+c)/10)%10=T at e2
  have hk : (x+c)/10≤1 := by omega
  have small : 5+(x+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small] at e2
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases bits with bit | bit
  · rw [bit] at e2
    exact Or.inl (by omega)
  · rw [bit] at e2
    exact Or.inr ⟨by omega,by omega⟩

private theorem phase25_profile_inverse (q c x : Nat)
    (hq : q≤18) (hc : c≤1)
    (hx : x≤4 ∨ (10≤x ∧ x≤13))
    (he : partialEdgeB 25 [8,12,q] [17,5,x] c=true) :
    (q=9 ∧ c=1 ∧ x=0) ∨
    (q=10 ∧ x=1+c) ∨
    (q=11 ∧ x=3+c) ∨
    (q=14 ∧ c=1 ∧ x=10) ∨
    (q=15 ∧ x=11+c) ∨
    (q=16 ∧ c=0 ∧ x=13) := by
  have out := stationary_output 25 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 2+(12+(q+c)/10)%10=5 at e1
  change (q+1)%10+(q+c)%10=x at e2
  have hk : (q+c)/10≤1 := by omega
  have high : (q+c)/10=1 := by
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e1
    · exact bit
  by_cases hq9 : q=9
  · have hc1 : c=1 := by omega
    have hx0 : x=0 := by simpa [hq9,hc1] using e2.symm
    exact Or.inl ⟨hq9,hc1,hx0⟩
  · have large : 10≤q := by omega
    have low : (q+1)%10=q-9 := by omega
    have highdigit : (q+c)%10=q+c-10 := by omega
    rw [low,highdigit] at e2
    have linear : x+19=2*q+c := by omega
    have choices : q=10 ∨ q=11 ∨ q=14 ∨ q=15 ∨ q=16 := by
      rcases hx with small | large
      · omega
      · omega
    rcases choices with h10 | h11 | h14 | h15 | h16
    · exact Or.inr (Or.inl ⟨h10,by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h11,by omega⟩))
    · have hc1 : c=1 := by
        rcases hx with small | large <;> omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h14,hc1,by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h15,by omega⟩))))
    · have hc0 : c=0 := by
        rcases hx with small | large <;> omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h16,hc0,by omega⟩))))

/-- Original26 third lies in0..4 or10..13, using the SAME27/28 edge. -/
theorem caps_phase26_third_small_domains
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+26) []).getD 2 0≤4 ∨
    (10≤(rows.getD (b+26) []).getD 2 0 ∧
      (rows.getD (b+26) []).getD 2 0≤13) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 26 2≤4 ∨ (10≤a 26 2 ∧ a 26 2≤13)
  have core := Terminal25SecondTwelve.caps_phase25_to28_seconds width rows hc b hb
  have second26 : a 26 1=5 := core.2.2.1
  have second27 : a 27 1=13 := core.2.2.2.1
  have second28 : a 28 1=7 := core.2.2.2.2.2
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤28) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have triples (s : Nat) (hs : s≤28) :
      (Q s).take 3=[a s 0,a s 1,a s 2] :=
    three_prefix (Q s) (by have := hlen s hs; omega)
  have hhead (s : Nat) (hs0 : 26≤s) (hs1 : s≤28) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+26)).getD (cut (b+26)%20) 0=17 ∧
      (leftRow (b+27)).getD (cut (b+27)%20) 0=14 ∧
      (leftRow (b+28)).getD (cut (b+28)%20) 0=9 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head26 := (hhead 26 (by decide) (by decide)).trans ports.1
  have head27 := (hhead 27 (by decide) (by decide)).trans ports.2.1
  have head28 := (hhead 28 (by decide) (by decide)).trans ports.2.2
  have p26 : (Q 26).take 3=[17,5,a 26 2] := by
    simpa only [head26,second26] using triples 26 (by decide)
  have p27 : (Q 27).take 3=[14,13,a 27 2] := by
    simpa only [head27,second27] using triples 27 (by decide)
  have p28 : (Q 28).take 3=[9,7,a 28 2] := by
    simpa only [head28,second28] using triples 28 (by decide)
  have e27 := caps_window_partial_edge width rows hc b hb
    27 (by decide) 3 (by decide) hw3
  change partialEdgeB 27 ((Q 27).take 3) ((Q 28).take 3) (c 27 3)=true at e27
  rw [p27,p28] at e27
  have g27 := partial_bounds 27 _ _ _ e27
  have data27 := phase27_seven_inverse 13 (a 27 2) (c 27 3) (a 28 2)
    (by decide) (g27.1 _ (by simp)) g27.2 e27
  have upper27 : a 27 2≤9 := by
    have hz := data27.2.1
    omega
  have e26 := caps_window_partial_edge width rows hc b hb
    26 (by decide) 3 (by decide) hw3
  change partialEdgeB 26 ((Q 26).take 3) ((Q 27).take 3) (c 26 3)=true at e26
  rw [p26,p27] at e26
  have g26 := partial_bounds 26 _ _ _ e26
  exact phase26_five_third_range (a 26 2) (c 26 3) (a 27 2)
    (g26.1 _ (by simp)) g26.2 upper27 e26

/-- The six exact actual25-third/actual26-third cases retain H25(3). -/
theorem caps_phase25_third_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    let q := (rows.getD (b+25) []).getD 2 0
    let c := highCarry (b+25) (rows.getD (b+25) []) 3
    let x := (rows.getD (b+26) []).getD 2 0
    (q=9 ∧ c=1 ∧ x=0) ∨
    (q=10 ∧ x=1+c) ∨
    (q=11 ∧ x=3+c) ∨
    (q=14 ∧ c=1 ∧ x=10) ∨
    (q=15 ∧ x=11+c) ∨
    (q=16 ∧ c=0 ∧ x=13) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c := highCarry (b+25) (Q 25) 3
  change (a 25 2=9 ∧ c=1 ∧ a 26 2=0) ∨
    (a 25 2=10 ∧ a 26 2=1+c) ∨
    (a 25 2=11 ∧ a 26 2=3+c) ∨
    (a 25 2=14 ∧ c=1 ∧ a 26 2=10) ∨
    (a 25 2=15 ∧ a 26 2=11+c) ∨
    (a 25 2=16 ∧ c=0 ∧ a 26 2=13)
  have core := Terminal25SecondTwelve.caps_phase25_to28_seconds width rows hc b hb
  have second25 : a 25 1=12 := core.1
  have second26 : a 26 1=5 := core.2.2.1
  have range26 := caps_phase26_third_small_domains width rows hc b hb
  change a 26 2≤4 ∨ (10≤a 26 2 ∧ a 26 2≤13) at range26
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤26) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have triples (s : Nat) (hs : s≤26) :
      (Q s).take 3=[a s 0,a s 1,a s 2] :=
    three_prefix (Q s) (by have := hlen s hs; omega)
  have hhead (s : Nat) (hs0 : 25≤s) (hs1 : s≤26) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+25)).getD (cut (b+25)%20) 0=8 ∧
      (leftRow (b+26)).getD (cut (b+26)%20) 0=17 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head25 := (hhead 25 (by decide) (by decide)).trans ports.1
  have head26 := (hhead 26 (by decide) (by decide)).trans ports.2
  have p25 : (Q 25).take 3=[8,12,a 25 2] := by
    simpa only [head25,second25] using triples 25 (by decide)
  have p26 : (Q 26).take 3=[17,5,a 26 2] := by
    simpa only [head26,second26] using triples 26 (by decide)
  have e25 := caps_window_partial_edge width rows hc b hb
    25 (by decide) 3 (by decide) hw3
  change partialEdgeB 25 ((Q 25).take 3) ((Q 26).take 3) c=true at e25
  rw [p25,p26] at e25
  have g25 := partial_bounds 25 _ _ _ e25
  exact phase25_profile_inverse (a 25 2) c (a 26 2)
    (g25.1 _ (by simp)) g25.2 range26 e25

private theorem phase27_thirteen_eighteen_inverse (z c R : Nat)
    (hz : z≤18) (hc : c≤1) (hzero : (z+c)/10=0)
    (hR : R=13 ∨ R=18)
    (e : (z+1)%10+(z+c)%10=R) :
    (R=13 ∧ z=6 ∧ c=0) ∨ (R=18 ∧ z=8 ∧ c=1) := by
  have hsmall : z+c<10 := by omega
  have hnotnine : z≠9 := by
    intro h9
    have hc0 : c=0 := by omega
    simp [h9,hc0] at e
    rcases hR with h13 | h18 <;> omega
  have hplus : z+1<10 := by omega
  rw [Nat.mod_eq_of_lt hplus,Nat.mod_eq_of_lt hsmall] at e
  rcases hR with h13 | h18
  · exact Or.inl ⟨h13,by omega,by omega⟩
  · exact Or.inr ⟨h18,by omega,by omega⟩

private theorem phase26_six_or_eight_inverse (x c T : Nat)
    (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 26 [17,5,x] [14,13,T] c=true) :
    (T=6 → x=1 ∨ x=10) ∧ (T=8 → x=3 ∨ x=12) := by
  have out := stationary_output 26 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change x%10+(5+(x+c)/10)%10=T at e2
  have hk : (x+c)/10≤1 := by omega
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  constructor
  · intro h6
    rcases bits with bit | bit <;> simp [bit,h6] at e2 <;> omega
  · intro h8
    rcases bits with bit | bit <;> simp [bit,h8] at e2 <;> omega

/-- A13/18 third at actual28 forces four paired actual25/26 histories.
The additional28 premise is explicit; its unconditional proof is separate. -/
theorem caps_phase25_third_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hthird : (rows.getD (b+28) []).getD 2 0=13 ∨
      (rows.getD (b+28) []).getD 2 0=18) :
    let q := (rows.getD (b+25) []).getD 2 0
    let c := highCarry (b+25) (rows.getD (b+25) []) 3
    let x := (rows.getD (b+26) []).getD 2 0
    let y := (rows.getD (b+27) []).getD 2 0
    let d := highCarry (b+27) (rows.getD (b+27) []) 3
    let R := (rows.getD (b+28) []).getD 2 0
    (R=13 ∧ y=6 ∧ d=0 ∧
      ((q=10 ∧ c=0 ∧ x=1) ∨ (q=14 ∧ c=1 ∧ x=10))) ∨
    (R=18 ∧ y=8 ∧ d=1 ∧
      ((q=11 ∧ c=0 ∧ x=3) ∨ (q=15 ∧ c=1 ∧ x=12))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 28 2=13 ∨ a 28 2=18 at hthird
  change (a 28 2=13 ∧ a 27 2=6 ∧ c 27 3=0 ∧
      ((a 25 2=10 ∧ c 25 3=0 ∧ a 26 2=1) ∨
       (a 25 2=14 ∧ c 25 3=1 ∧ a 26 2=10))) ∨
    (a 28 2=18 ∧ a 27 2=8 ∧ c 27 3=1 ∧
      ((a 25 2=11 ∧ c 25 3=0 ∧ a 26 2=3) ∨
       (a 25 2=15 ∧ c 25 3=1 ∧ a 26 2=12)))
  have profile := caps_phase25_third_profile width rows hc b hb
  change (a 25 2=9 ∧ c 25 3=1 ∧ a 26 2=0) ∨
    (a 25 2=10 ∧ a 26 2=1+c 25 3) ∨
    (a 25 2=11 ∧ a 26 2=3+c 25 3) ∨
    (a 25 2=14 ∧ c 25 3=1 ∧ a 26 2=10) ∨
    (a 25 2=15 ∧ a 26 2=11+c 25 3) ∨
    (a 25 2=16 ∧ c 25 3=0 ∧ a 26 2=13) at profile
  have core := Terminal25SecondTwelve.caps_phase25_to28_seconds width rows hc b hb
  have second26 : a 26 1=5 := core.2.2.1
  have second27 : a 27 1=13 := core.2.2.2.1
  have second28 : a 28 1=7 := core.2.2.2.2.2
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤28) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have triples (s : Nat) (hs : s≤28) :
      (Q s).take 3=[a s 0,a s 1,a s 2] :=
    three_prefix (Q s) (by have := hlen s hs; omega)
  have hhead (s : Nat) (hs0 : 26≤s) (hs1 : s≤28) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+26)).getD (cut (b+26)%20) 0=17 ∧
      (leftRow (b+27)).getD (cut (b+27)%20) 0=14 ∧
      (leftRow (b+28)).getD (cut (b+28)%20) 0=9 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head26 := (hhead 26 (by decide) (by decide)).trans ports.1
  have head27 := (hhead 27 (by decide) (by decide)).trans ports.2.1
  have head28 := (hhead 28 (by decide) (by decide)).trans ports.2.2
  have p26 : (Q 26).take 3=[17,5,a 26 2] := by
    simpa only [head26,second26] using triples 26 (by decide)
  have p27 : (Q 27).take 3=[14,13,a 27 2] := by
    simpa only [head27,second27] using triples 27 (by decide)
  have p28 : (Q 28).take 3=[9,7,a 28 2] := by
    simpa only [head28,second28] using triples 28 (by decide)
  have e27 := caps_window_partial_edge width rows hc b hb
    27 (by decide) 3 (by decide) hw3
  change partialEdgeB 27 ((Q 27).take 3) ((Q 28).take 3) (c 27 3)=true at e27
  rw [p27,p28] at e27
  have g27 := partial_bounds 27 _ _ _ e27
  have data27 := phase27_seven_inverse 13 (a 27 2) (c 27 3) (a 28 2)
    (by decide) (g27.1 _ (by simp)) g27.2 e27
  have refined27 := phase27_thirteen_eighteen_inverse
    (a 27 2) (c 27 3) (a 28 2) (g27.1 _ (by simp)) g27.2
    data27.2.1 hthird data27.2.2
  have e26 := caps_window_partial_edge width rows hc b hb
    26 (by decide) 3 (by decide) hw3
  change partialEdgeB 26 ((Q 26).take 3) ((Q 27).take 3) (c 26 3)=true at e26
  rw [p26,p27] at e26
  have g26 := partial_bounds 26 _ _ _ e26
  have choices26 := phase26_six_or_eight_inverse
    (a 26 2) (c 26 3) (a 27 2) (g26.1 _ (by simp)) g26.2 e26
  have e25 := caps_window_partial_edge width rows hc b hb
    25 (by decide) 3 (by decide) hw3
  change partialEdgeB 25 ((Q 25).take 3) ((Q 26).take 3) (c 25 3)=true at e25
  have g25 := (partial_bounds 25 _ _ _ e25).2
  rcases refined27 with thirteen | eighteen
  · refine Or.inl ⟨thirteen.1,thirteen.2.1,thirteen.2.2,?_⟩
    have xs := choices26.1 thirteen.2.1
    rcases profile with h9 | h10 | h11 | h14 | h15 | h16 <;>
      rcases xs with x1 | x10 <;> omega
  · refine Or.inr ⟨eighteen.1,eighteen.2.1,eighteen.2.2,?_⟩
    have xs := choices26.2 eighteen.2.1
    rcases profile with h9 | h10 | h11 | h14 | h15 | h16 <;>
      rcases xs with x3 | x12 <;> omega

#print axioms caps_phase26_third_small_domains
#print axioms caps_phase25_third_profile
#print axioms caps_phase25_third_refined_profile
end W20ScalarT240.Terminal25ThirdProfile
