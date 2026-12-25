import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal25SecondTwelve

/-!
Original moving24 with actual25 second12 leaves three source profiles.
The candidate actual24[14,12,18] forces actual23[16,15,18].
The SAME actual22 edge with target second15 bounds its target third by16.
Thus actual24 second is3, and the SAME23 edge forces second11/H23(2)=0.
All unknown rows and carries remain physical and independent at b0/80/160.
Seven private helpers are exact credited copies from sourcec04b.
SOURCE ONLY: independent review, native compilation and official replay pending.
-/
namespace W20ScalarT240.Terminal24SecondThree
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

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  rw [h2,h1] <;> rfl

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

private theorem phase24_second_twelve_inverse (p q c : Nat)
    (hp : p≤18) (hq : q≤18) (hc : c≤1)
    (he : partialEdgeB 24 [14,p,q] [8,12] c=true) :
    (p=3 ∧ ((q=9 ∧ c=0) ∨ q=18)) ∨ (p=12 ∧ q=18) := by
  have out := moving_output 24 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change (p+1)%10+(14+(p+(q+c)/10)/10)%10=8 at e0
  change (q+(p+1)/10)%10+(p+(q+c)/10)%10=12 at e1
  have hk : (q+c)/10≤1 := by omega
  have hj : (p+(q+c)/10)/10≤1 := by omega
  have choices : p=3 ∨ p=12 := by
    have bits : (p+(q+c)/10)/10=0 ∨ (p+(q+c)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e0 <;> omega
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases choices with rfl | rfl
  · refine Or.inl ⟨rfl,?_⟩
    rcases bits with bit | bit
    · simp [bit] at e1
      exact Or.inl ⟨by omega,by omega⟩
    · simp [bit] at e1
      exact Or.inr (by omega)
  · refine Or.inr ⟨rfl,?_⟩
    rcases bits with bit | bit <;> simp [bit] at e1 <;> omega

private theorem phase23_twelve_eighteen_inverse (p q c : Nat)
    (hp : p≤18) (hq : q≤18) (hc : c≤1)
    (he : partialEdgeB 23 [16,p,q] [14,12,18] c=true) :
    p=15 ∧ q=18 := by
  have out := stationary_output 23 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 7+(16+(p+(q+c)/10)/10)%10=14 at e0
  change (p+1)%10+(p+(q+c)/10)%10=12 at e1
  change (q+(p+1)/10)%10+(q+c)%10=18 at e2
  have hk : (q+c)/10≤1 := by omega
  have hj : (p+(q+c)/10)/10≤1 := by omega
  have high : (p+(q+c)/10)/10=1 := by
    have bits : (p+(q+c)/10)/10=0 ∨ (p+(q+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have ep := digit_high_one p ((q+c)/10) 12 hp hk high (by decide) e1
  have p15 : p=15 := by omega
  have qhigh : (q+c)/10=1 := by omega
  have e2' : (q+1)%10+(q+c)%10=18 := by simpa only [p15] using e2
  have eq := digit_high_one q c 18 hq hc qhigh (by decide) e2'
  exact ⟨p15,by omega⟩

private theorem phase22_fifteen_third_upper (p q c T : Nat)
    (hp : p≤18) (hq : q≤18) (hc : c≤1)
    (he : partialEdgeB 22 [18,p,q] [16,15,T] c=true) :
    T≤16 := by
  have out := stationary_output 22 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (p+1)%10+(18+(p+(q+c)/10)/10)%10=15 at e1
  change (q+(p+1)/10)%10+(p+(q+c)/10)%10=T at e2
  have hk : (q+c)/10≤1 := by omega
  have hj : (p+(q+c)/10)/10≤1 := by omega
  have choices : p=6 ∨ p=15 := by
    have bits : (p+(q+c)/10)/10=0 ∨ (p+(q+c)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
  have high : (p+(q+c)/10)%10≤7 := by
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases choices with rfl | rfl <;>
      rcases bits with bit | bit <;> simp [bit]
  have low : (q+(p+1)/10)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem phase23_second_three_inverse (p c : Nat)
    (hp : p≤18) (hc : c≤1)
    (he : partialEdgeB 23 [16,p] [14,3] c=true) :
    p=11 ∧ c=0 := by
  have out := stationary_output 23 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change 7+(16+(p+c)/10)%10=14 at e0
  change (p+1)%10+(p+c)%10=3 at e1
  have hk : (p+c)/10≤1 := by omega
  have high : (p+c)/10=1 := by
    have bits : (p+c)/10=0 ∨ (p+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have ep := digit_high_one p c 3 hp hc high (by decide) e1
  exact ⟨by omega,by omega⟩

/-- Original caps force the same23 second/carry and the actual24 second/third profile. -/
theorem caps_phase23_and24_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+23) []).getD 1 0=11 ∧
    highCarry (b+23) (rows.getD (b+23) []) 2=0 ∧
    (rows.getD (b+24) []).getD 1 0=3 ∧
    (((rows.getD (b+24) []).getD 2 0=9 ∧
        highCarry (b+24) (rows.getD (b+24) []) 3=0) ∨
      (rows.getD (b+24) []).getD 2 0=18) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 23 1=11 ∧ c 23 2=0 ∧ a 24 1=3 ∧
    ((a 24 2=9 ∧ c 24 3=0) ∨ a 24 2=18)
  have second25 := (Terminal25SecondTwelve.caps_phase25_to28_seconds
    width rows hc b hb).1
  change a 25 1=12 at second25
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw2 : 2≤width := by omega
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have triples (s : Nat) (hs : s≤25) :
      (Q s).take 3=[a s 0,a s 1,a s 2] :=
    three_prefix (Q s) (by have := hlen s hs; omega)
  have pairs (s : Nat) (hs : s≤25) :
      (Q s).take 2=[a s 0,a s 1] :=
    two_prefix (Q s) (by have := hlen s hs; omega)
  have hhead (s : Nat) (hs0 : 22≤s) (hs1 : s≤25) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+22)).getD (cut (b+22)%20) 0=18 ∧
      (leftRow (b+23)).getD (cut (b+23)%20) 0=16 ∧
      (leftRow (b+24)).getD (cut (b+24)%20) 0=14 ∧
      (leftRow (b+25)).getD (cut (b+25)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head22 := (hhead 22 (by decide) (by decide)).trans ports.1
  have head23 := (hhead 23 (by decide) (by decide)).trans ports.2.1
  have head24 := (hhead 24 (by decide) (by decide)).trans ports.2.2.1
  have head25 := (hhead 25 (by decide) (by decide)).trans ports.2.2.2
  have p22 : (Q 22).take 3=[18,a 22 1,a 22 2] := by
    simpa only [head22] using triples 22 (by decide)
  have p23 : (Q 23).take 3=[16,a 23 1,a 23 2] := by
    simpa only [head23] using triples 23 (by decide)
  have p24 : (Q 24).take 3=[14,a 24 1,a 24 2] := by
    simpa only [head24] using triples 24 (by decide)
  have p25 : (Q 25).take 2=[8,12] := by
    simpa only [head25,second25] using pairs 25 (by decide)
  have edge24 := caps_window_partial_edge width rows hc b hb
    24 (by decide) 3 (by decide) hw3
  change partialEdgeB 24 ((Q 24).take 3) ((Q 25).take 2) (c 24 3)=true at edge24
  rw [p24,p25] at edge24
  have bounds24 := partial_bounds 24 _ _ _ edge24
  have choices := phase24_second_twelve_inverse (a 24 1) (a 24 2) (c 24 3)
    (bounds24.1 _ (by simp)) (bounds24.1 _ (by simp)) bounds24.2 edge24
  have good : a 24 1=3 ∧ ((a 24 2=9 ∧ c 24 3=0) ∨ a 24 2=18) := by
    rcases choices with good | bad
    · exact good
    · have edge23 := caps_window_partial_edge width rows hc b hb
        23 (by decide) 3 (by decide) hw3
      change partialEdgeB 23 ((Q 23).take 3) ((Q 24).take 3) (c 23 3)=true at edge23
      rw [p23,p24,bad.1,bad.2] at edge23
      have bounds23 := partial_bounds 23 _ _ _ edge23
      have forced := phase23_twelve_eighteen_inverse (a 23 1) (a 23 2) (c 23 3)
        (bounds23.1 _ (by simp)) (bounds23.1 _ (by simp)) bounds23.2 edge23
      have edge22 := caps_window_partial_edge width rows hc b hb
        22 (by decide) 3 (by decide) hw3
      change partialEdgeB 22 ((Q 22).take 3) ((Q 23).take 3) (c 22 3)=true at edge22
      rw [p22,p23,forced.1,forced.2] at edge22
      have bounds22 := partial_bounds 22 _ _ _ edge22
      have impossible := phase22_fifteen_third_upper (a 22 1) (a 22 2) (c 22 3) 18
        (bounds22.1 _ (by simp)) (bounds22.1 _ (by simp)) bounds22.2 edge22
      omega
  have p23two : (Q 23).take 2=[16,a 23 1] := by
    simpa only [head23] using pairs 23 (by decide)
  have p24two : (Q 24).take 2=[14,3] := by
    simpa only [head24,good.1] using pairs 24 (by decide)
  have edge23two := caps_window_partial_edge width rows hc b hb
    23 (by decide) 2 (by decide) hw2
  change partialEdgeB 23 ((Q 23).take 2) ((Q 24).take 2) (c 23 2)=true at edge23two
  rw [p23two,p24two] at edge23two
  have bounds23two := partial_bounds 23 _ _ _ edge23two
  have forced23 := phase23_second_three_inverse (a 23 1) (c 23 2)
    (bounds23two.1 _ (by simp)) bounds23two.2 edge23two
  exact ⟨forced23.1,forced23.2,good.1,good.2⟩

#print axioms caps_phase23_and24_profile
end W20ScalarT240.Terminal24SecondThree
