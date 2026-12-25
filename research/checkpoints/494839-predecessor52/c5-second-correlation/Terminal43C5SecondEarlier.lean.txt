import P196.W20ScalarT240.Terminal48C5SecondEarlier
import P196.W20ScalarT240.Terminal40ZeroSevenHistory
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.JointPhysical

/-! Three correlated earlier40/39 six-prefixes for the second originalC5 history.
The common38/39 inverse is imported, not rederived.
Private list/edge projections and the fourth38 inverse are credited to
Terminal43C5FirstEarlier; quotient bits are normalized explicitly here.
SOURCE ONLY: canonical compilation, replay and axiom audit remain pending. -/
namespace W20ScalarT240.Terminal43C5SecondEarlier
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t ≠ 1) (he : partialEdgeB t Q Z c = true) :
    partialRaw t Q c = Z := by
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

private theorem phase39_first_four_five (x y c p q : Nat)
    (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (hp : p=3 ∨ p=12) (hq : q=5 ∨ q=14)
    (he : partialEdgeB 39 [10,9,13,x,y] [2,0,7,p,q] c=true) :
    (p=3 ∧ q=5 ∧ x=1 ∧ y=2) ∨
    (p=3 ∧ q=14 ∧ x=1 ∧ y=7) ∨
    (p=12 ∧ q=5 ∧ x=5 ∧ y=12) ∨
    (p=12 ∧ q=14 ∧ x=5 ∧ y=17) := by
  have out := stationary_output 39 _ _ _ (by decide) he
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 4+(13+(x+(y+c)/10)/10)%10=7 at h2
  change (x+1)%10+(x+(y+c)/10)%10=p at h3
  change (y+(x+1)/10)%10+(y+c)%10=q at h4
  have hk : (y+c)/10≤1 := by omega
  have hj : (x+(y+c)/10)/10≤1 := by omega
  have hzero : (x+(y+c)/10)/10=0 := by
    have hh : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hh with h0 | h1
    · exact h0
    · simp only [h1] at h2 <;> omega
  have hsmall : x+(y+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at h3
  have options : (p=3 ∧ x=1 ∧ (y+c)/10=0) ∨
      (p=12 ∧ x=5 ∧ (y+c)/10=1) := by
    have bits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases bits with h0 | h1
    · rw [h0] at h3
      rcases hp with hp3 | hp12
      · exact Or.inl ⟨hp3,by omega,h0⟩
      · omega
    · rw [h1] at h3
      rcases hp with hp3 | hp12
      · omega
      · exact Or.inr ⟨hp12,by omega,h1⟩
  rcases options with ⟨hp3,hx1,hk0⟩ | ⟨hp12,hx5,hk1⟩
  · rw [hx1] at h4
    change y%10+(y+c)%10=q at h4
    rcases hq with hq5 | hq14
    · exact Or.inl ⟨hp3,hq5,hx1,by omega⟩
    · exact Or.inr (Or.inl ⟨hp3,hq14,hx1,by omega⟩)
  · rw [hx5] at h4
    change y%10+(y+c)%10=q at h4
    rcases hq with hq5 | hq14
    · exact Or.inr (Or.inr (Or.inl ⟨hp12,hq5,hx5,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hp12,hq14,hx5,by omega⟩))

private theorem phase38_fourth (r c x : Nat)
    (hr : r≤18) (hc : c≤1) (hx : x=1 ∨ x=5)
    (he : partialEdgeB 38 [6,3,9,r] [10,9,13,x] c=true) :
    r=x+10 := by
  have out := stationary_output 38 _ _ _ (by decide) he
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 9+(3+(9+(r+c)/10)/10)%10=13 at h2
  change r%10+(9+(r+c)/10)%10=x at h3
  have hbit : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  have hnear : (r+c)/10=1 := by
    rcases hbit with h0 | h1
    · simp only [h0] at h2 <;> omega
    · exact h1
  rw [hnear] at h3
  change r%10=x at h3
  rcases hx with hx1 | hx5 <;> omega

private theorem phase38_fifth_upper (s c y : Nat)
    (hs : s≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,3,9,15,s] [10,9,13,5,y] c=true) :
    y≤15 := by
  have h := congrArg (fun P : List Nat => P.getD 4 0)
    (stationary_output 38 _ _ _ (by decide) he)
  change (s+1)%10+(15+(s+c)/10)%10=y at h
  have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
  have hlo : (s+1)%10<10 := Nat.mod_lt _ (by decide)
  rcases bits with hbit | hbit <;> simp only [hbit] at h <;> omega

private theorem phase39_bad_left_sixth (t c f : Nat)
    (ht : t≤18) (hc : c≤1) (hf : f=3 ∨ f=12)
    (he : partialEdgeB 39 [10,9,13,1,2,t] [2,0,7,3,5,f] c=true) :
    11≤t := by
  have out := stationary_output 39 _ _ _ (by decide) he
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have h5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change 2+(2+(t+c)/10)%10=5 at h4
  change t%10+(t+c)%10=f at h5
  have bits : (t+c)/10=0 ∨ (t+c)/10=1 := by omega
  have hk1 : (t+c)/10=1 := by
    rcases bits with h0 | h1
    · simp only [h0] at h4 <;> omega
    · exact h1
  rcases hf with hf3 | hf12 <;> omega

private theorem phase38_bad_left_sixth_upper (s u c t : Nat)
    (hs : s≤18) (hu : u≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,3,9,11,s,u] [10,9,13,1,2,t] c=true) :
    t≤10 := by
  have out := stationary_output 38 _ _ _ (by decide) he
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have h5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change (s+1)%10+(11+(s+(u+c)/10)/10)%10=2 at h4
  change (u+(s+1)/10)%10+(s+(u+c)/10)%10=t at h5
  have hk : (u+c)/10≤1 := by omega
  have hj : (s+(u+c)/10)/10≤1 := by omega
  have choices : s=0 ∨ (s=9 ∧ (u+c)/10=1) := by
    have outer : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
    have inner : (s+(u+c)/10)/10=0 ∨ (s+(u+c)/10)/10=1 := by omega
    rcases inner with hj0 | hj1
    · rw [hj0] at h4
      rcases outer with hk0 | hk1
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    · rw [hj1] at h4
      exact Or.inr ⟨by omega,by omega⟩
  rcases choices with hs0 | ⟨hs9,hk1⟩
  · rw [hs0] at h5
    change u%10+((u+c)/10)%10=t at h5
    rw [Nat.mod_eq_of_lt (show (u+c)/10<10 by omega)] at h5
    have hlow : u%10<10 := Nat.mod_lt _ (by decide)
    omega
  · rw [hs9,hk1] at h5
    change (u+1)%10=t at h5
    have hlow : (u+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

private theorem phase39_left_sixth (t c f : Nat)
    (ht : t≤18) (hc : c≤1) (hf : f=3 ∨ f=12)
    (he : partialEdgeB 39 [10,9,13,1,7,t] [2,0,7,3,14,f] c=true) :
    (f=3 ∧ t=1 ∧ c=1) ∨ (f=12 ∧ t=6 ∧ c=0) := by
  have out := stationary_output 39 _ _ _ (by decide) he
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have h5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change 7+(7+(t+c)/10)%10=14 at h4
  change t%10+(t+c)%10=f at h5
  have bits : (t+c)/10=0 ∨ (t+c)/10=1 := by omega
  have hk0 : (t+c)/10=0 := by
    rcases bits with h0 | h1
    · exact h0
    · simp only [h1] at h4 <;> omega
  have hsmall : t+c<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (show t<10 by omega)] at h5
  rcases hf with hf3 | hf12
  · exact Or.inl ⟨hf3,by omega,by omega⟩
  · exact Or.inr ⟨hf12,by omega,by omega⟩

private theorem phase38_left_sixth_lower (s u c t : Nat)
    (hs : s≤18) (hu : u≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,3,9,11,s,u] [10,9,13,1,7,t] c=true) :
    4≤t := by
  have out := stationary_output 38 _ _ _ (by decide) he
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have h5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change (s+1)%10+(11+(s+(u+c)/10)/10)%10=7 at h4
  change (u+(s+1)/10)%10+(s+(u+c)/10)%10=t at h5
  have hk : (u+c)/10≤1 := by omega
  have hj : (s+(u+c)/10)/10≤1 := by omega
  have choices : s=5 ∨ s=14 := by
    have bits : (s+(u+c)/10)/10=0 ∨ (s+(u+c)/10)/10=1 := by omega
    rcases bits with h0 | h1
    · rw [h0] at h4
      exact Or.inl (by omega)
    · rw [h1] at h4
      exact Or.inr (by omega)
  have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
  rcases choices with hs5 | hs14
  · rw [hs5] at h5
    change u%10+(5+(u+c)/10)%10=t at h5
    rw [Nat.mod_eq_of_lt (show 5+(u+c)/10<10 by omega)] at h5
    omega
  · rw [hs14] at h5
    change (u+1)%10+(14+(u+c)/10)%10=t at h5
    rcases bits with h0 | h1
    · simp only [h0] at h5
      omega
    · simp only [h1] at h5
      omega

private theorem phase39_right_sixth (t c f : Nat)
    (ht : t≤18) (hc : c≤1) (hf : f=3 ∨ f=12)
    (he : partialEdgeB 39 [10,9,13,5,12,t] [2,0,7,12,5,f] c=true) :
    (f=3 ∧ t=11 ∧ c=0) ∨ (f=12 ∧ t=15 ∧ c=1) := by
  have out := stationary_output 39 _ _ _ (by decide) he
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have h5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change 2+(12+(t+c)/10)%10=5 at h4
  change (t+1)%10+(t+c)%10=f at h5
  have bits : (t+c)/10=0 ∨ (t+c)/10=1 := by omega
  have hk1 : (t+c)/10=1 := by
    rcases bits with h0 | h1
    · simp only [h0] at h4 <;> omega
    · exact h1
  rcases hf with hf3 | hf12
  · exact Or.inl ⟨hf3,by omega,by omega⟩
  · exact Or.inr ⟨hf12,by omega,by omega⟩

/-- The second original43 six-prefix leaves three correlated same40/39
histories. Every carry in the conclusion belongs to the actual39 row. -/
theorem caps_phase43_c5_second_earlier_six_profile
    (width : Nat) (rows : List (List Nat)) (hw7 : 7≤width)
    (hc : capsB width rows=true) (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 6=[11,10,6,8,15,8]) :
    ((rows.getD (b+40) []).take 6=[2,0,7,3,14,12] ∧
     (rows.getD (b+39) []).take 6=[10,9,13,1,7,6] ∧
     highCarry (b+39) (rows.getD (b+39) []) 6=0) ∨
    ((rows.getD (b+40) []).take 6=[2,0,7,12,5,3] ∧
     (rows.getD (b+39) []).take 6=[10,9,13,5,12,11] ∧
     highCarry (b+39) (rows.getD (b+39) []) 6=0) ∨
    ((rows.getD (b+40) []).take 6=[2,0,7,12,5,12] ∧
     (rows.getD (b+39) []).take 6=[10,9,13,5,12,15] ∧
     highCarry (b+39) (rows.getD (b+39) []) 6=1) := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let p := (Q 40).getD 3 0
  let q := (Q 40).getD 4 0
  let f := (Q 40).getD 5 0
  let x := (Q 39).getD 3 0
  let y := (Q 39).getD 4 0
  let t := (Q 39).getD 5 0
  let r := (Q 38).getD 3 0
  let s := (Q 38).getD 4 0
  let u := (Q 38).getD 5 0
  change (Q 43).take 6=[11,10,6,8,15,8] at h43
  have hw6 : 6≤width := by omega
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤43) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  obtain ⟨_,_,_,p40three,hp,hq,hf,_⟩ :=
    Terminal48C5SecondEarlier.caps_phase43_c5_second_history
      width rows hw7 hc b hb h43
  change (Q 40).take 3=[2,0,7] at p40three
  change p=3 ∨ p=12 at hp
  change q=5 ∨ q=14 at hq
  change f=3 ∨ f=12 at hf
  obtain ⟨p39three,_,p38three,_⟩ :=
    Terminal40ZeroSevenHistory.caps_phase40_zero_seven_history
      width rows hc b hb p40three
  change (Q 39).take 3=[10,9,13] at p39three
  change (Q 38).take 3=[6,3,9] at p38three
  have p40four : (Q 40).take 4=[2,0,7,p] := by
    rw [take_succ_getD (Q 40) 3 (by have := hlen 40 (by decide); omega),p40three] <;> rfl
  have p40five : (Q 40).take 5=[2,0,7,p,q] := by
    rw [take_succ_getD (Q 40) 4 (by have := hlen 40 (by decide); omega),p40four] <;> rfl
  have p40six : (Q 40).take 6=[2,0,7,p,q,f] := by
    rw [take_succ_getD (Q 40) 5 (by have := hlen 40 (by decide); omega),p40five] <;> rfl
  have p39four : (Q 39).take 4=[10,9,13,x] := by
    rw [take_succ_getD (Q 39) 3 (by have := hlen 39 (by decide); omega),p39three] <;> rfl
  have p39five : (Q 39).take 5=[10,9,13,x,y] := by
    rw [take_succ_getD (Q 39) 4 (by have := hlen 39 (by decide); omega),p39four] <;> rfl
  have p39six : (Q 39).take 6=[10,9,13,x,y,t] := by
    rw [take_succ_getD (Q 39) 5 (by have := hlen 39 (by decide); omega),p39five] <;> rfl
  have p38four : (Q 38).take 4=[6,3,9,r] := by
    rw [take_succ_getD (Q 38) 3 (by have := hlen 38 (by decide); omega),p38three] <;> rfl
  have p38five : (Q 38).take 5=[6,3,9,r,s] := by
    rw [take_succ_getD (Q 38) 4 (by have := hlen 38 (by decide); omega),p38four] <;> rfl
  have p38six : (Q 38).take 6=[6,3,9,r,s,u] := by
    rw [take_succ_getD (Q 38) 5 (by have := hlen 38 (by decide); omega),p38five] <;> rfl
  have e39five := caps_window_partial_edge width rows hc b hb
    39 (by decide) 5 (by decide) hw5
  change partialEdgeB 39 ((Q 39).take 5) ((Q 40).take 5) (c 39 5)=true at e39five
  rw [p39five,p40five] at e39five
  have g39five := partial_bounds 39 _ _ _ e39five
  have choices := phase39_first_four_five x y (c 39 5) p q
    (g39five.1 _ (by simp)) (g39five.1 _ (by simp)) g39five.2 hp hq e39five
  have hx15 : x=1 ∨ x=5 := by omega
  have e38four := caps_window_partial_edge width rows hc b hb
    38 (by decide) 4 (by decide) hw4
  change partialEdgeB 38 ((Q 38).take 4) ((Q 39).take 4) (c 38 4)=true at e38four
  rw [p38four,p39four] at e38four
  have g38four := partial_bounds 38 _ _ _ e38four
  have hrx := phase38_fourth r (c 38 4) x
    (g38four.1 _ (by simp)) g38four.2 hx15 e38four
  have exact40 (P R F : Nat) (hP : p=P) (hR : q=R) (hF : f=F) :
      (Q 40).take 6=[2,0,7,P,R,F] := by
    simpa only [hP,hR,hF] using p40six
  have exact39 (X Y T : Nat) (hX : x=X) (hY : y=Y) (hT : t=T) :
      (Q 39).take 6=[10,9,13,X,Y,T] := by
    simpa only [hX,hY,hT] using p39six
  rcases choices with ⟨hp3,hq5,hx1,hy2⟩ | ⟨hp3,hq14,hx1,hy7⟩ |
      ⟨hp12,hq5,hx5,hy12⟩ | ⟨hp12,hq14,hx5,hy17⟩
  · exfalso
    have hr11 : r=11 := by omega
    have e39six := caps_window_partial_edge width rows hc b hb
      39 (by decide) 6 (by decide) hw6
    change partialEdgeB 39 ((Q 39).take 6) ((Q 40).take 6) (c 39 6)=true at e39six
    rw [p39six,p40six,hx1,hy2,hp3,hq5] at e39six
    have g39six := partial_bounds 39 _ _ _ e39six
    have lower := phase39_bad_left_sixth t (c 39 6) f
      (g39six.1 _ (by simp)) g39six.2 hf e39six
    have e38six := caps_window_partial_edge width rows hc b hb
      38 (by decide) 6 (by decide) hw6
    change partialEdgeB 38 ((Q 38).take 6) ((Q 39).take 6) (c 38 6)=true at e38six
    rw [p38six,p39six,hr11,hx1,hy2] at e38six
    have g38six := partial_bounds 38 _ _ _ e38six
    have upper := phase38_bad_left_sixth_upper s u (c 38 6) t
      (g38six.1 _ (by simp)) (g38six.1 _ (by simp)) g38six.2 e38six
    omega
  · have hr11 : r=11 := by omega
    have e39six := caps_window_partial_edge width rows hc b hb
      39 (by decide) 6 (by decide) hw6
    change partialEdgeB 39 ((Q 39).take 6) ((Q 40).take 6) (c 39 6)=true at e39six
    rw [p39six,p40six,hx1,hy7,hp3,hq14] at e39six
    have g39six := partial_bounds 39 _ _ _ e39six
    have possibilities := phase39_left_sixth t (c 39 6) f
      (g39six.1 _ (by simp)) g39six.2 hf e39six
    have e38six := caps_window_partial_edge width rows hc b hb
      38 (by decide) 6 (by decide) hw6
    change partialEdgeB 38 ((Q 38).take 6) ((Q 39).take 6) (c 38 6)=true at e38six
    rw [p38six,p39six,hr11,hx1,hy7] at e38six
    have g38six := partial_bounds 38 _ _ _ e38six
    have lower := phase38_left_sixth_lower s u (c 38 6) t
      (g38six.1 _ (by simp)) (g38six.1 _ (by simp)) g38six.2 e38six
    rcases possibilities with ⟨hf3,ht1,hc1⟩ | ⟨hf12,ht6,hc0⟩
    · omega
    · exact Or.inl ⟨exact40 3 14 12 hp3 hq14 hf12,
        exact39 1 7 6 hx1 hy7 ht6,hc0⟩
  · have e39six := caps_window_partial_edge width rows hc b hb
      39 (by decide) 6 (by decide) hw6
    change partialEdgeB 39 ((Q 39).take 6) ((Q 40).take 6) (c 39 6)=true at e39six
    rw [p39six,p40six,hx5,hy12,hp12,hq5] at e39six
    have g39six := partial_bounds 39 _ _ _ e39six
    have possibilities := phase39_right_sixth t (c 39 6) f
      (g39six.1 _ (by simp)) g39six.2 hf e39six
    rcases possibilities with ⟨hf3,ht11,hc0⟩ | ⟨hf12,ht15,hc1⟩
    · exact Or.inr (Or.inl ⟨exact40 12 5 3 hp12 hq5 hf3,
        exact39 5 12 11 hx5 hy12 ht11,hc0⟩)
    · exact Or.inr (Or.inr ⟨exact40 12 5 12 hp12 hq5 hf12,
        exact39 5 12 15 hx5 hy12 ht15,hc1⟩)
  · exfalso
    have hr15 : r=15 := by omega
    have e38five := caps_window_partial_edge width rows hc b hb
      38 (by decide) 5 (by decide) hw5
    change partialEdgeB 38 ((Q 38).take 5) ((Q 39).take 5) (c 38 5)=true at e38five
    rw [p38five,p39five,hr15,hx5] at e38five
    have g38five := partial_bounds 38 _ _ _ e38five
    have upper := phase38_fifth_upper s (c 38 5) y
      (g38five.1 _ (by simp)) g38five.2 e38five
    omega

/-- The original C5 branch supplies width7; the same second43 prefix selects
the correlated three-history consequence above. -/
theorem caps_phase48_c_five_second_earlier_six_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,3,14,10,5])
    (h43 : (rows.getD (b+43) []).take 6=[11,10,6,8,15,8]) :
    ((rows.getD (b+40) []).take 6=[2,0,7,3,14,12] ∧
     (rows.getD (b+39) []).take 6=[10,9,13,1,7,6] ∧
     highCarry (b+39) (rows.getD (b+39) []) 6=0) ∨
    ((rows.getD (b+40) []).take 6=[2,0,7,12,5,3] ∧
     (rows.getD (b+39) []).take 6=[10,9,13,5,12,11] ∧
     highCarry (b+39) (rows.getD (b+39) []) 6=0) ∨
    ((rows.getD (b+40) []).take 6=[2,0,7,12,5,12] ∧
     (rows.getD (b+39) []).take 6=[10,9,13,5,12,15] ∧
     highCarry (b+39) (rows.getD (b+39) []) 6=1) :=
  caps_phase43_c5_second_earlier_six_profile width rows
    (Terminal48C5Earlier.caps_phase48_c_five_width_seven width rows hc b hb h48)
    hc b hb h43

#print axioms caps_phase43_c5_second_earlier_six_profile
#print axioms caps_phase48_c_five_second_earlier_six_profile
end W20ScalarT240.Terminal43C5SecondEarlier
