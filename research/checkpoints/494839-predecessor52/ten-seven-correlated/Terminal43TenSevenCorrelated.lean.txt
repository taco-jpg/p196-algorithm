import P196.W20ScalarT240.Terminal43TenSevenEarlier
import P196.W20ScalarT240.Terminal40ZeroSevenHistory
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Three necessary same40/39 six-prefix profiles for actual43 [11,10,7,3,10].
The original40..42 and38/39 headers are imported, not rederived.
Five private structural/phase38 helpers are exact credited copies from
Terminal43C5FirstEarlier d66b8a3b; the new equations retain each actual depth.
SOURCE ONLY: compilation, official replay and axiom audit are pending. -/
namespace W20ScalarT240.Terminal43TenSevenCorrelated
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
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

private theorem phase38_fourth (r c x : Nat)
    (hr : r≤18) (hc : c≤1) (hx : x=1 ∨ x=5)
    (he : partialEdgeB 38 [6,3,9,r] [10,9,13,x] c=true) :
    r=x+10 := by
  have out := stationary_output 38 _ _ _ (by decide) he
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 9+(3+(9+(r+c)/10)/10)%10=13 at h2
  change r%10+(9+(r+c)/10)%10=x at h3
  have hbit : (r+c)/10≤1 := by omega
  have hnear : (r+c)/10=1 := by omega
  rw [hnear] at h3
  rcases hx with hx1 | hx5 <;> omega

private theorem phase38_fifth_upper (s c y : Nat)
    (hs : s≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,3,9,15,s] [10,9,13,5,y] c=true) :
    y≤15 := by
  have h := congrArg (fun P : List Nat => P.getD 4 0)
    (stationary_output 38 _ _ _ (by decide) he)
  change (s+1)%10+(15+(s+c)/10)%10=y at h
  have hbit : (s+c)/10≤1 := by omega
  have hlo : (s+1)%10<10 := Nat.mod_lt _ (by decide)
  have hhi : (15+(s+c)/10)%10≤6 := by omega
  omega

private theorem phase39_ten_seven_four_five (x y c p q : Nat)
    (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (hp : p=3 ∨ p=12) (hq : q=7 ∨ q=16)
    (he : partialEdgeB 39 [10,9,13,x,y] [2,0,7,p,q] c=true) :
    (p=3 ∧ q=7 ∧ x=1 ∧ y=3 ∧ c=1) ∨
    (p=3 ∧ q=16 ∧ x=1 ∧ y=8 ∧ c=0) ∨
    (p=12 ∧ q=7 ∧ x=5 ∧ y=13 ∧ c=1) ∨
    (p=12 ∧ q=16 ∧ x=5 ∧ y=18 ∧ c=0) := by
  have out := stationary_output 39 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 4+(13+(x+(y+c)/10)/10)%10=7 at e2
  change (x+1)%10+(x+(y+c)/10)%10=p at e3
  change (y+(x+1)/10)%10+(y+c)%10=q at e4
  have hk : (y+c)/10≤1 := by omega
  have hj : (x+(y+c)/10)/10≤1 := by omega
  have hzero : (x+(y+c)/10)/10=0 := by
    have bits : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases bits with hz | ho
    · exact hz
    · simp [ho] at e2
  have hsmall : x+(y+c)/10<10 := by omega
  have options : (p=3 ∧ x=1 ∧ (y+c)/10=0) ∨
      (p=12 ∧ x=5 ∧ (y+c)/10=1) := by
    have bits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases bits with hz | ho
    · rw [hz] at e3
      rcases hp with hp3 | hp12
      · exact Or.inl ⟨hp3,by omega,hz⟩
      · omega
    · rw [ho] at e3
      rcases hp with hp3 | hp12
      · omega
      · exact Or.inr ⟨hp12,by omega,ho⟩
  rcases options with ⟨hp3,hx1,hk0⟩ | ⟨hp12,hx5,hk1⟩
  · rw [hx1] at e4
    change y%10+(y+c)%10=q at e4
    rcases hq with hq7 | hq16
    · exact Or.inl ⟨hp3,hq7,hx1,by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨hp3,hq16,hx1,by omega,by omega⟩)
  · rw [hx5] at e4
    change y%10+(y+c)%10=q at e4
    rcases hq with hq7 | hq16
    · exact Or.inr (Or.inr (Or.inl ⟨hp12,hq7,hx5,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hp12,hq16,hx5,by omega,by omega⟩))

private theorem phase39_one_three_sixth_lower (t c f : Nat)
    (ht : t≤18) (hc : c≤1) (hf : f=6 ∨ f=15)
    (he : partialEdgeB 39 [10,9,13,1,3,t] [2,0,7,3,7,f] c=true) :
    13≤t := by
  have out := stationary_output 39 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change 3+(3+(t+c)/10)%10=7 at e4
  change t%10+(t+c)%10=f at e5
  have hk : (t+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 3+(t+c)/10<10 by omega)] at e4
  have hk1 : (t+c)/10=1 := by omega
  have cbits : c=0 ∨ c=1 := by omega
  rcases cbits with rfl | rfl <;> rcases hf with hf6 | hf15 <;> omega

private theorem phase39_one_eight_sixth (t c f : Nat)
    (ht : t≤18) (hc : c≤1) (hf : f=6 ∨ f=15)
    (he : partialEdgeB 39 [10,9,13,1,8,t] [2,0,7,3,16,f] c=true) :
    (f=6 ∧ t=3 ∧ c=0) ∨ (f=15 ∧ t=7 ∧ c=1) := by
  have out := stationary_output 39 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change 8+(8+(t+c)/10)%10=16 at e4
  change t%10+(t+c)%10=f at e5
  have hk : (t+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 8+(t+c)/10<10 by omega)] at e4
  have hsmall : t+c<10 := by omega
  rw [Nat.mod_eq_of_lt (show t<10 by omega),Nat.mod_eq_of_lt hsmall] at e5
  rcases hf with hf6 | hf15
  · exact Or.inl ⟨hf6,by omega,by omega⟩
  · exact Or.inr ⟨hf15,by omega,by omega⟩

private theorem phase39_five_thirteen_sixth (t c f : Nat)
    (ht : t≤18) (hc : c≤1) (hf : f=6 ∨ f=15)
    (he : partialEdgeB 39 [10,9,13,5,13,t] [2,0,7,12,7,f] c=true) :
    (f=6 ∧ t=12 ∧ c=1) ∨ (f=15 ∧ t=17 ∧ c=0) := by
  have out := stationary_output 39 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change 3+(13+(t+c)/10)%10=7 at e4
  change (t+1)%10+(t+c)%10=f at e5
  have hk : (t+c)/10≤1 := by omega
  have hk1 : (t+c)/10=1 := by
    have bits : (t+c)/10=0 ∨ (t+c)/10=1 := by omega
    rcases bits with hz | ho
    · simp [hz] at e4
    · exact ho
  rcases hf with hf6 | hf15
  · exact Or.inl ⟨hf6,by omega,by omega⟩
  · exact Or.inr ⟨hf15,by omega,by omega⟩

private theorem phase38_one_three_sixth_upper (s u c t : Nat)
    (hs : s≤18) (hu : u≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,3,9,11,s,u] [10,9,13,1,3,t] c=true) :
    t≤11 := by
  have out := stationary_output 38 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change (s+1)%10+(11+(s+(u+c)/10)/10)%10=3 at e4
  change (u+(s+1)/10)%10+(s+(u+c)/10)%10=t at e5
  have hk : (u+c)/10≤1 := by omega
  have hj : (s+(u+c)/10)/10≤1 := by omega
  have choices : s=1 ∨ s=10 := by
    have bits : (s+(u+c)/10)/10=0 ∨ (s+(u+c)/10)/10=1 := by omega
    rcases bits with hz | ho
    · rw [hz] at e4
      change (s+1)%10+1=3 at e4
      exact Or.inl (by omega)
    · rw [ho] at e4
      change (s+1)%10+2=3 at e4
      exact Or.inr (by omega)
  rcases choices with hs1 | hs10
  · rw [hs1] at e5
    change u%10+(1+(u+c)/10)%10=t at e5
    rw [Nat.mod_eq_of_lt (show 1+(u+c)/10<10 by omega)] at e5
    have hlo : u%10<10 := Nat.mod_lt _ (by decide)
    omega
  · rw [hs10] at e5
    change (u+1)%10+(10+(u+c)/10)%10=t at e5
    have hlo : (u+1)%10<10 := Nat.mod_lt _ (by decide)
    have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e5 <;> omega

private theorem phase38_one_eight_sixth_lower (s u c t : Nat)
    (hs : s≤18) (hu : u≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,3,9,11,s,u] [10,9,13,1,8,t] c=true) :
    5≤t := by
  have out := stationary_output 38 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change (s+1)%10+(11+(s+(u+c)/10)/10)%10=8 at e4
  change (u+(s+1)/10)%10+(s+(u+c)/10)%10=t at e5
  have hk : (u+c)/10≤1 := by omega
  have hj : (s+(u+c)/10)/10≤1 := by omega
  have choices : s=6 ∨ s=15 := by
    have bits : (s+(u+c)/10)/10=0 ∨ (s+(u+c)/10)/10=1 := by omega
    rcases bits with hz | ho
    · rw [hz] at e4
      change (s+1)%10+1=8 at e4
      exact Or.inl (by omega)
    · rw [ho] at e4
      change (s+1)%10+2=8 at e4
      exact Or.inr (by omega)
  rcases choices with hs6 | hs15
  · rw [hs6] at e5
    change u%10+(6+(u+c)/10)%10=t at e5
    rw [Nat.mod_eq_of_lt (show 6+(u+c)/10<10 by omega)] at e5
    omega
  · rw [hs15] at e5
    change (u+1)%10+(15+(u+c)/10)%10=t at e5
    have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e5 <;> omega

/-- The same actual43 ten-seven prefix leaves three correlated40/39 histories.
Each displayed depth-six carry is the suffix carry of its original full39 row. -/
theorem caps_phase43_ten_seven_earlier_six_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 5=[11,10,7,3,10]) :
    ((rows.getD (b+40) []).take 6=[2,0,7,3,16,15] ∧
      (rows.getD (b+39) []).take 6=[10,9,13,1,8,7] ∧
      highCarry (b+39) (rows.getD (b+39) []) 6=1) ∨
    ((rows.getD (b+40) []).take 6=[2,0,7,12,7,6] ∧
      (rows.getD (b+39) []).take 6=[10,9,13,5,13,12] ∧
      highCarry (b+39) (rows.getD (b+39) []) 6=1) ∨
    ((rows.getD (b+40) []).take 6=[2,0,7,12,7,15] ∧
      (rows.getD (b+39) []).take 6=[10,9,13,5,13,17] ∧
      highCarry (b+39) (rows.getD (b+39) []) 6=0) := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let x := (Q 39).getD 3 0
  let y := (Q 39).getD 4 0
  let t := (Q 39).getD 5 0
  let r := (Q 38).getD 3 0
  let s := (Q 38).getD 4 0
  let u := (Q 38).getD 5 0
  obtain ⟨_,_,_,p,q,f,h40six,hp,hq,hf⟩ :=
    Terminal43TenSevenEarlier.caps_phase43_ten_seven_earlier_history
      width rows hc b hb h43
  change (Q 40).take 6=[2,0,7,p,q,f] at h40six
  have p40three : (Q 40).take 3=[2,0,7] := by
    have h := congrArg (fun P : List Nat => P.take 3) h40six
    simpa only [List.take_take] using h
  have p40five : (Q 40).take 5=[2,0,7,p,q] := by
    have h := congrArg (fun P : List Nat => P.take 5) h40six
    simpa only [List.take_take] using h
  obtain ⟨p39three,_,p38three,_⟩ :=
    Terminal40ZeroSevenHistory.caps_phase40_zero_seven_history
      width rows hc b hb p40three
  change (Q 39).take 3=[10,9,13] at p39three
  change (Q 38).take 3=[6,3,9] at p38three
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤43) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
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
  have e39six := caps_window_partial_edge width rows hc b hb
    39 (by decide) 6 (by decide) hw6
  change partialEdgeB 39 ((Q 39).take 6) ((Q 40).take 6) (c 39 6)=true at e39six
  rw [p39six,h40six] at e39six
  have g39six := partial_bounds 39 _ _ _ e39six
  have e38four := caps_window_partial_edge width rows hc b hb
    38 (by decide) 4 (by decide) hw4
  change partialEdgeB 38 ((Q 38).take 4) ((Q 39).take 4) (c 38 4)=true at e38four
  rw [p38four,p39four] at e38four
  have g38four := partial_bounds 38 _ _ _ e38four
  have e38five := caps_window_partial_edge width rows hc b hb
    38 (by decide) 5 (by decide) hw5
  change partialEdgeB 38 ((Q 38).take 5) ((Q 39).take 5) (c 38 5)=true at e38five
  rw [p38five,p39five] at e38five
  have g38five := partial_bounds 38 _ _ _ e38five
  have e38six := caps_window_partial_edge width rows hc b hb
    38 (by decide) 6 (by decide) hw6
  change partialEdgeB 38 ((Q 38).take 6) ((Q 39).take 6) (c 38 6)=true at e38six
  rw [p38six,p39six] at e38six
  have g38six := partial_bounds 38 _ _ _ e38six
  have choices := phase39_ten_seven_four_five x y (c 39 5) p q
    (g39five.1 _ (by simp)) (g39five.1 _ (by simp)) g39five.2 hp hq e39five
  have hx15 : x=1 ∨ x=5 := by
    rcases choices with ⟨_,_,hx,_,_⟩ | ⟨_,_,hx,_,_⟩ |
      ⟨_,_,hx,_,_⟩ | ⟨_,_,hx,_,_⟩
    · exact Or.inl hx
    · exact Or.inl hx
    · exact Or.inr hx
    · exact Or.inr hx
  have hrx := phase38_fourth r (c 38 4) x
    (g38four.1 _ (by simp)) g38four.2 hx15 e38four
  rcases choices with ⟨hp3,hq7,hx1,hy3,_⟩ | ⟨hp3,hq16,hx1,hy8,_⟩ |
      ⟨hp12,hq7,hx5,hy13,_⟩ | ⟨hp12,hq16,hx5,hy18,_⟩
  · exfalso
    have hr11 : r=11 := by omega
    have edge39 := e39six
    rw [hx1,hy3,hp3,hq7] at edge39
    have lower := phase39_one_three_sixth_lower t (c 39 6) f
      (g39six.1 _ (by simp)) g39six.2 hf edge39
    have edge38 := e38six
    rw [hr11,hx1,hy3] at edge38
    have upper := phase38_one_three_sixth_upper s u (c 38 6) t
      (g38six.1 _ (by simp)) (g38six.1 _ (by simp)) g38six.2 edge38
    omega
  · have hr11 : r=11 := by omega
    have edge39 := e39six
    rw [hx1,hy8,hp3,hq16] at edge39
    have sixth := phase39_one_eight_sixth t (c 39 6) f
      (g39six.1 _ (by simp)) g39six.2 hf edge39
    have edge38 := e38six
    rw [hr11,hx1,hy8] at edge38
    have lower := phase38_one_eight_sixth_lower s u (c 38 6) t
      (g38six.1 _ (by simp)) (g38six.1 _ (by simp)) g38six.2 edge38
    rcases sixth with ⟨hf6,ht3,_⟩ | ⟨hf15,ht7,hc1⟩
    · omega
    · refine Or.inl ⟨?_,?_,hc1⟩
      · simpa only [hp3,hq16,hf15] using h40six
      · simpa only [hx1,hy8,ht7] using p39six
  · have edge39 := e39six
    rw [hx5,hy13,hp12,hq7] at edge39
    have sixth := phase39_five_thirteen_sixth t (c 39 6) f
      (g39six.1 _ (by simp)) g39six.2 hf edge39
    rcases sixth with ⟨hf6,ht12,hc1⟩ | ⟨hf15,ht17,hc0⟩
    · refine Or.inr (Or.inl ⟨?_,?_,hc1⟩)
      · simpa only [hp12,hq7,hf6] using h40six
      · simpa only [hx5,hy13,ht12] using p39six
    · refine Or.inr (Or.inr ⟨?_,?_,hc0⟩)
      · simpa only [hp12,hq7,hf15] using h40six
      · simpa only [hx5,hy13,ht17] using p39six
  · exfalso
    have hr15 : r=15 := by omega
    have edge38 := e38five
    rw [hr15,hx5] at edge38
    have upper := phase38_fifth_upper s (c 38 5) y
      (g38five.1 _ (by simp)) g38five.2 edge38
    omega

#print axioms caps_phase43_ten_seven_earlier_six_profile
end W20ScalarT240.Terminal43TenSevenCorrelated
