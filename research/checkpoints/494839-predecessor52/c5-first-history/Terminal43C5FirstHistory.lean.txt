import P196.W20ScalarT240.Terminal43TenSixHistory
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.JointPhysical

/-! Necessary same-row predecessors of the first C5 six-prefix.
Private projections are credited copies of the shared Head4/TenSix sources.
SOURCE ONLY: canonical compilation, official replay and axiom audit pending. -/
namespace W20ScalarT240.Terminal43C5FirstHistory
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t ≠ 1) (he : partialEdgeB t Q Z c = true) :
    partialRaw t Q c = Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t = 1) (he : partialEdgeB t Q Z c = true) :
    (partialRaw t Q c).drop 1 = Z := by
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

private theorem phase42_first_four (z x c : Nat)
    (hz : z≤18) (hx : x≤18) (hc : c≤1) (hzs : z=0 ∨ z=9)
    (he : partialEdgeB 42 [4,15,z,x] [11,10,6,4] c=true) :
    (z=0 ∧ (x=4 ∨ x=13)) ∨ (z=9 ∧ x=13) := by
  have hout := stationary_output 42 [4,15,z,x] [11,10,6,4] c (by decide) he
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) hout
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) hout
  change (z+1)%10+(15+(z+(x+c)/10)/10)%10=6 at h2
  change (x+(z+1)/10)%10+(z+(x+c)/10)%10=4 at h3
  have hbit : (x+c)/10≤1 := by omega
  rcases hzs with rfl | rfl
  · change x%10+((x+c)/10)%10=4 at h3
    exact Or.inl ⟨rfl,by omega⟩
  · have hhi : (x+c)/10=1 := by omega
    rw [hhi] at h3
    change (x+1)%10=4 at h3
    exact Or.inr ⟨rfl,by omega⟩

private theorem phase42_first_fifth (z x y c : Nat)
    (hy : y≤18) (hc : c≤1)
    (hz : z=0 ∨ z=9) (hx : x=4 ∨ x=13)
    (he : partialEdgeB 42 [4,15,z,x,y] [11,10,6,4,5] c=true) :
    y=1 ∨ y=10 := by
  have h := congrArg (fun P : List Nat => P.getD 4 0)
    (stationary_output 42 [4,15,z,x,y] [11,10,6,4,5] c (by decide) he)
  change (y+(x+(z+1)/10)/10)%10+(x+(y+c)/10)%10=5 at h
  have hbit : (y+c)/10≤1 := by omega
  rcases hz with rfl | rfl <;> rcases hx with rfl | rfl <;> omega

private theorem phase42_first_sixth (v c : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,15,0,13,10,v] [11,10,6,4,5,9] c=true) :
    v=8 ∨ v=17 := by
  have h := congrArg (fun P : List Nat => P.getD 5 0)
    (stationary_output 42 [4,15,0,13,10,v] [11,10,6,4,5,9] c (by decide) he)
  change (v+1)%10+(10+(v+c)/10)%10=9 at h
  have hbit : (v+c)/10≤1 := by omega
  omega

private theorem phase41_first_four (u d c z x : Nat)
    (hu : u≤18) (hd : d≤18) (hc : c≤1)
    (hshape : (z=0 ∧ (x=4 ∨ x=13)) ∨ (z=9 ∧ x=13))
    (he : partialEdgeB 41 [2,7,u,d] [4,15,z,x] c=true) :
    (z=0 ∧ u=10 ∧
      ((x=4 ∧ d=1 ∧ c=1) ∨ (x=13 ∧ d=6 ∧ c=0))) ∨
    (z=9 ∧ x=13 ∧ d=16 ∧
      ((u=9 ∧ c=1) ∨ (u=14 ∧ c=0))) := by
  have hout := stationary_output 41 [2,7,u,d] [4,15,z,x] c (by decide) he
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) hout
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) hout
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) hout
  change 7+(7+(u+(d+c)/10)/10)%10=15 at h1
  change u%10+(u+(d+c)/10)%10=z at h2
  change (d+u/10)%10+(d+c)%10=x at h3
  have hbit : (d+c)/10≤1 := by omega
  have hbit2 : (u+(d+c)/10)/10≤1 := by omega
  have huhi : (u+(d+c)/10)/10=1 := by omega
  rcases hshape with ⟨rfl,hx⟩ | ⟨rfl,rfl⟩
  · have hu10 : u=10 := by omega
    have hdc : (d+c)/10=0 := by omega
    rw [hu10] at h3
    change (d+1)%10+(d+c)%10=x at h3
    refine Or.inl ⟨rfl,hu10,?_⟩
    rcases hx with rfl | rfl
    · exact Or.inl ⟨rfl,by omega,by omega⟩
    · exact Or.inr ⟨rfl,by omega,by omega⟩
  · have hdc : (d+c)/10=1 := by omega
    have hu' : u=9 ∨ u=14 := by omega
    rcases hu' with rfl | rfl
    · change d%10+(d+c)%10=13 at h3
      exact Or.inr ⟨rfl,rfl,by omega,Or.inl ⟨rfl,by omega⟩⟩
    · change (d+1)%10+(d+c)%10=13 at h3
      exact Or.inr ⟨rfl,rfl,by omega,Or.inr ⟨rfl,by omega⟩⟩

private theorem phase41_fourteen_sixteen_fifth (w c y : Nat)
    (hw : w≤18) (hc : c≤1) (hy : y=1 ∨ y=10)
    (he : partialEdgeB 41 [2,7,14,16,w] [4,15,9,13,y] c=true) :
    w=0 ∨ w=4 := by
  have hout := stationary_output 41 [2,7,14,16,w] [4,15,9,13,y] c (by decide) he
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) hout
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) hout
  change 7+(16+(w+c)/10)%10=13 at h3
  change (w+1)%10+(w+c)%10=y at h4
  have hbit : (w+c)/10≤1 := by omega
  have hsmall : w+c<10 := by omega
  rcases hy with rfl | rfl <;> omega

private theorem phase41_ten_six_fifth (w c y : Nat)
    (hw : w≤18) (hc : c≤1) (hy : y=1 ∨ y=10)
    (he : partialEdgeB 41 [2,7,10,6,w] [4,15,0,13,y] c=true) :
    (w=0 ∧ c=1 ∧ y=1) ∨ (w=5 ∧ c=0 ∧ y=10) := by
  have hout := stationary_output 41 [2,7,10,6,w] [4,15,0,13,y] c (by decide) he
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) hout
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) hout
  change 7+(6+(w+c)/10)%10=13 at h3
  change w%10+(w+c)%10=y at h4
  have hbit : (w+c)/10≤1 := by omega
  have hsmall : w+c<10 := by omega
  rcases hy with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem phase41_first_sixth (r c v : Nat)
    (hr : r≤18) (hc : c≤1) (hv : v=8 ∨ v=17)
    (he : partialEdgeB 41 [2,7,10,6,5,r] [4,15,0,13,10,v] c=true) :
    (r=4 ∧ c=0 ∧ v=8) ∨ (r=8 ∧ c=1 ∧ v=17) := by
  have hout := stationary_output 41 [2,7,10,6,5,r] [4,15,0,13,10,v] c (by decide) he
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) hout
  have h5 := congrArg (fun P : List Nat => P.getD 5 0) hout
  change 5+(5+(r+c)/10)%10=10 at h4
  change r%10+(r+c)%10=v at h5
  have hbit : (r+c)/10≤1 := by omega
  have hsmall : r+c<10 := by omega
  rcases hv with rfl | rfl
  · exact Or.inl ⟨by omega,by omega,rfl⟩
  · exact Or.inr ⟨by omega,by omega,rfl⟩

private theorem phase40_third_predecessor (p c out : Nat)
    (hp : p≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,7,p] [2,7,out] c=true) :
    (out=10 → p=3 ∨ p=12) ∧
    (out=9 → p=2 ∨ p=11) ∧
    (out=14 → p=7 ∨ p=16) := by
  have h := congrArg (fun P : List Nat => P.getD 2 0)
    (moving_output 40 [2,0,7,p] [2,7,out] c (by decide) he)
  change p%10+(7+(p+c)/10)%10=out at h
  have hbit : (p+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 7+(p+c)/10<10 by omega)] at h
  refine ⟨?_,?_,?_⟩ <;> intro hout <;> omega

private theorem phase40_three_twelve_fourth (p q c u out : Nat)
    (hq : q≤18) (hc : c≤1) (hp : p=3 ∨ p=12)
    (he : partialEdgeB 40 [2,0,7,p,q] [2,7,u,out] c=true) :
    2≤out ∧ (out=6 → q=3 ∨ q=12) := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 40 [2,0,7,p,q] [2,7,u,out] c (by decide) he)
  change (q+p/10)%10+(p+(q+c)/10)%10=out at h
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  all_goals
    refine ⟨by omega,?_⟩
    intro hout
    omega

private theorem phase40_two_eleven_fourth (p q c u out : Nat)
    (hq : q≤18) (hc : c≤1) (hp : p=2 ∨ p=11)
    (he : partialEdgeB 40 [2,0,7,p,q] [2,7,u,out] c=true) :
    out≤12 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 40 [2,0,7,p,q] [2,7,u,out] c (by decide) he)
  change (q+p/10)%10+(p+(q+c)/10)%10=out at h
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl <;> omega

private theorem phase40_sixteen_fifth_large (p q f c out : Nat)
    (hq : q≤18) (hf : f≤18) (hc : c≤1) (hp : p=7 ∨ p=16)
    (he : partialEdgeB 40 [2,0,7,p,q,f] [2,7,14,16,out] c=true) :
    8≤out := by
  have hout := moving_output 40 [2,0,7,p,q,f] [2,7,14,16,out] c (by decide) he
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) hout
  have h4 := congrArg (fun P : List Nat => P.getD 4 0) hout
  change (q+p/10)%10+(p+(q+(f+c)/10)/10)%10=16 at h3
  change (f+(q+p/10)/10)%10+(q+(f+c)/10)%10=out at h4
  have hbit5 : (f+c)/10≤1 := by omega
  have hbit4 : (q+(f+c)/10)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hq' : (q=9 ∧ (f+c)/10=0) ∨ q=18 := by omega
    rcases hq' with ⟨rfl,hc0⟩ | rfl
    · rw [hc0] at h4
      omega
    · omega
  · have hq18 : q=18 := by omega
    rw [hq18] at h4
    omega

private theorem phase40_three_twelve_fifth (p q f c out : Nat)
    (hf : f≤18) (hc : c≤1)
    (hp : p=3 ∨ p=12) (hq : q=3 ∨ q=12)
    (he : partialEdgeB 40 [2,0,7,p,q,f] [2,7,10,6,out] c=true) :
    2≤out ∧ (out=5 → f=2 ∨ f=11) := by
  have h := congrArg (fun P : List Nat => P.getD 4 0)
    (moving_output 40 [2,0,7,p,q,f] [2,7,10,6,out] c (by decide) he)
  change (f+(q+p/10)/10)%10+(q+(f+c)/10)%10=out at h
  have hbit : (f+c)/10≤1 := by omega
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  all_goals
    refine ⟨by omega,?_⟩
    intro hout
    omega

/-- The first C5 six-prefix has only these correlated original40..42 histories. -/
theorem caps_phase43_c5_first_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 6=[11,10,6,4,5,9]) :
    ((rows.getD (b+40) []).getD 3 0=3 ∨ (rows.getD (b+40) []).getD 3 0=12) ∧
    ((rows.getD (b+40) []).getD 4 0=3 ∨ (rows.getD (b+40) []).getD 4 0=12) ∧
    ((rows.getD (b+40) []).getD 5 0=2 ∨ (rows.getD (b+40) []).getD 5 0=11) ∧
    (((rows.getD (b+41) []).take 6=[2,7,10,6,5,4] ∧
        highCarry (b+41) (rows.getD (b+41) []) 6=0 ∧
        (rows.getD (b+42) []).take 6=[4,15,0,13,10,8]) ∨
      ((rows.getD (b+41) []).take 6=[2,7,10,6,5,8] ∧
        highCarry (b+41) (rows.getD (b+41) []) 6=1 ∧
        (rows.getD (b+42) []).take 6=[4,15,0,13,10,17])) := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let p := (Q 40).getD 3 0
  let q := (Q 40).getD 4 0
  let f := (Q 40).getD 5 0
  let u := (Q 41).getD 2 0
  let d := (Q 41).getD 3 0
  let w := (Q 41).getD 4 0
  let r := (Q 41).getD 5 0
  let z := (Q 42).getD 2 0
  let x := (Q 42).getD 3 0
  let y := (Q 42).getD 4 0
  let v := (Q 42).getD 5 0
  change (Q 43).take 6=[11,10,6,4,5,9] at h43
  have hlen (j : Nat) (hj : j≤43) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  have hw6 : 6≤width := by
    have h := congrArg List.length h43
    simp only [List.length_take,List.length_cons,List.length_nil] at h
    have := hlen 43 (by decide)
    omega
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have p43three : (Q 43).take 3=[11,10,6] := by
    have h := congrArg (fun P : List Nat => P.take 3) h43
    simpa only [List.take_take] using h
  have p43four : (Q 43).take 4=[11,10,6,4] := by
    have h := congrArg (fun P : List Nat => P.take 4) h43
    simpa only [List.take_take] using h
  have p43five : (Q 43).take 5=[11,10,6,4,5] := by
    have h := congrArg (fun P : List Nat => P.take 5) h43
    simpa only [List.take_take] using h
  obtain ⟨p40three,ha417,hc412,ha4215,hz42⟩ :=
    Terminal43TenSixHistory.caps_phase43_ten_six_history width rows hc b hb p43three
  change (Q 40).take 3=[2,0,7] at p40three
  change (Q 41).getD 1 0=7 at ha417
  change (Q 42).getD 1 0=15 at ha4215
  change z=0 ∨ (z=9 ∧ c 42 3=1) at hz42
  have hzchoices : z=0 ∨ z=9 := by omega
  have hhead (j : Nat) (hj0 : 41≤j) (hj1 : j≤42) :
      (Q j).getD 0 0=(leftRow (b+j)).getD (cut (b+j)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+j)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+41)).getD (cut (b+41)%20) 0=2 ∧
      (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head41 := (hhead 41 (by decide) (by decide)).trans ports.1
  have head42 := (hhead 42 (by decide) (by decide)).trans ports.2
  have p41three : (Q 41).take 3=[2,7,u] := by
    rw [three_prefix (Q 41) (by have := hlen 41 (by decide); omega),head41,ha417]
  have p42three : (Q 42).take 3=[4,15,z] := by
    rw [three_prefix (Q 42) (by have := hlen 42 (by decide); omega),head42,ha4215]

  have p40four : (Q 40).take 4=[2,0,7,p] := by
    rw [take_succ_getD (Q 40) 3 (by have := hlen 40 (by decide); omega),
      p40three] <;> rfl
  have p40five : (Q 40).take 5=[2,0,7,p,q] := by
    rw [take_succ_getD (Q 40) 4 (by have := hlen 40 (by decide); omega),
      p40four] <;> rfl
  have p40six : (Q 40).take 6=[2,0,7,p,q,f] := by
    rw [take_succ_getD (Q 40) 5 (by have := hlen 40 (by decide); omega),
      p40five] <;> rfl
  have p41four : (Q 41).take 4=[2,7,u,d] := by
    rw [take_succ_getD (Q 41) 3 (by have := hlen 41 (by decide); omega),
      p41three] <;> rfl
  have p41five : (Q 41).take 5=[2,7,u,d,w] := by
    rw [take_succ_getD (Q 41) 4 (by have := hlen 41 (by decide); omega),
      p41four] <;> rfl
  have p41six : (Q 41).take 6=[2,7,u,d,w,r] := by
    rw [take_succ_getD (Q 41) 5 (by have := hlen 41 (by decide); omega),
      p41five] <;> rfl
  have p42four : (Q 42).take 4=[4,15,z,x] := by
    rw [take_succ_getD (Q 42) 3 (by have := hlen 42 (by decide); omega),
      p42three] <;> rfl
  have p42five : (Q 42).take 5=[4,15,z,x,y] := by
    rw [take_succ_getD (Q 42) 4 (by have := hlen 42 (by decide); omega),
      p42four] <;> rfl
  have p42six : (Q 42).take 6=[4,15,z,x,y,v] := by
    rw [take_succ_getD (Q 42) 5 (by have := hlen 42 (by decide); omega),
      p42five] <;> rfl
  have e40four := caps_window_partial_edge width rows hc b hb
    40 (by decide) 4 (by decide) hw4
  change partialEdgeB 40 ((Q 40).take 4) ((Q 41).take 3) (c 40 4)=true at e40four
  rw [p40four,p41three] at e40four
  have g40four := partial_bounds 40 _ _ _ e40four
  have e40five := caps_window_partial_edge width rows hc b hb
    40 (by decide) 5 (by decide) hw5
  change partialEdgeB 40 ((Q 40).take 5) ((Q 41).take 4) (c 40 5)=true at e40five
  rw [p40five,p41four] at e40five
  have g40five := partial_bounds 40 _ _ _ e40five
  have e40six := caps_window_partial_edge width rows hc b hb
    40 (by decide) 6 (by decide) hw6
  change partialEdgeB 40 ((Q 40).take 6) ((Q 41).take 5) (c 40 6)=true at e40six
  rw [p40six,p41five] at e40six
  have g40six := partial_bounds 40 _ _ _ e40six
  have e41four := caps_window_partial_edge width rows hc b hb
    41 (by decide) 4 (by decide) hw4
  change partialEdgeB 41 ((Q 41).take 4) ((Q 42).take 4) (c 41 4)=true at e41four
  rw [p41four,p42four] at e41four
  have g41four := partial_bounds 41 _ _ _ e41four
  have e41five := caps_window_partial_edge width rows hc b hb
    41 (by decide) 5 (by decide) hw5
  change partialEdgeB 41 ((Q 41).take 5) ((Q 42).take 5) (c 41 5)=true at e41five
  rw [p41five,p42five] at e41five
  have g41five := partial_bounds 41 _ _ _ e41five
  have e41six := caps_window_partial_edge width rows hc b hb
    41 (by decide) 6 (by decide) hw6
  change partialEdgeB 41 ((Q 41).take 6) ((Q 42).take 6) (c 41 6)=true at e41six
  rw [p41six,p42six] at e41six
  have g41six := partial_bounds 41 _ _ _ e41six
  have e42four := caps_window_partial_edge width rows hc b hb
    42 (by decide) 4 (by decide) hw4
  change partialEdgeB 42 ((Q 42).take 4) ((Q 43).take 4) (c 42 4)=true at e42four
  rw [p42four,p43four] at e42four
  have g42four := partial_bounds 42 _ _ _ e42four
  have e42five := caps_window_partial_edge width rows hc b hb
    42 (by decide) 5 (by decide) hw5
  change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) (c 42 5)=true at e42five
  rw [p42five,p43five] at e42five
  have g42five := partial_bounds 42 _ _ _ e42five
  have e42six := caps_window_partial_edge width rows hc b hb
    42 (by decide) 6 (by decide) hw6
  change partialEdgeB 42 ((Q 42).take 6) ((Q 43).take 6) (c 42 6)=true at e42six
  rw [p42six,h43] at e42six
  have g42six := partial_bounds 42 _ _ _ e42six

  have shape42 := phase42_first_four z x (c 42 4)
    (g42four.1 _ (by simp)) (g42four.1 _ (by simp)) g42four.2 hzchoices e42four
  have hxchoices : x=4 ∨ x=13 := by
    rcases shape42 with ⟨_,hx⟩ | ⟨_,hx⟩
    · exact hx
    · exact Or.inr hx
  have hychoices := phase42_first_fifth z x y (c 42 5)
    (g42five.1 _ (by simp)) g42five.2 hzchoices hxchoices e42five
  have shape41 := phase41_first_four u d (c 41 4) z x
    (g41four.1 _ (by simp)) (g41four.1 _ (by simp)) g41four.2 shape42 e41four
  have back40 := phase40_third_predecessor p (c 40 4) u
    (g40four.1 _ (by simp)) g40four.2 e40four
  have core : z=0 ∧ u=10 ∧ x=13 ∧ d=6 ∧ c 41 4=0 ∧
      (p=3 ∨ p=12) ∧ (q=3 ∨ q=12) := by
    rcases shape41 with ⟨hz0,hu10,hcases⟩ | ⟨hz9,hx13,hd16,hucases⟩
    · have hp := back40.1 hu10
      have lower := phase40_three_twelve_fourth p q (c 40 5) u d
        (g40five.1 _ (by simp)) g40five.2 hp e40five
      rcases hcases with ⟨hx4,hd1,hc1⟩ | ⟨hx13,hd6,hc0⟩
      · have := lower.1
        omega
      · exact ⟨hz0,hu10,hx13,hd6,hc0,hp,lower.2 hd6⟩
    · rcases hucases with ⟨hu9,hc1⟩ | ⟨hu14,hc0⟩
      · have hp := back40.2.1 hu9
        have upper := phase40_two_eleven_fourth p q (c 40 5) u d
          (g40five.1 _ (by simp)) g40five.2 hp e40five
        omega
      · have hp := back40.2.2 hu14
        have e415 := e41five
        rw [hu14,hd16,hz9,hx13] at e415
        have small := phase41_fourteen_sixteen_fifth w (c 41 5) y
          (g41five.1 _ (by simp)) g41five.2 hychoices e415
        have e406 := e40six
        rw [hu14,hd16] at e406
        have large := phase40_sixteen_fifth_large p q f (c 40 6) w
          (g40six.1 _ (by simp)) (g40six.1 _ (by simp)) g40six.2 hp e406
        omega

  obtain ⟨hz0,hu10,hx13,hd6,hc414,hpchoices,hqchoices⟩ := core
  rw [hu10,hd6,hz0,hx13] at e41five e41six
  rw [hu10,hd6] at e40six
  rw [hz0,hx13] at e42six
  have fifth41 := phase41_ten_six_fifth w (c 41 5) y
    (g41five.1 _ (by simp)) g41five.2 hychoices e41five
  have fifth40 := phase40_three_twelve_fifth p q f (c 40 6) w
    (g40six.1 _ (by simp)) g40six.2 hpchoices hqchoices e40six
  have chosen : w=5 ∧ c 41 5=0 ∧ y=10 := by
    rcases fifth41 with ⟨hw0,hc1,hy1⟩ | hgood
    · have := fifth40.1
      omega
    · exact hgood
  obtain ⟨hw5,hc415,hy10⟩ := chosen
  have hfchoices : f=2 ∨ f=11 := fifth40.2 hw5
  rw [hw5,hy10] at e41six
  rw [hy10] at e42six
  have hvchoices := phase42_first_sixth v (c 42 6)
    (g42six.1 _ (by simp)) g42six.2 e42six
  have final := phase41_first_sixth r (c 41 6) v
    (g41six.1 _ (by simp)) g41six.2 hvchoices e41six
  refine ⟨hpchoices,hqchoices,hfchoices,?_⟩
  rcases final with ⟨hr4,hc0,hv8⟩ | ⟨hr8,hc1,hv17⟩
  · refine Or.inl ⟨?_,hc0,?_⟩
    · simpa only [hu10,hd6,hw5,hr4] using p41six
    · simpa only [hz0,hx13,hy10,hv8] using p42six
  · refine Or.inr ⟨?_,hc1,?_⟩
    · simpa only [hu10,hd6,hw5,hr8] using p41six
    · simpa only [hz0,hx13,hy10,hv17] using p42six

#print axioms caps_phase43_c5_first_history
end W20ScalarT240.Terminal43C5FirstHistory
