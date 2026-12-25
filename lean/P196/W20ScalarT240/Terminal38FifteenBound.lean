import P196.W20ScalarT240.Terminal40ZeroSevenHistory
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Same original36/37 bounds restrict the actual38 [6,3,9,15,15] prefix.
The two right-C5 histories remain explicit in the final thin specialization.
The seven physical/list helpers and the first-two/fourth36 inverses are copied
from reviewed288337; phase38_fourth is copied from reviewed0634975b.
All inlets are the actual suffix carries of the same original rows.
SOURCE ONLY: compilation, official replay and axiom audit remain pending. -/
namespace W20ScalarT240.Terminal38FifteenBound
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

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

private theorem phase36_first_two (a z c : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 36 [13,a,z] [12,11] c=true) :
    (a=8 ∨ a=17) ∧ (z=3 ∨ z=12) := by
  have out := moving_output 36 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change (a+1)%10+(13+(a+(z+c)/10)/10)%10=12 at e0
  change (z+(a+1)/10)%10+(a+(z+c)/10)%10=11 at e1
  have hk : (z+c)/10≤1 := by omega
  have hj : (a+(z+c)/10)/10≤1 := by omega
  have haopts : a=8 ∨ a=17 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with h0 | h1
    · rw [h0] at e0
      exact Or.inl (by omega)
    · rw [h1] at e0
      exact Or.inr (by omega)
  refine ⟨haopts,?_⟩
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases haopts with ha8 | ha17
  · rw [ha8] at e1
    change z%10+(8+(z+c)/10)%10=11 at e1
    rcases bits with hbit | hbit <;> simp only [hbit] at e1 <;> omega
  · rw [ha17] at e1
    change (z+1)%10+(17+(z+c)/10)%10=11 at e1
    rcases bits with hbit | hbit <;> simp only [hbit] at e1 <;> omega

private theorem phase36_fourth_choices (a z p c r : Nat)
    (ha : a=8 ∨ a=17) (hz : z=3 ∨ z=12)
    (hp : p≤18) (hc : c≤1) (hr : r=4 ∨ r=9)
    (he : partialEdgeB 36 [13,a,z,p] [12,11,r] c=true) :
    (r=4 ∧ (p=1 ∨ p=10)) ∨ (r=9 ∧ (p=6 ∨ p=15)) := by
  have e := congrArg (fun P : List Nat => P.getD 2 0)
    (moving_output 36 _ _ _ (by decide) he)
  change (p+(z+(a+1)/10)/10)%10+(z+(p+c)/10)%10=r at e
  have bits : (p+c)/10=0 ∨ (p+c)/10=1 := by omega
  rcases ha with ha | ha <;> rcases hz with hz | hz <;>
    rcases bits with hbit | hbit <;> rcases hr with hr | hr <;>
    simp only [ha,hz,hbit,hr] at e ⊢ <;> omega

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

private theorem phase37_fifteen_inverse (a z w c : Nat)
    (ha : a≤18) (hz : z≤18) (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 37 [12,a,z,w] [6,3,9,15] c=true) :
    a=11 ∧ ((z=4 ∧ w=7 ∧ c=1) ∨ (z=9 ∧ w=7 ∧ c=0)) := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 3+(12+(a+(z+(w+c)/10)/10)/10)%10=6 at e0
  change (a+1)%10+(a+(z+(w+c)/10)/10)%10=3 at e1
  change (z+(a+1)/10)%10+(z+(w+c)/10)%10=9 at e2
  change (w+(z+(a+1)/10)/10)%10+(w+c)%10=15 at e3
  have hk : (w+c)/10≤1 := by omega
  have hj : (z+(w+c)/10)/10≤1 := by omega
  have hi : (a+(z+(w+c)/10)/10)/10≤1 := by omega
  have hfirst : (a+(z+(w+c)/10)/10)/10=1 := by
    have bits : (a+(z+(w+c)/10)/10)/10=0 ∨
        (a+(z+(w+c)/10)/10)/10=1 := by omega
    rcases bits with h0 | h1
    · simp only [h0] at e0 <;> omega
    · exact h1
  have hmiddle : (z+(w+c)/10)/10=0 := by
    have bits : (z+(w+c)/10)/10=0 ∨ (z+(w+c)/10)/10=1 := by omega
    rcases bits with h0 | h1
    · exact h0
    · rw [h1] at e1
      omega
  have ha11 : a=11 := by
    rw [hmiddle] at e1 hfirst
    omega
  rw [ha11] at e2 e3
  change (z+1)%10+(z+(w+c)/10)%10=9 at e2
  change (w+(z+1)/10)%10+(w+c)%10=15 at e3
  have hnear : (w+c)/10=0 := by
    have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
    rcases bits with h0 | h1
    · exact h0
    · rw [h1] at e2 hmiddle
      have hsmall : z+1<10 := by omega
      rw [Nat.mod_eq_of_lt hsmall] at e2
      omega
  rw [hnear] at e2 hmiddle
  have hzchoices : z=4 ∨ z=9 := by omega
  refine ⟨ha11,?_⟩
  rcases hzchoices with hz4 | hz9
  · rw [hz4] at e3
    change w%10+(w+c)%10=15 at e3
    exact Or.inl ⟨hz4,by omega,by omega⟩
  · rw [hz9] at e3
    change (w+1)%10+(w+c)%10=15 at e3
    exact Or.inr ⟨hz9,by omega,by omega⟩

private theorem phase36_good_fifth_seven (a z p q c : Nat)
    (ha : a=8 ∨ a=17) (hz : z=3 ∨ z=12)
    (hp : p=1 ∨ p=10) (hq : q≤18) (hc : c≤1)
    (he : partialEdgeB 36 [13,a,z,p,q] [12,11,4,7] c=true) :
    q=6 ∨ q=15 := by
  have e := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 36 _ _ _ (by decide) he)
  change (q+(p+(z+(a+1)/10)/10)/10)%10+(p+(q+c)/10)%10=7 at e
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases ha with ha | ha <;> rcases hz with hz | hz <;>
    rcases hp with hp | hp <;> rcases bits with hbit | hbit <;>
    simp only [ha,hz,hp,hbit] at e ⊢ <;> omega

private theorem phase36_seven_next_upper (a z p q f c y : Nat)
    (hq : q=6 ∨ q=15) (hf : f≤18) (hc : c≤1)
    (he : partialEdgeB 36 [13,a,z,p,q,f] [12,11,4,7,y] c=true) :
    y≤16 := by
  have e := congrArg (fun P : List Nat => P.getD 4 0)
    (moving_output 36 _ _ _ (by decide) he)
  change (f+(q+(p+(z+(a+1)/10)/10)/10)/10)%10+(q+(f+c)/10)%10=y at e
  have hlow : (f+(q+(p+(z+(a+1)/10)/10)/10)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  have bits : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
  rcases hq with hq | hq <;> rcases bits with hbit | hbit <;>
    simp only [hq,hbit] at e hlow <;> omega

private theorem phase37_fifteen_fifth (z y c : Nat)
    (hz : z=4 ∨ z=9) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 37 [12,11,z,7,y] [6,3,9,15,15] c=true) :
    ((z=4 ∧ y=17) ∨ (z=9 ∧ y=7)) ∧ c=1 := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change (7+(z+1)/10)%10+(7+(y+c)/10)%10=15 at e3
  change (y+(7+(z+1)/10)/10)%10+(y+c)%10=15 at e4
  have bits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  rcases hz with hz4 | hz9
  · rw [hz4] at e3 e4
    change 7+(7+(y+c)/10)%10=15 at e3
    change y%10+(y+c)%10=15 at e4
    have hone : (y+c)/10=1 := by
      rcases bits with bit | bit
      · simp only [bit] at e3 <;> omega
      · exact bit
    exact ⟨Or.inl ⟨hz4,by omega⟩,by omega⟩
  · rw [hz9] at e3 e4
    change 8+(7+(y+c)/10)%10=15 at e3
    change y%10+(y+c)%10=15 at e4
    have hzero : (y+c)/10=0 := by
      rcases bits with bit | bit
      · exact bit
      · simp only [bit] at e3 <;> omega
    exact ⟨Or.inr ⟨hz9,by omega⟩,by omega⟩

private theorem phase37_nine_seven_sixth_upper (v c u : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : partialEdgeB 37 [12,11,9,7,7,v] [6,3,9,15,15,u] c=true) :
    u≤17 := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change 7+(7+(v+c)/10)%10=15 at e4
  change v%10+(v+c)%10=u at e5
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  have hone : (v+c)/10=1 := by
    rcases bits with bit | bit
    · simp only [bit] at e4 <;> omega
    · exact bit
  by_cases hv9 : v=9
  · have hc1 : c=1 := by omega
    rw [hv9,hc1] at e5
    omega
  · have vlarge : 10≤v := by omega
    have vm : v%10=v-10 := by omega
    have vcm : (v+c)%10=v+c-10 := by omega
    rw [vm,vcm] at e5
    omega

private theorem phase38_fifteen_sixth_upper (u c : Nat) (Z : List Nat)
    (hu : u≤17) (hc : c≤1)
    (he : partialEdgeB 38 [6,3,9,15,15,u] Z c=true) :
    Z.getD 5 0≤14 := by
  have e := congrArg (fun P : List Nat => P.getD 5 0)
    (stationary_output 38 _ _ _ (by decide) he)
  change (u+1)%10+(15+(u+c)/10)%10=Z.getD 5 0 at e
  have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
  rcases bits with hzero | hone
  · rw [hzero] at e
    change (u+1)%10+5=Z.getD 5 0 at e
    have lowbound : (u+1)%10<10 := Nat.mod_lt _ (by decide)
    omega
  · rw [hone] at e
    change (u+1)%10+6=Z.getD 5 0 at e
    have lowbound : (u+1)%10≤8 := by omega
    omega

private theorem phase38_right_fifth (s c : Nat)
    (hs : s≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,3,9,15,s] [10,9,13,5,12] c=true) :
    s=6 ∨ s=15 := by
  have e := congrArg (fun P : List Nat => P.getD 4 0)
    (stationary_output 38 _ _ _ (by decide) he)
  change (s+1)%10+(15+(s+c)/10)%10=12 at e
  have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
  rcases bits with hzero | hone
  · simp only [hzero] at e
    exact Or.inl (by omega)
  · simp only [hone] at e
    exact Or.inr (by omega)

/-- An actual38 fifth15 after the four-prefix [6,3,9,15] fixes its
same37 predecessor and bounds the next two actual sixth coordinates. -/
theorem caps_phase38_fifteen_fifth_bound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h38 : (rows.getD (b+38) []).take 5=[6,3,9,15,15]) :
    (rows.getD (b+37) []).take 5=[12,11,9,7,7] ∧
    highCarry (b+37) (rows.getD (b+37) []) 5=1 ∧
    (rows.getD (b+38) []).getD 5 0≤17 ∧
    (rows.getD (b+39) []).getD 5 0≤14 := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let a37 := (Q 37).getD 1 0
  let z37 := (Q 37).getD 2 0
  let w37 := (Q 37).getD 3 0
  let y37 := (Q 37).getD 4 0
  let v37 := (Q 37).getD 5 0
  let u38 := (Q 38).getD 5 0
  change (Q 38).take 5=[6,3,9,15,15] at h38
  change (Q 37).take 5=[12,11,9,7,7] ∧ c 37 5=1 ∧
    u38≤17 ∧ (Q 39).getD 5 0≤14
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤39) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  have p38four : (Q 38).take 4=[6,3,9,15] := by
    have h := congrArg (fun P : List Nat => P.take 4) h38
    simpa [List.take_take] using h
  have head37 := caps_head_eq_bulk_outside_exceptions width rows hc (b+37)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk37 : (leftRow (b+37)).getD (cut (b+37)%20) 0=12 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head37
  rw [bulk37] at head37
  change (Q 37).getD 0 0=12 at head37
  have p37raw : (Q 37).take 4=[12,a37,z37,w37] := by
    have h := four_prefix (Q 37) (by have := hlen 37 (by decide); omega)
    change (Q 37).take 4=[(Q 37).getD 0 0,a37,z37,w37] at h
    rw [head37] at h
    exact h
  have e37four := caps_window_partial_edge width rows hc b hb
    37 (by decide) 4 (by decide) hw4
  change partialEdgeB 37 ((Q 37).take 4) ((Q 38).take 4) (c 37 4)=true at e37four
  rw [p37raw,p38four] at e37four
  have g37four := partial_bounds 37 _ _ _ e37four
  obtain ⟨ha11,h37choices⟩ := phase37_fifteen_inverse a37 z37 w37 (c 37 4)
    (g37four.1 _ (by simp)) (g37four.1 _ (by simp))
    (g37four.1 _ (by simp)) g37four.2 e37four
  have hz37 : z37=4 ∨ z37=9 := by omega
  have hw37 : w37=7 := by omega
  have p37four : (Q 37).take 4=[12,11,z37,7] := by
    simpa only [ha11,hw37] using p37raw
  have p37two : (Q 37).take 2=[12,11] := by
    have h := congrArg (fun P : List Nat => P.take 2) p37four
    simpa [List.take_take] using h
  have p37three : (Q 37).take 3=[12,11,z37] := by
    have h := congrArg (fun P : List Nat => P.take 3) p37four
    simpa [List.take_take] using h
  have p37five : (Q 37).take 5=[12,11,z37,7,y37] := by
    rw [take_succ_getD (Q 37) 4 (by have := hlen 37 (by decide); omega),p37four] <;> rfl
  have e37five := caps_window_partial_edge width rows hc b hb
    37 (by decide) 5 (by decide) hw5
  change partialEdgeB 37 ((Q 37).take 5) ((Q 38).take 5) (c 37 5)=true at e37five
  rw [p37five,h38] at e37five
  have g37five := partial_bounds 37 _ _ _ e37five
  obtain ⟨history,hc37five⟩ := phase37_fifteen_fifth z37 y37 (c 37 5)
    hz37 (g37five.1 _ (by simp)) g37five.2 e37five
  rcases history with ⟨hz4,hy17⟩ | ⟨hz9,hy7⟩
  · exfalso
    let a36 := (Q 36).getD 1 0
    let z36 := (Q 36).getD 2 0
    let p36 := (Q 36).getD 3 0
    let q36 := (Q 36).getD 4 0
    let f36 := (Q 36).getD 5 0
    have head36 := caps_head_eq_bulk_outside_exceptions width rows hc (b+36)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have bulk36 : (leftRow (b+36)).getD (cut (b+36)%20) 0=13 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    simp only [headDigit] at head36
    rw [bulk36] at head36
    change (Q 36).getD 0 0=13 at head36
    have p36three : (Q 36).take 3=[13,a36,z36] := by
      have h := three_prefix (Q 36) (by have := hlen 36 (by decide); omega)
      change (Q 36).take 3=[(Q 36).getD 0 0,a36,z36] at h
      rw [head36] at h
      exact h
    have p36four : (Q 36).take 4=[13,a36,z36,p36] := by
      rw [take_succ_getD (Q 36) 3 (by have := hlen 36 (by decide); omega),p36three] <;> rfl
    have p36five : (Q 36).take 5=[13,a36,z36,p36,q36] := by
      rw [take_succ_getD (Q 36) 4 (by have := hlen 36 (by decide); omega),p36four] <;> rfl
    have p36six : (Q 36).take 6=[13,a36,z36,p36,q36,f36] := by
      rw [take_succ_getD (Q 36) 5 (by have := hlen 36 (by decide); omega),p36five] <;> rfl
    have e36three := caps_window_partial_edge width rows hc b hb
      36 (by decide) 3 (by decide) hw3
    change partialEdgeB 36 ((Q 36).take 3) ((Q 37).take 2) (c 36 3)=true at e36three
    rw [p36three,p37two] at e36three
    have g36three := partial_bounds 36 _ _ _ e36three
    obtain ⟨ha36,hz36⟩ := phase36_first_two a36 z36 (c 36 3)
      (g36three.1 _ (by simp)) (g36three.1 _ (by simp)) g36three.2 e36three
    have e36four := caps_window_partial_edge width rows hc b hb
      36 (by decide) 4 (by decide) hw4
    change partialEdgeB 36 ((Q 36).take 4) ((Q 37).take 3) (c 36 4)=true at e36four
    rw [p36four,p37three,hz4] at e36four
    have g36four := partial_bounds 36 _ _ _ e36four
    have choices := phase36_fourth_choices a36 z36 p36 (c 36 4) 4
      ha36 hz36 (g36four.1 _ (by simp)) g36four.2 (Or.inl rfl) e36four
    have hp36 : p36=1 ∨ p36=10 := by omega
    have e36five := caps_window_partial_edge width rows hc b hb
      36 (by decide) 5 (by decide) hw5
    change partialEdgeB 36 ((Q 36).take 5) ((Q 37).take 4) (c 36 5)=true at e36five
    rw [p36five,p37four,hz4] at e36five
    have g36five := partial_bounds 36 _ _ _ e36five
    have hq36 := phase36_good_fifth_seven a36 z36 p36 q36 (c 36 5)
      ha36 hz36 hp36 (g36five.1 _ (by simp)) g36five.2 e36five
    have e36six := caps_window_partial_edge width rows hc b hb
      36 (by decide) 6 (by decide) hw6
    change partialEdgeB 36 ((Q 36).take 6) ((Q 37).take 5) (c 36 6)=true at e36six
    rw [p36six,p37five,hz4] at e36six
    have g36six := partial_bounds 36 _ _ _ e36six
    have upper := phase36_seven_next_upper a36 z36 p36 q36 f36 (c 36 6) y37
      hq36 (g36six.1 _ (by simp)) g36six.2 e36six
    omega
  · have p37exact : (Q 37).take 5=[12,11,9,7,7] := by
      simpa only [hz9,hy7] using p37five
    have p37six : (Q 37).take 6=[12,11,9,7,7,v37] := by
      rw [take_succ_getD (Q 37) 5 (by have := hlen 37 (by decide); omega),p37exact] <;> rfl
    have p38six : (Q 38).take 6=[6,3,9,15,15,u38] := by
      rw [take_succ_getD (Q 38) 5 (by have := hlen 38 (by decide); omega),h38] <;> rfl
    have e37six := caps_window_partial_edge width rows hc b hb
      37 (by decide) 6 (by decide) hw6
    change partialEdgeB 37 ((Q 37).take 6) ((Q 38).take 6) (c 37 6)=true at e37six
    rw [p37six,p38six] at e37six
    have g37six := partial_bounds 37 _ _ _ e37six
    have hu38 := phase37_nine_seven_sixth_upper v37 (c 37 6) u38
      (g37six.1 _ (by simp)) g37six.2 e37six
    have e38six := caps_window_partial_edge width rows hc b hb
      38 (by decide) 6 (by decide) hw6
    change partialEdgeB 38 ((Q 38).take 6) ((Q 39).take 6) (c 38 6)=true at e38six
    rw [p38six] at e38six
    have g38six := partial_bounds 38 _ _ _ e38six
    have upper39 := phase38_fifteen_sixth_upper u38 (c 38 6) ((Q 39).take 6)
      hu38 g38six.2 e38six
    rw [getD_take_lt (Q 39) 6 5 (by decide)] at upper39
    exact ⟨p37exact,hc37five,hu38,upper39⟩

/-- In the right C5 history whose actual39 sixth is15, the actual38
fifth must be6. The fifth15 alternative is incompatible with the same earlier rows. -/
theorem caps_phase39_right_fifteen_fifth_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h40 : (rows.getD (b+40) []).take 3=[2,0,7])
    (h39 : (rows.getD (b+39) []).take 6=[10,9,13,5,12,15]) :
    (rows.getD (b+38) []).take 5=[6,3,9,15,6] := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let r := (Q 38).getD 3 0
  let s := (Q 38).getD 4 0
  change (Q 40).take 3=[2,0,7] at h40
  change (Q 39).take 6=[10,9,13,5,12,15] at h39
  change (Q 38).take 5=[6,3,9,15,6]
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hlen38 : (Q 38).length=width :=
    (caps_head_data width rows hc (b+38) (by omega)).source_length
  obtain ⟨_,_,p38three,_⟩ :=
    Terminal40ZeroSevenHistory.caps_phase40_zero_seven_history width rows hc b hb h40
  change (Q 38).take 3=[6,3,9] at p38three
  have p39four : (Q 39).take 4=[10,9,13,5] := by
    have h := congrArg (fun P : List Nat => P.take 4) h39
    simpa [List.take_take] using h
  have p39five : (Q 39).take 5=[10,9,13,5,12] := by
    have h := congrArg (fun P : List Nat => P.take 5) h39
    simpa [List.take_take] using h
  have target15 : (Q 39).getD 5 0=15 := by
    have h := congrArg (fun P : List Nat => P.getD 5 0) h39
    rw [getD_take_lt (Q 39) 6 5 (by decide)] at h
    exact h
  have p38raw : (Q 38).take 4=[6,3,9,r] := by
    rw [take_succ_getD (Q 38) 3 (by omega),p38three] <;> rfl
  have e38four := caps_window_partial_edge width rows hc b hb
    38 (by decide) 4 (by decide) hw4
  change partialEdgeB 38 ((Q 38).take 4) ((Q 39).take 4) (c 38 4)=true at e38four
  rw [p38raw,p39four] at e38four
  have g38four := partial_bounds 38 _ _ _ e38four
  have hr15 : r=15 := phase38_fourth r (c 38 4) 5
    (g38four.1 _ (by simp)) g38four.2 (Or.inr rfl) e38four
  have p38four : (Q 38).take 4=[6,3,9,15] := by
    simpa only [hr15] using p38raw
  have p38five : (Q 38).take 5=[6,3,9,15,s] := by
    rw [take_succ_getD (Q 38) 4 (by omega),p38four] <;> rfl
  have e38five := caps_window_partial_edge width rows hc b hb
    38 (by decide) 5 (by decide) hw5
  change partialEdgeB 38 ((Q 38).take 5) ((Q 39).take 5) (c 38 5)=true at e38five
  rw [p38five,p39five] at e38five
  have g38five := partial_bounds 38 _ _ _ e38five
  have choices := phase38_right_fifth s (c 38 5)
    (g38five.1 _ (by simp)) g38five.2 e38five
  rcases choices with hs6 | hs15
  · simpa only [hs6] using p38five
  · exfalso
    have p38fifteen : (Q 38).take 5=[6,3,9,15,15] := by
      simpa only [hs15] using p38five
    have upper := (caps_phase38_fifteen_fifth_bound width rows hc b hb p38fifteen).2.2.2
    change (Q 39).getD 5 0≤14 at upper
    rw [target15] at upper
    omega

#print axioms caps_phase38_fifteen_fifth_bound
#print axioms caps_phase39_right_fifteen_fifth_six

end W20ScalarT240.Terminal38FifteenBound
