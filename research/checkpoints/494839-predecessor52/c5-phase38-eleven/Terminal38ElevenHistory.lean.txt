import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail

/-! Actual38 [6,3,9,11] fixes the same37 four-prefix and two fifth bounds.
The alternative third37=9 is rejected on the actual moving36 edge.
Seven list/projection helpers are copied from Terminal43FourteenTwelveHistory
(887d5a85); caps_edge_at is copied from PrefixWindowCaps.
No C5 assumption, free carry, fixed scalar, or transition census is used.
SOURCE ONLY: compilation, official replay and axiom audit remain pending. -/
namespace W20ScalarT240.Terminal38ElevenHistory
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

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  have hh := hc
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem phase37_eleven_inverse (a z w c : Nat)
    (ha : a≤18) (hz : z≤18) (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 37 [12,a,z,w] [6,3,9,11] c=true) :
    a=11 ∧ ((z=4 ∧ w=5 ∧ c=1) ∨ (z=9 ∧ w=5 ∧ c=0)) := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 3+(12+(a+(z+(w+c)/10)/10)/10)%10=6 at e0
  change (a+1)%10+(a+(z+(w+c)/10)/10)%10=3 at e1
  change (z+(a+1)/10)%10+(z+(w+c)/10)%10=9 at e2
  change (w+(z+(a+1)/10)/10)%10+(w+c)%10=11 at e3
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
  change (w+(z+1)/10)%10+(w+c)%10=11 at e3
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
    change w%10+(w+c)%10=11 at e3
    exact Or.inl ⟨hz4,by omega,by omega⟩
  · rw [hz9] at e3
    change (w+1)%10+(w+c)%10=11 at e3
    exact Or.inr ⟨hz9,by omega,by omega⟩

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

private theorem phase36_bad_fifth (a z p q c : Nat)
    (ha : a=8 ∨ a=17) (hz : z=3 ∨ z=12)
    (hp : p=6 ∨ p=15) (hq : q≤18) (hc : c≤1)
    (he : partialEdgeB 36 [13,a,z,p,q] [12,11,9,5] c=true) :
    p=15 ∧ q=9 ∧ c=0 := by
  have e := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 36 _ _ _ (by decide) he)
  change (q+(p+(z+(a+1)/10)/10)/10)%10+(p+(q+c)/10)%10=5 at e
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases ha with ha | ha <;> rcases hz with hz | hz <;>
    rcases hp with hp | hp <;> rcases bits with hbit | hbit <;>
    simp only [ha,hz,hp,hbit] at e ⊢ <;> omega

private theorem phase36_good_fifth (a z p q c : Nat)
    (ha : a=8 ∨ a=17) (hz : z=3 ∨ z=12)
    (hp : p=1 ∨ p=10) (hq : q≤18) (hc : c≤1)
    (he : partialEdgeB 36 [13,a,z,p,q] [12,11,4,5] c=true) :
    q=4 ∨ q=13 := by
  have e := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 36 _ _ _ (by decide) he)
  change (q+(p+(z+(a+1)/10)/10)/10)%10+(p+(q+c)/10)%10=5 at e
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases ha with ha | ha <;> rcases hz with hz | hz <;>
    rcases hp with hp | hp <;> rcases bits with hbit | hbit <;>
    simp only [ha,hz,hp,hbit] at e ⊢ <;> omega

private theorem phase36_next_upper (a z p q f c y : Nat)
    (hq : q=4 ∨ q=13) (hf : f≤18) (hc : c≤1)
    (he : partialEdgeB 36 [13,a,z,p,q,f] [12,11,4,5,y] c=true) :
    y≤14 := by
  have e := congrArg (fun P : List Nat => P.getD 4 0)
    (moving_output 36 _ _ _ (by decide) he)
  change (f+(q+(p+(z+(a+1)/10)/10)/10)/10)%10+(q+(f+c)/10)%10=y at e
  have hlow : (f+(q+(p+(z+(a+1)/10)/10)/10)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  have bits : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
  rcases hq with hq | hq <;> rcases bits with hbit | hbit <;>
    simp only [hq,hbit] at e hlow <;> omega

private theorem phase37_next_upper (y c v : Nat)
    (hy : y≤14) (hc : c≤1)
    (he : partialEdgeB 37 [12,11,4,5,y] [6,3,9,11,v] c=true) :
    v≤9 := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 5+(5+(y+c)/10)%10=11 at e3
  change y%10+(y+c)%10=v at e4
  have bits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  have hnear : (y+c)/10=1 := by
    rcases bits with h0 | h1
    · simp only [h0] at e3 <;> omega
    · exact h1
  omega

/-- A necessary same36/37 history of the actual38 prefix [6,3,9,11].
Both fifth bounds concern the original rows; no representative row is substituted. -/
theorem caps_phase38_eleven_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h38 : (rows.getD (b+38) []).take 4=[6,3,9,11]) :
    (rows.getD (b+37) []).take 4=[12,11,4,5] ∧
    highCarry (b+37) (rows.getD (b+37) []) 4=1 ∧
    (rows.getD (b+37) []).getD 4 0≤14 ∧
    (rows.getD (b+38) []).getD 4 0≤9 := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let a37 := (Q 37).getD 1 0
  let z37 := (Q 37).getD 2 0
  let w37 := (Q 37).getD 3 0
  let y37 := (Q 37).getD 4 0
  let a36 := (Q 36).getD 1 0
  let z36 := (Q 36).getD 2 0
  let p36 := (Q 36).getD 3 0
  let q36 := (Q 36).getD 4 0
  let f36 := (Q 36).getD 5 0
  let v38 := (Q 38).getD 4 0
  change (Q 38).take 4=[6,3,9,11] at h38
  change (Q 37).take 4=[12,11,4,5] ∧ c 37 4=1 ∧ y37≤14 ∧ v38≤9
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hw3 : 3≤width := by omega
  have hlen (j : Nat) (hj : j≤38) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  have head37 := caps_head_eq_bulk_outside_exceptions width rows hc (b+37)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk37 : (leftRow (b+37)).getD (cut (b+37)%20) 0=12 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head37
  rw [bulk37] at head37
  change (Q 37).getD 0 0=12 at head37
  have head36 := caps_head_eq_bulk_outside_exceptions width rows hc (b+36)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk36 : (leftRow (b+36)).getD (cut (b+36)%20) 0=13 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head36
  rw [bulk36] at head36
  change (Q 36).getD 0 0=13 at head36
  have p37four : (Q 37).take 4=[12,a37,z37,w37] := by
    have h := four_prefix (Q 37) (by have := hlen 37 (by decide); omega)
    change (Q 37).take 4=[(Q 37).getD 0 0,a37,z37,w37] at h
    rw [head37] at h
    exact h
  have e37four := caps_window_partial_edge width rows hc b hb
    37 (by decide) 4 (by decide) hw4
  change partialEdgeB 37 ((Q 37).take 4) ((Q 38).take 4) (c 37 4)=true at e37four
  rw [p37four,h38] at e37four
  have g37four := partial_bounds 37 _ _ _ e37four
  obtain ⟨ha11,h37cases⟩ := phase37_eleven_inverse a37 z37 w37 (c 37 4)
    (g37four.1 _ (by simp)) (g37four.1 _ (by simp))
    (g37four.1 _ (by simp)) g37four.2 e37four
  have p37two : (Q 37).take 2=[12,11] := by
    have h := congrArg (fun P : List Nat => P.take 2) p37four
    simpa [List.take_take,ha11] using h
  have p37three : (Q 37).take 3=[12,11,z37] := by
    have h := congrArg (fun P : List Nat => P.take 3) p37four
    simpa [List.take_take,ha11] using h
  have p37five : (Q 37).take 5=[12,11,z37,w37,y37] := by
    rw [take_succ_getD (Q 37) 4 (by have := hlen 37 (by decide); omega),p37four,ha11] <;> rfl
  have p38five : (Q 38).take 5=[6,3,9,11,v38] := by
    rw [take_succ_getD (Q 38) 4 (by have := hlen 38 (by decide); omega),h38] <;> rfl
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
  rw [p36four,p37three] at e36four
  have g36four := partial_bounds 36 _ _ _ e36four
  have hz37 : z37=4 ∨ z37=9 := by omega
  have fourthChoices := phase36_fourth_choices a36 z36 p36 (c 36 4) z37
    ha36 hz36 (g36four.1 _ (by simp)) g36four.2 hz37 e36four
  have e36five := caps_window_partial_edge width rows hc b hb
    36 (by decide) 5 (by decide) hw5
  change partialEdgeB 36 ((Q 36).take 5) ((Q 37).take 4) (c 36 5)=true at e36five
  rw [p36five,p37four,ha11] at e36five
  have g36five := partial_bounds 36 _ _ _ e36five
  rcases h37cases with ⟨hthird4,hfour5,hcarry1⟩ | ⟨hthird9,hfour5,hcarry0⟩
  · have hp36 : p36=1 ∨ p36=10 := by omega
    rw [hthird4,hfour5] at e36five
    have hq36 := phase36_good_fifth a36 z36 p36 q36 (c 36 5)
      ha36 hz36 hp36 (g36five.1 _ (by simp)) g36five.2 e36five
    have e36six := caps_window_partial_edge width rows hc b hb
      36 (by decide) 6 (by decide) hw6
    change partialEdgeB 36 ((Q 36).take 6) ((Q 37).take 5) (c 36 6)=true at e36six
    rw [p36six,p37five,hthird4,hfour5] at e36six
    have g36six := partial_bounds 36 _ _ _ e36six
    have hy37 := phase36_next_upper a36 z36 p36 q36 f36 (c 36 6) y37
      hq36 (g36six.1 _ (by simp)) g36six.2 e36six
    have e37five := caps_window_partial_edge width rows hc b hb
      37 (by decide) 5 (by decide) hw5
    change partialEdgeB 37 ((Q 37).take 5) ((Q 38).take 5) (c 37 5)=true at e37five
    rw [p37five,p38five,hthird4,hfour5] at e37five
    have g37five := partial_bounds 37 _ _ _ e37five
    have hv38 := phase37_next_upper y37 (c 37 5) v38 hy37 g37five.2 e37five
    refine ⟨?_,hcarry1,hy37,hv38⟩
    simpa only [ha11,hthird4,hfour5] using p37four
  · exfalso
    have hp36 : p36=6 ∨ p36=15 := by omega
    rw [hthird9,hfour5] at e36five
    obtain ⟨hp15,hq9,hc36zero⟩ := phase36_bad_fifth a36 z36 p36 q36 (c 36 5)
      ha36 hz36 hp36 (g36five.1 _ (by simp)) g36five.2 e36five
    have ports36 : clock (b+36)=1 ∧ advance (b+36)=1 ∧
        leftLow (b+36) (cut (b+36))=0 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    have low36 : lowCarry (b+36) (Q 36) 5=1 := by
      unfold lowCarry
      rw [p36five,hp15,hq9,ports36.2.2]
      rcases ha36 with ha36 | ha36 <;> rcases hz36 with hz36 | hz36 <;>
        simp only [ha36,hz36] <;> rfl
    have full := caps_edge_at width rows hc (b+36) (by omega)
    have next : (b+36+1)%240=b+37 := by omega
    rw [next] at full
    change edgeB width (b+36) (Q 36) (Q 37)=true at full
    exact MovingNineTail.moving_nine_tail_impossible width (b+36) (b+37)
      (Q 36) (Q 37) 5 full ports36.1 ports36.2.1 (by decide) (by omega)
      hq9 low36 hc36zero hcarry0

#print axioms caps_phase38_eleven_history
end W20ScalarT240.Terminal38ElevenHistory
