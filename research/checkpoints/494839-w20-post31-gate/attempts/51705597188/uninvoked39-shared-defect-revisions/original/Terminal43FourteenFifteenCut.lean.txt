import P196.W20ScalarT240.Terminal40ZeroThird
import P196.W20ScalarT240.Terminal42EightSixCut
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFour

/-!
Original43 cannot begin [11,12,14,15]. This is independent of B14.
The SAME42 predecessor has second8/17 and third6/15. Second17 conflicts
with the earlier original40 zero-second bound. The [4,8,6] branch is
already excluded. In the remaining [4,8,15] branch the42 edge forces
fourth18, while the SAME41 edge bounds that fourth by17.
Physical/list helpers are credited copies from Terminal42EightSixCut.
No prefix census, new tail induction, or independent inlet is introduced.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal43FourteenFifteenCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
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

private theorem coordinates42 (a z d c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,z,d] dst c=true) :
    dst.getD 1 0=a%10+(4+(a+(z+(d+c)/10)/10)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(a+(z+(d+c)/10)/10)%10 ∧
    dst.getD 3 0=(d+(z+a/10)/10)%10+(z+(d+c)/10)%10 := by
  have h := stationary_output 42 [4,a,z,d] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl⟩

private theorem predecessor42 (a z d c : Nat)
    (ha : a≤18) (hz : z≤18) (hd : d≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a,z,d] [11,12,14,15] c=true) :
    (a=8 ∨ a=17) ∧ (z=6 ∨ z=15) ∧ (z=15 → d=18) := by
  have h3 : (d+c)/10≤1 := by omega
  have h2 : (z+(d+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(d+c)/10)/10)/10≤1 := by omega
  obtain ⟨e1,e2,e3⟩ := coordinates42 a z d c [11,12,14,15] he
  change 12=a%10+(4+(a+(z+(d+c)/10)/10)/10)%10 at e1
  change 14=(z+a/10)%10+(a+(z+(d+c)/10)/10)%10 at e2
  change 15=(d+(z+a/10)/10)%10+(z+(d+c)/10)%10 at e3
  have hsmall : 4+(a+(z+(d+c)/10)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at e1
  have ha' : a=8 ∨ a=17 := by
    have hbit : (a+(z+(d+c)/10)/10)/10=0 ∨
        (a+(z+(d+c)/10)/10)/10=1 := by omega
    rcases hbit with hn | hn
    · rw [hn] at e1
      have hasum : a+(z+(d+c)/10)/10<10 := by omega
      have ha9 : a<10 := by omega
      rw [Nat.mod_eq_of_lt ha9] at e1
      exact Or.inl (by omega)
    · rw [hn] at e1
      have ha9 : 9≤a := by omega
      exact Or.inr (by omega)
  have hz' : z=6 ∨ z=15 := by
    have hbit : (z+(d+c)/10)/10=0 ∨ (z+(d+c)/10)/10=1 := by omega
    rcases hbit with hn | hn
    · have hz9 : z<10 := by omega
      rcases ha' with ha8 | ha17
      · rw [ha8,hn] at e2
        change 14=z%10+8 at e2
        exact Or.inl (by omega)
      · rw [ha17,hn] at e2
        change 14=(z+1)%10+7 at e2
        exact Or.inl (by omega)
    · have hz9 : 9≤z := by omega
      rcases ha' with ha8 | ha17
      · rw [ha8,hn] at e2
        change 14=z%10+9 at e2
        exact Or.inr (by omega)
      · rw [ha17,hn] at e2
        change 14=(z+1)%10+8 at e2
        exact Or.inr (by omega)
  refine ⟨ha',hz',?_⟩
  intro hz15
  rcases ha' with rfl | rfl <;> rw [hz15] at e3
  all_goals
    change 15=(d+1)%10+(15+(d+c)/10)%10 at e3
    have hmod : (15+(d+c)/10)%10=5+(d+c)/10 := by omega
    rw [hmod] at e3
    omega

private theorem coordinates41 (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 41 [2,a,z,x] dst c=true) :
    dst.getD 0 0=2+(2+(a+(z+(x+c)/10)/10)/10)%10 ∧
    dst.getD 1 0=a%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(z+(x+c)/10)%10 ∧
    dst.getD 3 0=(x+(z+a/10)/10)%10+(x+c)%10 := by
  have h := stationary_output 41 [2,a,z,x] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase41_second_seventeen (a z x c targetThird targetFourth : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 41 [2,a,z,x] [4,17,targetThird,targetFourth] c=true) :
    a=8 := by
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+c)/10)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2,e3⟩ :=
    coordinates41 a z x c [4,17,targetThird,targetFourth] he
  change 4=2+(2+(a+(z+(x+c)/10)/10)/10)%10 at e0
  change 17=a%10+(a+(z+(x+c)/10)/10)%10 at e1
  have hsmall : 2+(a+(z+(x+c)/10)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at e0
  have h10 : (a+(z+(x+c)/10)/10)/10=0 := by omega
  have hasum : a+(z+(x+c)/10)/10<10 := by omega
  have ha9 : a<10 := by omega
  rw [Nat.mod_eq_of_lt ha9,Nat.mod_eq_of_lt hasum] at e1
  omega

private theorem phase41_fifteen_eighteen_impossible (a z x c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 41 [2,a,z,x] [4,8,15,18] c=true) : False := by
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+c)/10)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2,e3⟩ := coordinates41 a z x c [4,8,15,18] he
  change 4=2+(2+(a+(z+(x+c)/10)/10)/10)%10 at e0
  change 8=a%10+(a+(z+(x+c)/10)/10)%10 at e1
  change 15=(z+a/10)%10+(z+(x+c)/10)%10 at e2
  change 18=(x+(z+a/10)/10)%10+(x+c)%10 at e3
  have hsmall : 2+(a+(z+(x+c)/10)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at e0
  have h10 : (a+(z+(x+c)/10)/10)/10=0 := by omega
  have hasum : a+(z+(x+c)/10)/10<10 := by omega
  have ha9 : a<10 := by omega
  rw [Nat.mod_eq_of_lt ha9,Nat.mod_eq_of_lt hasum] at e1
  have ha4 : a=4 := by omega
  have h20 : (z+(x+c)/10)/10=0 := by omega
  have hzsum : z+(x+c)/10<10 := by omega
  rw [ha4] at e2 e3
  change 15=z%10+(z+(x+c)/10)%10 at e2
  rw [Nat.mod_eq_of_lt (show z<10 by omega),Nat.mod_eq_of_lt hzsum] at e2
  have hz7 : z=7 := by omega
  have h31 : (x+c)/10=1 := by omega
  rw [hz7] at e3
  change 18=x%10+(x+c)%10 at e3
  omega

private theorem coordinates40 (a z d c : Nat) (dst : List Nat)
    (he : partialEdgeB 40 [2,a,z,d] dst c=true) :
    dst.getD 0 0=a%10+(2+(a+(z+(d+c)/10)/10)/10)%10 ∧
    dst.getD 1 0=(z+a/10)%10+(a+(z+(d+c)/10)/10)%10 ∧
    dst.getD 2 0=(d+(z+a/10)/10)%10+(z+(d+c)/10)%10 := by
  have h := moving_output 40 [2,a,z,d] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl⟩

private theorem phase40_target_eight (a z d c targetThird : Nat)
    (ha : a≤18) (hz : z≤18) (hd : d≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,a,z,d] [2,8,targetThird] c=true) :
    a=0 ∧ 8≤z := by
  have h3 : (d+c)/10≤1 := by omega
  have h2 : (z+(d+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(d+c)/10)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2⟩ := coordinates40 a z d c [2,8,targetThird] he
  change 2=a%10+(2+(a+(z+(d+c)/10)/10)/10)%10 at e0
  change 8=(z+a/10)%10+(a+(z+(d+c)/10)/10)%10 at e1
  have hsmall : 2+(a+(z+(d+c)/10)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at e0
  have h10 : (a+(z+(d+c)/10)/10)/10=0 := by omega
  have ha9 : a<10 := by omega
  rw [Nat.mod_eq_of_lt ha9] at e0
  have ha0 : a=0 := by omega
  rw [ha0] at e1
  change 8=z%10+((z+(d+c)/10)/10)%10 at e1
  rw [Nat.mod_eq_of_lt (show (z+(d+c)/10)/10<10 by omega)] at e1
  have hz8 : 8≤z := by
    by_contra hn
    have hz7 : z≤7 := by omega
    have h20 : (z+(d+c)/10)/10=0 := by omega
    rw [h20,Nat.mod_eq_of_lt (show z<10 by omega)] at e1
    omega
  exact ⟨ha0,hz8⟩

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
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

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

/-- Original capsB alone excludes the four-cell C prefix at original43. -/
theorem caps_phase43_fourteen_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+43) []).take 4≠[11,12,14,15] := by
  intro h43
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let a42 := (Q 42).getD 1 0
  let z42 := (Q 42).getD 2 0
  let d42 := (Q 42).getD 3 0
  let a41 := (Q 41).getD 1 0
  let z41 := (Q 41).getD 2 0
  let x41 := (Q 41).getD 3 0
  change (Q 43).take 4=[11,12,14,15] at h43
  have hw4 := caps_width_four width rows hc
  have hlen (j : Nat) (hj : j≤43) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  have head42 := caps_head_eq_bulk_outside_exceptions width rows hc (b+42)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk42 : (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head42
  rw [bulk42] at head42
  change (Q 42).getD 0 0=4 at head42
  have p42 : (Q 42).take 4=[4,a42,z42,d42] := by
    have h := four_prefix (Q 42) (by have := hlen 42 (by decide); omega)
    change (Q 42).take 4=[(Q 42).getD 0 0,a42,z42,d42] at h
    rw [head42] at h
    exact h
  have edge42 := caps_window_partial_edge width rows hc b hb
    42 (by decide) 4 (by decide) hw4
  change partialEdgeB 42 ((Q 42).take 4) ((Q 43).take 4) (c 42 4)=true at edge42
  rw [p42,h43] at edge42
  have g42 := partial_bounds 42 _ _ _ edge42
  obtain ⟨a42cases,z42cases,d42forced⟩ := predecessor42 a42 z42 d42 (c 42 4)
    (g42.1 _ (by simp)) (g42.1 _ (by simp)) (g42.1 _ (by simp)) g42.2 edge42
  have head41 := caps_head_eq_bulk_outside_exceptions width rows hc (b+41)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk41 : (leftRow (b+41)).getD (cut (b+41)%20) 0=2 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head41
  rw [bulk41] at head41
  change (Q 41).getD 0 0=2 at head41
  have p41 : (Q 41).take 4=[2,a41,z41,x41] := by
    have h := four_prefix (Q 41) (by have := hlen 41 (by decide); omega)
    change (Q 41).take 4=[(Q 41).getD 0 0,a41,z41,x41] at h
    rw [head41] at h
    exact h
  have edge41 := caps_window_partial_edge width rows hc b hb
    41 (by decide) 4 (by decide) hw4
  change partialEdgeB 41 ((Q 41).take 4) ((Q 42).take 4) (c 41 4)=true at edge41
  rw [p41,p42] at edge41
  have g41 := partial_bounds 41 _ _ _ edge41
  have a42eight : a42=8 := by
    rcases a42cases with ha8 | ha17
    · exact ha8
    · have e41 := edge41
      rw [ha17] at e41
      have a41eight := phase41_second_seventeen a41 z41 x41 (c 41 4) z42 d42
        (g41.1 _ (by simp)) (g41.1 _ (by simp)) (g41.1 _ (by simp)) g41.2 e41
      have p41three : (Q 41).take 3=[2,8,z41] := by
        have h := three_prefix (Q 41) (by have := hlen 41 (by decide); omega)
        change (Q 41).take 3=[(Q 41).getD 0 0,a41,z41] at h
        rw [head41,a41eight] at h
        exact h
      let a40 := (Q 40).getD 1 0
      let z40 := (Q 40).getD 2 0
      let d40 := (Q 40).getD 3 0
      have head40 := caps_head_eq_bulk_outside_exceptions width rows hc (b+40)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have bulk40 : (leftRow (b+40)).getD (cut (b+40)%20) 0=2 := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      simp only [headDigit] at head40
      rw [bulk40] at head40
      change (Q 40).getD 0 0=2 at head40
      have p40 : (Q 40).take 4=[2,a40,z40,d40] := by
        have h := four_prefix (Q 40) (by have := hlen 40 (by decide); omega)
        change (Q 40).take 4=[(Q 40).getD 0 0,a40,z40,d40] at h
        rw [head40] at h
        exact h
      have edge40 := caps_window_partial_edge width rows hc b hb
        40 (by decide) 4 (by decide) hw4
      change partialEdgeB 40 ((Q 40).take 4) ((Q 41).take 3) (c 40 4)=true at edge40
      rw [p40,p41three] at edge40
      have g40 := partial_bounds 40 _ _ _ edge40
      obtain ⟨a40zero,z40large⟩ := phase40_target_eight a40 z40 d40 (c 40 4) z41
        (g40.1 _ (by simp)) (g40.1 _ (by simp)) (g40.1 _ (by simp)) g40.2 edge40
      have z40small := Terminal40ZeroThird.caps_phase40_second_zero_third_le_seven
        width rows hc b hb a40zero
      change z40≤7 at z40small
      omega
  have z42fifteen : z42=15 := by
    rcases z42cases with hz6 | hz15
    · have p42three : (Q 42).take 3=[4,8,6] := by
        have h := three_prefix (Q 42) (by have := hlen 42 (by decide); omega)
        change (Q 42).take 3=[(Q 42).getD 0 0,a42,z42] at h
        rw [head42,a42eight,hz6] at h
        exact h
      exact False.elim
        (Terminal42EightSixCut.caps_phase42_eight_six_excluded width rows hc b hb p42three)
    · exact hz15
  have d42eighteen : d42=18 := d42forced z42fifteen
  rw [a42eight,z42fifteen,d42eighteen] at edge41
  exact phase41_fifteen_eighteen_impossible a41 z41 x41 (c 41 4)
    (g41.1 _ (by simp)) (g41.1 _ (by simp)) (g41.1 _ (by simp)) g41.2 edge41

#print axioms caps_phase43_fourteen_fifteen_excluded
end W20ScalarT240.Terminal43FourteenFifteenCut
