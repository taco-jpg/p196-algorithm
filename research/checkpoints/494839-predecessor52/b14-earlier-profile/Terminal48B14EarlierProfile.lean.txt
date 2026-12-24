import P196.W20ScalarT240.Head45EarlierSeconds
import P196.W20ScalarT240.Terminal48B14HeadProfile
import P196.W20ScalarT240.Terminal42B14Boundary

/-!
Earlier original42/43/44 restrictions for the B14 history.
The first endpoint bounds original43 fourth when its first three cells are
11,12,14. The second retains six exact shared-row prefix/carry alternatives.
It removes two of eight algebraic predecessors, without excluding B14.

Private list/partial-output helpers are attributed copies from
Head45EarlierSeconds and Terminal42B14Boundary. getD_at/high_carry_step
are copied unchanged from accepted MovingNineTail, with JointPhysical
provenance. No nine-tail induction, finite census, or constructor is repeated.
Pending imported statements remain pending dependencies.
SOURCE ONLY: compilation, official replay and axiom audit are pending.
-/
namespace W20ScalarT240.Terminal48B14EarlierProfile
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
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

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),take_succ_getD Q 2 (by omega),
    take_succ_getD Q 1 (by omega),take_succ_getD Q 0 (by omega)] <;> rfl

private theorem first_three_of_four (Q : List Nat) (a b c d : Nat)
    (hQ : Q.take 4=[a,b,c,d]) : Q.take 3=[a,b,c] := by
  have h := congrArg (fun P : List Nat => P.take 3) hQ
  simpa only [List.take_take] using h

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

private theorem coordinates42 (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,z,x] dst c = true) :
    dst.getD 1 0 = a%10+(4+(a+(z+(x+c)/10)/10)/10)%10 ∧
    dst.getD 2 0 = (z+a/10)%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 3 0 = (x+(z+a/10)/10)%10+(z+(x+c)/10)%10 := by
  have hout := stationary_output 42 [4,a,z,x] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

private theorem phase42_twelve_fourteen_fourth_bound (a z x c w : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a,z,x] [11,12,14,w] c = true) :
    w≤16 := by
  have h3 : (x+c)/10≤1 := by omega
  have h2 : (z+(x+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+c)/10)/10)/10≤1 := by omega
  have bits3 : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  have bits2 : (z+(x+c)/10)/10=0 ∨
      (z+(x+c)/10)/10=1 := by omega
  have bits1 : (a+(z+(x+c)/10)/10)/10=0 ∨
      (a+(z+(x+c)/10)/10)/10=1 := by omega
  obtain ⟨e1,e2,e3⟩ := coordinates42 a z x c [11,12,14,w] he
  change 12=a%10+(4+(a+(z+(x+c)/10)/10)/10)%10 at e1
  change 14=(z+a/10)%10+(a+(z+(x+c)/10)/10)%10 at e2
  change w=(x+(z+a/10)/10)%10+(z+(x+c)/10)%10 at e3
  have ha' : a=8 ∨ a=17 := by
    rcases bits1 with h | h <;> rw [h] at e1 <;> omega
  have hz' : z=6 ∨ z=15 := by
    rcases ha' with rfl | rfl <;>
      rcases bits2 with h | h <;> rw [h] at e2 <;> omega
  have hhi : (z+(x+c)/10)%10≤7 := by
    rcases hz' with rfl | rfl <;>
      rcases bits3 with h | h <;> simp [h]
  have hlo : (x+(z+a/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  omega

/-- An original42 edge with target first three11,12,14 has target fourth
at most16. This restriction needs no B14 assumption. -/
theorem caps_phase43_twelve_fourteen_fourth_le_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 3=[11,12,14]) :
    (rows.getD (b+43) []).getD 3 0≤16 := by
  let Q := rows.getD (b+42) []
  let R := rows.getD (b+43) []
  have hw5 := caps_width_five width rows hc
  have hlenQ : Q.length=width :=
    (caps_head_data width rows hc (b+42) (by omega)).source_length
  have hlenR : R.length=width :=
    (caps_head_data width rows hc (b+43) (by omega)).source_length
  have p42 := four_prefix Q (by omega)
  have p43 : R.take 4=[11,12,14,R.getD 3 0] := by
    change R.take 3=[11,12,14] at h43
    rw [take_succ_getD R 3 (by omega),h43] <;> rfl
  have hhead : Q.getD 0 0=4 := by
    have h := caps_head_bulk_except45 width rows hc (b+42) (by omega) (by omega)
    have hp : (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    simpa only [headDigit,Q,hp] using h
  have he := caps_window_partial_edge width rows hc b hb
    42 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 42 (Q.take 4) (R.take 4)
    (highCarry (b+42) Q 4)=true at he
  rw [p42,hhead,p43] at he
  have hg := partial_bounds 42 _ _ _ he
  exact phase42_twelve_fourteen_fourth_bound
    (Q.getD 1 0) (Q.getD 2 0) (Q.getD 3 0) (highCarry (b+42) Q 4)
    (R.getD 3 0) (hg.1 _ (by simp)) (hg.1 _ (by simp))
    (hg.1 _ (by simp)) hg.2 he


private theorem coordinates43 (a x c z w : Nat)
    (he : partialEdgeB 43 [11,12,a,x] [3,6,z,w] c=true) :
    6=3+(12+(a+(x+c)/10)/10)%10 ∧
    z=(a+1)%10+(a+(x+c)/10)%10 ∧
    w=(x+(a+1)/10)%10+(x+c)%10 := by
  have hout := stationary_output 43 [11,12,a,x] [3,6,z,w] c (by decide) he
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) hout
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) hout
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) hout
  exact ⟨h1.symm,h2.symm,h3.symm⟩

private theorem coordinates44 (z w c p : Nat)
    (he : partialEdgeB 44 [3,6,z,w] [9,7,p] c=true) :
    7=z%10+(6+(z+(w+c)/10)/10)%10 ∧
    p=(w+z/10)%10+(z+(w+c)/10)%10 := by
  have hout := moving_output 44 [3,6,z,w] [9,7,p] c (by decide) he
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) hout
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) hout
  exact ⟨h1.symm,h2.symm⟩

private theorem phase44_choices (z w c p : Nat)
    (hz : z≤18) (hw : w≤18) (hc : c≤1) (hp : p=3 ∨ p=7)
    (he : partialEdgeB 44 [3,6,z,w] [9,7,p] c=true) :
    (z=1 ∨ z=10) ∧
      ((p=3 ∧ (w=2 ∨ w=11)) ∨ (p=7 ∧ (w=6 ∨ w=15))) := by
  obtain ⟨e1,e2⟩ := coordinates44 z w c p he
  have hn : (w+c)/10≤1 := by omega
  have hm : (z+(w+c)/10)/10≤1 := by omega
  have hnb : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have hmb : (z+(w+c)/10)/10=0 ∨
      (z+(w+c)/10)/10=1 := by omega
  have hz' : z=1 ∨ z=10 := by
    rcases hnb with hn0 | hn0 <;>
      rcases hmb with hm0 | hm0 <;> rw [hm0] at e1
    all_goals rw [hn0] at hm0
    all_goals omega
  refine ⟨hz',?_⟩
  rcases hp with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    rcases hz' with rfl | rfl <;>
      rcases hnb with hn0 | hn0 <;> simp [hn0] at e2 <;> omega
  · right
    refine ⟨rfl,?_⟩
    rcases hz' with rfl | rfl <;>
      rcases hnb with hn0 | hn0 <;> simp [hn0] at e2 <;> omega

private theorem phase43_choices (a x c z w : Nat)
    (ha : a≤18) (hx : x≤18) (hc : c≤1) (hz : z=1 ∨ z=10)
    (he : partialEdgeB 43 [11,12,a,x] [3,6,z,w] c=true) :
    ((a=10 ∧ z=1 ∧ (x+c)/10=0) ∨
     (a=14 ∧ z=10 ∧ (x+c)/10=1)) ∧
    w=(x+1)%10+(x+c)%10 := by
  obtain ⟨e1,e2,e3⟩ := coordinates43 a x c z w he
  have hn : (x+c)/10≤1 := by omega
  have hm : (a+(x+c)/10)/10≤1 := by omega
  have hnb : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  have hmb : (a+(x+c)/10)/10=0 ∨
      (a+(x+c)/10)/10=1 := by omega
  have hm1 : (a+(x+c)/10)/10=1 := by
    rcases hmb with hm0 | hm1
    · rw [hm0] at e1
      omega
    · exact hm1
  have hcases : (a=10 ∧ z=1 ∧ (x+c)/10=0) ∨
      (a=14 ∧ z=10 ∧ (x+c)/10=1) := by
    rcases hnb with hn0 | hn1
    · rw [hn0] at hm1 e2
      rcases hz with hz1 | hz10
      · exact Or.inl ⟨by omega,hz1,hn0⟩
      · omega
    · rw [hn1] at hm1 e2
      rcases hz with hz1 | hz10
      · omega
      · exact Or.inr ⟨by omega,hz10,hn1⟩
  refine ⟨hcases,?_⟩
  rcases hcases with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> exact e3

private theorem fourth_choices (x c n w : Nat)
    (hx : x≤18) (hc : c≤1) (hn : n=0 ∨ n=1)
    (hin : (x+c)/10=n) (he : w=(x+1)%10+(x+c)%10) :
    (w=2 → x=10*n ∧ c=1) ∧
    (w=11 → x=5+10*n ∧ c=0) ∧
    (w=6 → x=2+10*n ∧ c=1) ∧
    (w=15 → x=7+10*n ∧ c=0) := by
  have hcb : c=0 ∨ c=1 := by omega
  rcases hn with rfl | rfl <;> rcases hcb with rfl | rfl <;> omega

/-- One alternative binds three actual rows and the same two source43 carries. -/
def EarlierCase (Q R S : List Nat) (h3 h4 : Nat)
    (a x z w p c3 c4 : Nat) : Prop :=
  Q.take 4=[11,12,a,x] ∧ R.take 4=[3,6,z,w] ∧ S.take 3=[9,7,p] ∧
  h3=c3 ∧ h4=c4

/-- Six necessary earlier profiles, with no assertion of realizability. -/
def EarlierProfile (Q R S : List Nat) (h3 h4 : Nat) : Prop :=
  EarlierCase Q R S h3 h4 10 5 1 11 3 0 0 ∨
  EarlierCase Q R S h3 h4 14 10 10 2 3 1 1 ∨
  EarlierCase Q R S h3 h4 14 15 10 11 3 1 0 ∨
  EarlierCase Q R S h3 h4 10 2 1 6 7 0 1 ∨
  EarlierCase Q R S h3 h4 10 7 1 15 7 0 0 ∨
  EarlierCase Q R S h3 h4 14 12 10 6 7 1 1

private theorem earlier_profile_of_third
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h9 : (rows.getD (b+45) []).getD 0 0=9)
    (p : Nat) (hp : p=3 ∨ p=7)
    (p45 : (rows.getD (b+45) []).take 3=[9,7,p]) :
    EarlierProfile (rows.getD (b+43) []) (rows.getD (b+44) [])
      (rows.getD (b+45) [])
      (highCarry (b+43) (rows.getD (b+43) []) 3)
      (highCarry (b+43) (rows.getD (b+43) []) 4) := by
  let Q := rows.getD (b+43) []
  let R := rows.getD (b+44) []
  let S := rows.getD (b+45) []
  let a := Q.getD 2 0
  let x := Q.getD 3 0
  let z := R.getD 2 0
  let w := R.getD 3 0
  let c := highCarry (b+43) Q 4
  let d := highCarry (b+44) R 4
  let h3 := highCarry (b+43) Q 3
  change S.take 3=[9,7,p] at p45
  change EarlierProfile Q R S h3 c
  have hw5 := caps_width_five width rows hc
  have hlenQ : Q.length=width :=
    (caps_head_data width rows hc (b+43) (by omega)).source_length
  have hlenR : R.length=width :=
    (caps_head_data width rows hc (b+44) (by omega)).source_length
  have seconds := Head45EarlierSeconds.caps_head45_nine_forces_earlier_seconds
    width rows hc b hb h9
  have s43 : Q.getD 1 0=12 := seconds.1
  have s44 : R.getD 1 0=6 := seconds.2.1
  have head43 : Q.getD 0 0=11 := by
    have h := caps_head_bulk_except45 width rows hc (b+43) (by omega) (by omega)
    have hs : (leftRow (b+43)).getD (cut (b+43)%20) 0=11 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    simpa only [headDigit,Q,hs] using h
  have head44 : R.getD 0 0=3 := by
    have h := caps_head_bulk_except45 width rows hc (b+44) (by omega) (by omega)
    have hs : (leftRow (b+44)).getD (cut (b+44)%20) 0=3 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    simpa only [headDigit,R,hs] using h
  have p43 : Q.take 4=[11,12,a,x] := by
    have h := four_prefix Q (by omega)
    rw [head43,s43] at h
    exact h
  have p44 : R.take 4=[3,6,z,w] := by
    have h := four_prefix R (by omega)
    rw [head44,s44] at h
    exact h
  have e43 := caps_window_partial_edge width rows hc b hb
    43 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 43 (Q.take 4) (R.take 4) c=true at e43
  rw [p43,p44] at e43
  have e44 := caps_window_partial_edge width rows hc b hb
    44 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 44 (R.take 4) (S.take 3) d=true at e44
  rw [p44,p45] at e44
  have g43 := partial_bounds 43 _ _ _ e43
  have g44 := partial_bounds 44 _ _ _ e44
  have ha : a≤18 := g43.1 _ (by simp)
  have hx : x≤18 := g43.1 _ (by simp)
  have hz : z≤18 := g44.1 _ (by simp)
  have hw : w≤18 := g44.1 _ (by simp)
  have choices44 := phase44_choices z w d p hz hw g44.2 hp e44
  have choices43 := phase43_choices a x c z w ha hx g43.2 choices44.1 e43
  have hstep : h3=(x+c)/10 := by
    have h := high_carry_step (b+43) Q 3 (by omega)
    exact h
  have pack (A X Z W P C3 C4 : Nat)
      (hA : a=A) (hX : x=X) (hZ : z=Z) (hW : w=W) (hP : p=P)
      (hC3 : h3=C3) (hC4 : c=C4) :
      EarlierCase Q R S h3 c A X Z W P C3 C4 := by
    refine ⟨?_,?_,?_,hC3,hC4⟩
    · simpa only [hA,hX] using p43
    · simpa only [hZ,hW] using p44
    · simpa only [hP] using p45
  unfold EarlierProfile
  rcases choices43.1 with ⟨hA,hZ,hN⟩ | ⟨hA,hZ,hN⟩
  · have hC3 : h3=0 := hstep.trans hN
    have hfour := fourth_choices x c 0 w hx g43.2 (Or.inl rfl) hN choices43.2
    rcases choices44.2 with ⟨hP,hW⟩ | ⟨hP,hW⟩
    · rcases hW with hW | hW
      · have hX : x=0 ∧ c=1 := hfour.1 hW
        exfalso
        apply Terminal42B14Boundary.caps_phase43_eleven_twelve_ten_zero_excluded
          width rows hc b hb
        simpa only [hA,hX.1] using p43
      · have hX : x=5 ∧ c=0 := hfour.2.1 hW
        exact Or.inl (pack 10 5 1 11 3 0 0 hA hX.1 hZ hW hP hC3 hX.2)
    · rcases hW with hW | hW
      · have hX : x=2 ∧ c=1 := hfour.2.2.1 hW
        exact Or.inr (Or.inr (Or.inr (Or.inl
          (pack 10 2 1 6 7 0 1 hA hX.1 hZ hW hP hC3 hX.2))))
      · have hX : x=7 ∧ c=0 := hfour.2.2.2 hW
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (pack 10 7 1 15 7 0 0 hA hX.1 hZ hW hP hC3 hX.2)))))
  · have hC3 : h3=1 := hstep.trans hN
    have hfour := fourth_choices x c 1 w hx g43.2 (Or.inr rfl) hN choices43.2
    rcases choices44.2 with ⟨hP,hW⟩ | ⟨hP,hW⟩
    · rcases hW with hW | hW
      · have hX : x=10 ∧ c=1 := hfour.1 hW
        exact Or.inr (Or.inl
          (pack 14 10 10 2 3 1 1 hA hX.1 hZ hW hP hC3 hX.2))
      · have hX : x=15 ∧ c=0 := hfour.2.1 hW
        exact Or.inr (Or.inr (Or.inl
          (pack 14 15 10 11 3 1 0 hA hX.1 hZ hW hP hC3 hX.2)))
    · rcases hW with hW | hW
      · have hX : x=12 ∧ c=1 := hfour.2.2.1 hW
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (pack 14 12 10 6 7 1 1 hA hX.1 hZ hW hP hC3 hX.2)))))
      · have hX : x=17 ∧ c=0 := hfour.2.2.2 hW
        have bad : Q.take 4=[11,12,14,17] := by
          simpa only [hA,hX.1] using p43
        have p3 := first_three_of_four Q 11 12 14 17 bad
        have hbound := caps_phase43_twelve_fourteen_fourth_le_sixteen
          width rows hc b hb p3
        change x≤16 at hbound
        omega

/-- B14 retains six original43/44/45 profiles. Each carry belongs to the
same actual source43 row; the original offsets are not identified. -/
theorem caps_phase48_b_fourteen_earlier_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14]) :
    EarlierProfile (rows.getD (b+43) []) (rows.getD (b+44) [])
      (rows.getD (b+45) [])
      (highCarry (b+43) (rows.getD (b+43) []) 3)
      (highCarry (b+43) (rows.getD (b+43) []) 4) := by
  have h9 := Terminal48B14Head.caps_phase48_b_fourteen_forces_head_nine
    width rows hc b hb h48
  have profile := Terminal48B14HeadProfile.caps_phase48_b_fourteen_head_nine_profile
    width rows hc b hb h48
  rcases profile with ⟨hP,_⟩ | ⟨hP,_⟩ | ⟨hP,_⟩
  · exact earlier_profile_of_third width rows hc b hb h9 3 (Or.inl rfl)
      (first_three_of_four _ 9 7 3 2 hP)
  · exact earlier_profile_of_third width rows hc b hb h9 3 (Or.inl rfl)
      (first_three_of_four _ 9 7 3 6 hP)
  · exact earlier_profile_of_third width rows hc b hb h9 7 (Or.inr rfl)
      (first_three_of_four _ 9 7 7 12 hP)

#print axioms caps_phase43_twelve_fourteen_fourth_le_sixteen
#print axioms caps_phase48_b_fourteen_earlier_profile
end W20ScalarT240.Terminal48B14EarlierProfile
