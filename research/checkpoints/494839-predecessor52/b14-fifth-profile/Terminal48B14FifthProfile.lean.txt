import P196.W20ScalarT240.Terminal48B14FiveProfile
import P196.W20ScalarT240.Terminal42FifthBounds
import P196.W20ScalarT240.Terminal43FifthFinite

/-! Same-row fifth restrictions. Structural helpers are attributed copies from
Head9Third43Cut and Terminal48B14EarlierProfile. SOURCE ONLY; all new imports,
compilation, official replay and axiom audit remain pending. -/
namespace W20ScalarT240.Terminal48B14FifthProfile
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
open Terminal48B14EarlierProfile Terminal48B14FiveProfile
open Terminal42FifthBounds Terminal43FifthFinite
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def FifthChoices (a x t y c : Nat) : Prop :=
  (a=10 ∧ x=5 ∧ ((t=2 ∧ y=4 ∧ c=1) ∨
     (t=6 ∧ ((y=2 ∧ c=0) ∨ (y=6 ∧ c=1))))) ∨
  (a=14 ∧ x=10 ∧ ((t=2 ∧ y=9 ∧ c=1) ∨ (t=6 ∧ y=11 ∧ c=1))) ∨
  (a=14 ∧ x=15 ∧ t=2 ∧ y=9 ∧ c=0) ∨
  (a=10 ∧ x=7 ∧ t=12 ∧ y=7 ∧ c=1) ∨
  (a=14 ∧ x=12 ∧ t=12 ∧ y=12 ∧ c=1)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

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

private theorem tail_coordinates (Q : List Nat) (a b c d : Nat)
    (h : Q.take 4=[a,b,c,d]) :
    Q.getD 2 0=c ∧ Q.getD 3 0=d := by
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) h
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) h
  have e2 : 2<4 := by decide
  have e3 : 3<4 := by decide
  refine ⟨?_,?_⟩
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt e2] using h2
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt e3] using h3

private theorem third_coordinate (Q : List Nat) (a b c : Nat)
    (h : Q.take 3=[a,b,c]) : Q.getD 2 0=c := by
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) h
  have e2 : 2<3 := by decide
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt e2] using h2

/-- Eight necessary same-row fifth/carry cases follow from three original edges. -/
theorem caps_phase48_b_fourteen_fifth_choices
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14]) :
    FifthChoices ((rows.getD (b+43) []).getD 2 0)
      ((rows.getD (b+43) []).getD 3 0) ((rows.getD (b+45) []).getD 3 0)
      ((rows.getD (b+43) []).getD 4 0)
      (highCarry (b+43) (rows.getD (b+43) []) 5) := by
  let Q := rows.getD (b+43) []
  let R := rows.getD (b+44) []
  let S := rows.getD (b+45) []
  let a := Q.getD 2 0
  let x := Q.getD 3 0
  let y := Q.getD 4 0
  let z := R.getD 2 0
  let w := R.getD 3 0
  let e := R.getD 4 0
  let p := S.getD 2 0
  let t := S.getD 3 0
  let c := highCarry (b+43) Q 5
  let k := highCarry (b+44) R 5
  let h3 := highCarry (b+43) Q 3
  let h4 := highCarry (b+43) Q 4
  change FifthChoices a x t y c
  have profile := caps_phase48_b_fourteen_five_profile width rows hc b hb h48
  change FiveProfile Q R S h3 h4 at profile
  have headProfile := Terminal48B14HeadProfile.caps_phase48_b_fourteen_head_nine_profile
    width rows hc b hb h48
  have headers : Q.take 2=[11,12] ∧ R.take 2=[3,6] ∧ S.take 2=[9,7] := by
    rcases profile with h | h | h | h | h
    all_goals
      refine ⟨?_,?_,?_⟩
      · have hh := congrArg (fun P : List Nat => P.take 2) h.1
        simpa only [List.take_take] using hh
      · have hh := congrArg (fun P : List Nat => P.take 2) h.2.1
        simpa only [List.take_take] using hh
      · have hh := congrArg (fun P : List Nat => P.take 2) h.2.2.1
        simpa only [List.take_take] using hh
  have hw5 := caps_width_five width rows hc
  have hlenQ : Q.length=width :=
    (caps_head_data width rows hc (b+43) (by omega)).source_length
  have hlenR : R.length=width :=
    (caps_head_data width rows hc (b+44) (by omega)).source_length
  have hlenS : S.length=width :=
    (caps_head_data width rows hc (b+45) (by omega)).source_length
  have p43 : Q.take 5=[11,12,a,x,y] := by
    rw [take_succ_getD Q 4 (by omega),take_succ_getD Q 3 (by omega),
      take_succ_getD Q 2 (by omega),headers.1] <;> rfl
  have p44 : R.take 5=[3,6,z,w,e] := by
    rw [take_succ_getD R 4 (by omega),take_succ_getD R 3 (by omega),
      take_succ_getD R 2 (by omega),headers.2.1] <;> rfl
  have p45 : S.take 4=[9,7,p,t] := by
    rw [take_succ_getD S 3 (by omega),take_succ_getD S 2 (by omega),
      headers.2.2] <;> rfl

  have e43 := caps_window_partial_edge width rows hc b hb
    43 (by decide) 5 (by decide) hw5
  change partialEdgeB 43 (Q.take 5) (R.take 5) c=true at e43
  rw [p43,p44] at e43
  have e44 := caps_window_partial_edge width rows hc b hb
    44 (by decide) 5 (by decide) hw5
  change partialEdgeB 44 (R.take 5) (S.take 4) k=true at e44
  rw [p44,p45] at e44
  have g43 := partial_bounds 43 _ _ _ e43
  have g44 := partial_bounds 44 _ _ _ e44
  have hy : y≤18 := g43.1 _ (by simp)
  have he : e≤18 := g44.1 _ (by simp)
  have hcin : c≤1 := g43.2
  have hkin : k≤1 := g44.2
  have equations := two_edges_fifth_equations a x z w y e c k p t e43 e44
  have actualCarry : (y+c)/10=h4 := by
    exact (high_carry_step (b+43) Q 4 (by omega)).symm
  have bounds := caps_phase43_fifth_bounds width rows hc b hb headers.1
  change FifthBounds a x y at bounds
  have target : (p=3 ∧ t=2) ∨ (p=3 ∧ t=6) ∨ (p=7 ∧ t=12) := by
    rcases headProfile with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · exact Or.inl (tail_coordinates S 9 7 3 2 h)
    · exact Or.inr (Or.inl (tail_coordinates S 9 7 3 6 h))
    · exact Or.inr (Or.inr (tail_coordinates S 9 7 7 12 h))
  have coords (A X Z W P N C : Nat)
      (h : EarlierCase Q R S h3 h4 A X Z W P N C) :
      a=A ∧ x=X ∧ z=Z ∧ w=W ∧ p=P ∧ (y+c)/10=C := by
    have hq := tail_coordinates Q 11 12 A X h.1
    have hr := tail_coordinates R 3 6 Z W h.2.1
    have hs := third_coordinate S 9 7 P h.2.2.1
    exact ⟨hq.1,hq.2,hr.1,hr.2,hs,actualCarry.trans h.2.2.2.2⟩
  unfold FifthChoices
  rcases profile with hA | hB | hC | hE | hF
  · obtain ⟨ha,hx,hz,hw,hp,hin⟩ := coords 10 5 1 11 3 0 0 hA
    have ht : t=2 ∨ t=6 := by omega
    have eqs : FifthEquations 10 5 1 11 y e c k t := by
      simpa only [ha,hx,hz,hw] using equations
    have raw := five_third_ten y e c k t hy he hcin hkin hin ht eqs
    have bound := bounds.ten_five ha hx
    exact Or.inl ⟨ha,hx,by omega⟩
  · obtain ⟨ha,hx,hz,hw,hp,hin⟩ := coords 14 10 10 2 3 1 1 hB
    have ht : t=2 ∨ t=6 := by omega
    have eqs : FifthEquations 14 10 10 2 y e c k t := by
      simpa only [ha,hx,hz,hw] using equations
    have raw := ten_third_fourteen y e c k t hy he hcin hkin hin ht eqs
    have bound := bounds.fourteen_ten ha hx
    exact Or.inr (Or.inl ⟨ha,hx,by omega⟩)
  · obtain ⟨ha,hx,hz,hw,hp,hin⟩ := coords 14 15 10 11 3 1 0 hC
    have ht : t=2 ∨ t=6 := by omega
    have eqs : FifthEquations 14 15 10 11 y e c k t := by
      simpa only [ha,hx,hz,hw] using equations
    have raw := fifteen_third_fourteen y e c k t hy he hcin hkin hin ht eqs
    have bound := bounds.fourteen_fifteen ha hx
    exact Or.inr (Or.inr (Or.inl ⟨ha,hx,by omega⟩))
  · obtain ⟨ha,hx,hz,hw,hp,hin⟩ := coords 10 7 1 15 7 0 0 hE
    have ht : t=12 := by omega
    have eqs : FifthEquations 10 7 1 15 y e c k 12 := by
      simpa only [ha,hx,hz,hw,ht] using equations
    have raw := seven_third_ten y e c k hy he hcin hkin hin eqs
    have bound := bounds.ten_seven ha hx
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha,hx,ht,by omega⟩)))
  · obtain ⟨ha,hx,hz,hw,hp,hin⟩ := coords 14 12 10 6 7 1 1 hF
    have ht : t=12 := by omega
    have eqs : FifthEquations 14 12 10 6 y e c k 12 := by
      simpa only [ha,hx,hz,hw,ht] using equations
    have raw := twelve_third_fourteen y e c k hy he hcin hkin hin eqs
    have bound := bounds.fourteen_twelve ha hx
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha,hx,ht,by omega⟩)))

#print axioms caps_phase48_b_fourteen_fifth_choices
end W20ScalarT240.Terminal48B14FifthProfile
