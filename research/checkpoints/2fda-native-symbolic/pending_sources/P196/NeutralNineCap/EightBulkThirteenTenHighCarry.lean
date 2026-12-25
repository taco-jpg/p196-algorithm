import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThirteenTenClosingRestriction
import P196.NeutralNineCap.EightBulkSixSixCorridor

/-! The remaining high-carry three/twelve branch reaches a forbidden
actual phase5 suffix. All displayed rows belong to the original return. -/
namespace NeutralNineCap.EightBulkThirteenTenHighCarry
open Agent2Exterior PaperMod11
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkTenCorridorTransport
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "thirteenHighPhase5Options" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenThreePredecessors
    `NeutralNineCap.EightBulkThirteenTenThreePredecessors.phase5_previous_options))

private theorem odd_one_extended (E c : Nat) (hq : (E+c)/10=1) :
    oddTail [E,9,7,5,2,5] c 5=
      [(E+c)%10+E%10,9,15,10,4,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_two_extended (A c : Nat) (hA : A≤18) (hc : c≤1) :
    evenTail [A,9,15,10,4,10] c 1 0=
      [(9+(A+c)/10)%10+(A+1)%10,5+(A+c)/10,7,5,5,2] := by
  have hq : (A+c)/10≤1 := by omega
  have h9 : (9+(A+c)/10)/10=(A+c)/10 := by omega
  have h15 : (15+(A+c)/10)/10=1 := by omega
  have hm : (15+(A+c)/10)%10=5+(A+c)/10 := by omega
  simp [evenTail,digits,exitCarry,h9,h15,hm]

private theorem odd_three_extended (B q c : Nat)
    (hB : B≤18) (hq : q≤1) (hc : c≤1) :
    oddTail [B,5+q,7,5,5] c 2=
      [(B+c)%10+B%10,10+2*q+(B+c)/10,14,10,10,4] := by
  have hr : (B+c)/10≤1 := by omega
  have hd : (5+q+(B+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+q+(B+c)/10)%10=5+q+(B+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd' : (5+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm' : (5+q)%10=5+q := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hd',hm'] <;> omega

private theorem even_four_extended (N q r c : Nat)
    (hN : N≤18) (hq : q≤1) (hr : r≤1) (hc : c≤1) :
    evenTail [N,10+2*q+r,14,10,10] c 0 4=
      [2*q+r+(N+c)/10+(N+1)%10,6+2*q+r,6,2,5] := by
  have hp : (N+c)/10≤1 := by omega
  have hd : (10+2*q+r+(N+c)/10)/10=1 := by omega
  have hm : (10+2*q+r+(N+c)/10)%10=2*q+r+(N+c)/10 := by omega
  have hd' : (10+2*q+r+1)/10=1 := by omega
  have hm' : (10+2*q+r+1)%10=1+2*q+r := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hd',hm'] <;> omega

private theorem forced_ten (A B N D q r c3 c4 : Nat)
    (hc4 : c4≤1)
    (hB : B=(9+q)%10+(A+1)%10)
    (hrdef : r=(B+c3)/10)
    (hN : N=(B+c3)%10+B%10)
    (hD : D=2*q+r+(N+c4)/10+(N+1)%10)
    (hF : 6+2*q+r=2 ∨ 6+2*q+r=4 ∨ 6+2*q+r=6) : D=10 := by
  have hq0 : q=0 := by omega
  have hr0 : r=0 := by omega
  have hB9 : B=9 := by
    have he : B=9+(A+1)%10 := by simpa only [hq0,Nat.add_zero,Nat.reduceMod] using hB
    omega
  have hc30 : c3=0 := by omega
  have hN18 : N=18 := by
    simpa only [hB9,hc30,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using hN
  have hdiv : (N+c4)/10=1 := by omega
  have hmod : (N+1)%10=9 := by rw [hN18] <;> rfl
  omega

/-- A complete actual phase1 image with the indicated incoming carry
cannot reach the same return's phase5 six/two corridor. -/
theorem returning_phase_one_nine_seven_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 P5 : List Nat)
    (hrow1 : word 1++R 1=P1++[9,7,5,2,5])
    (hcarry1 : exitCarry P1 0=1)
    (hrow5 : word 5++R 5=P5++[6,2])
    (hcarry5 : exitCarry P5 0=0) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have bound (t : Nat) (ht : t<7) (Q S : List Nat)
      (hX : X t=Q++S) : exitCarry Q (C t)≤1 :=
    exit_bound Q (C t) (hW.low_binary t ht) (by
      intro v hv
      apply hW.source_bounded t ht v
      rw [hX]
      exact List.mem_append_left _ hv)
  have hne : P1≠[] := by
    intro hp
    have hl := congrArg List.length hrow1
    have hlen : (word 1).length=8 := rfl
    simp only [hp,List.length_append,hlen,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨Q1,E,hP1⟩ : ∃ Q1 E, P1=Q1++[E] := by
    rcases List.eq_nil_or_concat P1 with hp|⟨Q1,E,hp⟩
    · exact False.elim (hne hp)
    · exact ⟨Q1,E,by simpa only [List.concat_eq_append] using hp⟩
  have h1 : X 1=Q1++[E,9,7,5,2,5] := by
    simpa only [hP1,List.append_assoc,List.singleton_append] using hrow1
  let c1 := exitCarry Q1 (C 1)
  have hq1 : (E+c1)/10=1 := by
    simpa only [hP1,exit_append,exitCarry] using hcarry1
  let A := (E+c1)%10+E%10
  obtain ⟨Q2,hw1⟩ := odd_window_split Q1 [E,9,7,5,2,5] (C 1) 5
  have h2 : X 2=Q2++[A,9,15,10,4,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change Q2++oddTail [E,9,7,5,2,5] c1 5=X 2++[10] at he
    rw [odd_one_extended E c1 hq1] at he
    have hh : (Q2++[A,9,15,10,4,10])++[10]=X 2++[10] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hA : A≤18 := hW.source_bounded 2 (by decide) A (by rw [h2]; simp)
  let c2 := exitCarry Q2 (C 2)
  have hc2 : c2≤1 := bound 2 (by decide) Q2 _ h2
  let q := (A+c2)/10
  have hq : q≤1 := by dsimp only [q]; omega
  let B := (9+q)%10+(A+1)%10
  obtain ⟨Q3,hw2⟩ := even_window_split Q2 [9,15,10,4,10] A (C 2) 1 0 9
  have h3 : X 3=Q3++[B,5+q,7,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change Q3++evenTail [A,9,15,10,4,10] c2 1 0=X 3++[2] at he
    rw [even_two_extended A c2 hA hc2] at he
    have hh : (Q3++[B,5+q,7,5,5])++[2]=X 3++[2] := by
      simpa only [B,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hB : B≤18 := hW.source_bounded 3 (by decide) B (by rw [h3]; simp)
  let c3 := exitCarry Q3 (C 3)
  have hc3 : c3≤1 := bound 3 (by decide) Q3 _ h3
  let r := (B+c3)/10
  have hr : r≤1 := by dsimp only [r]; omega
  let N := (B+c3)%10+B%10
  obtain ⟨Q4,hw3⟩ := odd_window_split Q3 [B,5+q,7,5,5] (C 3) 2
  have h4 : X 4=Q4++[N,10+2*q+r,14,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change Q4++oddTail [B,5+q,7,5,5] c3 2=X 4++[4] at he
    rw [odd_three_extended B q c3 hB hq hc3] at he
    have hh : (Q4++[N,10+2*q+r,14,10,10])++[4]=X 4++[4] := by
      simpa only [N,r,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hN : N≤18 := hW.source_bounded 4 (by decide) N (by rw [h4]; simp)
  let c4 := exitCarry Q4 (C 4)
  have hc4 : c4≤1 := bound 4 (by decide) Q4 _ h4
  let D := 2*q+r+(N+c4)/10+(N+1)%10
  let F := 6+2*q+r
  obtain ⟨Q5,hw4⟩ := even_window_split Q4 [10+2*q+r,14,10,10] N (C 4) 0 4 9
  have h5 : X 5=Q5++[D,F,6,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change Q5++evenTail [N,10+2*q+r,14,10,10] c4 0 4=X 5++[5] at he
    rw [even_four_extended N q r c4 hN hq hr hc4] at he
    have hh : (Q5++[D,F,6,2])++[5]=X 5++[5] := by
      simpa only [D,F,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hP5 : P5=Q5++[D,F] := by
    have hh : P5++[6,2]=(Q5++[D,F])++[6,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow5.symm.trans h5
    exact List.append_cancel_right hh
  have hsource5 : wordAt 0 5++R 5=(Q5++[D])++[F,5+1,2] := by
    change X 5=(Q5++[D])++[F,5+1,2]
    simpa only [Nat.reduceAdd,List.append_assoc,List.singleton_append] using h5
  have hreset5 : exitCarry ((Q5++[D])++[F]) (lowInAt 0 5)=0 := by
    change exitCarry ((Q5++[D])++[F]) 0=0
    simpa only [hP5,List.append_assoc,List.cons_append,List.nil_append] using hcarry5
  have hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t _htlo hthi
    simpa only [wordAt_time,right_frame_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t (by omega))
  have hFopts := thirteenHighPhase5Options 0 R (Q5++[D]) F 1 (by decide)
    hsource5 hreset5 (fun t hlo hhi => hsteps t hlo (by omega))
  have hF : F=2 ∨ F=4 ∨ F=6 := by
    rcases hFopts with ho|ho
    · have hh := ho.1
      omega
    · exact ho.2
  have hD10 : D=10 := forced_ten A B N D q r c3 c4 hc4 rfl rfl rfl rfl hF
  have hF6 : F=6 := by
    have he : F=6+2*q+r := rfl
    omega
  have hbad5 : wordAt 0 5++R 5=Q5++[10,6,6,2] := by
    change X 5=Q5++[10,6,6,2]
    simpa only [hD10,hF6] using h5
  have hbad := EightBulkSixSixCorridor.phase5_small_six_six_corridor
    0 R Q5 10 (by decide) hbad5 hsteps
  have hten : (10:Nat)=9 := hbad.1
  omega

private theorem first_fifteen_twelve (c : Nat) (hc : c≤1) :
    evenTail [15,12,13,1,1,4] c 1 0=[9,7,5,2,5,5] := by
  have hq : (15+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hq]

/-- The frozen b=1 branch is excluded through the same actual phase5
row, without asserting a return for the auxiliary opening row. -/
theorem returning_full_not_fifteen_twelve_thirteen_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[15,12,13,10,1,4]) : False := by
  obtain ⟨b,_hb,P1,_P3,P5,h1,hc1,_h3,_hc3,h5,hc5,ho⟩ :=
    EightBulkThirteenTenThreePredecessors.returning_full_three_twelve_predecessors
      k R hk h P 15 12 (Or.inr rfl) hroot
  have hb1 : b=1 := by rcases ho with ho|ho <;> omega
  have hs5 : word 5++R 5=P5++[6,2] := by
    simpa only [hb1,Nat.reduceAdd] using h5
  let A : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hA : OpeningWindows A C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hs0 : A 0=(P++[15,12])++[13,10,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  let X : Nat → List Nat := fun t =>
    if t=0 then P++[15,12,13,1,1,4] else A t
  have hW : OpeningWindows X C (fun _ => 9) := by
    have ht := tenCorridorOpeningTransport A C (fun _ => 9) hA
      (P++[15,12]) 13 (by decide) hs0
    simpa only [X,List.append_assoc,List.cons_append,List.nil_append] using ht
  have h0 : X 0=P++[15,12,13,1,1,4] := rfl
  let c := exitCarry P (C 0)
  have hc : c≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro v hv
    apply hW.source_bounded 0 (by decide) v
    rw [h0]
    exact List.mem_append_left _ hv)
  obtain ⟨Q,hw⟩ := even_window_split P [12,13,1,1,4] 15 (C 0) 1 0 9
  have hs1 : X 1=Q++[9,7,5,2,5] := by
    have he := hw.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change Q++evenTail [15,12,13,1,1,4] c 1 0=X 1++[5] at he
    rw [first_fifteen_twelve c hc] at he
    have hh : (Q++[9,7,5,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hP1 : P1=Q++[9] := by
    have hh : P1++[7,5,2,5]=(Q++[9])++[7,5,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using h1.symm.trans hs1
    exact List.append_cancel_right hh
  have hcQ : exitCarry Q 0≤1 := exit_bound Q 0 (by decide) (by
    intro v hv
    apply hW.source_bounded 1 (by decide) v
    rw [hs1]
    exact List.mem_append_left _ hv)
  have hcQ1 : exitCarry Q 0=1 := by
    have he := hc1.trans hb1
    rw [hP1,exit_append] at he
    change (9+exitCarry Q 0)/10=1 at he
    omega
  exact returning_phase_one_nine_seven_impossible k R hk h Q P5 hs1 hcQ1 hs5 hc5

theorem returning_cap_not_fifteen_twelve_thirteen_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[15,12,13,10,1,4]) : False := by
  apply returning_full_not_fifteen_twelve_thirteen_ten_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

private theorem low_cases (a z b : Nat)
    (hbad : ¬(a=12 ∧ z=15))
    (ho : (a=3 ∧ z=0 ∧ b=0) ∨
      (a=12 ∧ (z=9 ∨ z=13) ∧ b=0) ∨
      (a=12 ∧ z=15 ∧ b=1)) :
    b=0 ∧ ((a=3 ∧ z=0) ∨ (a=12 ∧ (z=9 ∨ z=13))) := by
  rcases ho with ho|ho|ho
  · exact ⟨ho.2.2,Or.inl ⟨ho.1,ho.2.1⟩⟩
  · exact ⟨ho.2.2,Or.inr ⟨ho.1,ho.2.1⟩⟩
  · exact False.elim (hbad ⟨ho.1,ho.2.1⟩)

/-- The actual high-carry branch has been excluded. The remaining
three correlated root pairs retain the original root-prefix charge. -/
theorem returning_full_three_twelve_low_carry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat) (ha : a=3 ∨ a=12)
    (hroot : word 0++R 0=P++[z,a,13,10,1,4]) :
    ∃ P1 P3 P5,
      word 1++R 1=P1++[7,5,2,5] ∧ exitCarry P1 0=0 ∧
      word 3++R 3=P3++[6,5,5] ∧ exitCarry P3 0=1 ∧
      word 5++R 5=P5++[5,2] ∧ exitCarry P5 0=0 ∧
      ((a=3 ∧ z=0) ∨ (a=12 ∧ (z=9 ∨ z=13))) ∧
      alternatingSum P%11=
        (-1-(2+(z:Int)-(a:Int))*paritySign P.length)%11 := by
  obtain ⟨b,_hb,P1,P3,P5,h1,hc1,h3,hc3,h5,hc5,ho,hcharge⟩ :=
    EightBulkThirteenTenClosingRestriction.returning_full_three_twelve_closing_restriction
      k R hk h P z a ha hroot
  have hbad : ¬(a=12 ∧ z=15) := by
    intro hh
    have hs : word 0++R 0=P++[15,12,13,10,1,4] := by
      simpa only [hh.1,hh.2] using hroot
    exact returning_full_not_fifteen_twelve_thirteen_ten_tail k R hk h P hs
  obtain ⟨hb0,hlow⟩ := low_cases a z b hbad ho
  refine ⟨P1,P3,P5,h1,hc1.trans hb0,?_,?_,?_,hc5,hlow,hcharge⟩
  · simpa only [hb0,Nat.add_zero] using h3
  · simpa only [hb0,Nat.sub_zero] using hc3
  · simpa only [hb0,Nat.add_zero] using h5

theorem returning_cap_three_twelve_low_carry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat) (ha : a=3 ∨ a=12)
    (hroot : R 0=P++[z,a,13,10,1,4]) :
    ∃ P1 P3 P5,
      word 1++R 1=P1++[7,5,2,5] ∧ exitCarry P1 0=0 ∧
      word 3++R 3=P3++[6,5,5] ∧ exitCarry P3 0=1 ∧
      word 5++R 5=P5++[5,2] ∧ exitCarry P5 0=0 ∧
      ((a=3 ∧ z=0) ∨ (a=12 ∧ (z=9 ∨ z=13))) ∧
      alternatingSum P%11=
        (-1-(2+(z:Int)-(a:Int))*paritySign P.length)%11 := by
  obtain ⟨b,_hb,P1,P3,P5,h1,hc1,h3,hc3,h5,hc5,ho,hcharge⟩ :=
    EightBulkThirteenTenClosingRestriction.returning_cap_three_twelve_closing_restriction
      k R hk h P z a ha hroot
  have hbad : ¬(a=12 ∧ z=15) := by
    intro hh
    have hs : R 0=P++[15,12,13,10,1,4] := by
      simpa only [hh.1,hh.2] using hroot
    exact returning_cap_not_fifteen_twelve_thirteen_ten_tail k R hk h P hs
  obtain ⟨hb0,hlow⟩ := low_cases a z b hbad ho
  refine ⟨P1,P3,P5,h1,hc1.trans hb0,?_,?_,?_,hc5,hlow,hcharge⟩
  · simpa only [hb0,Nat.add_zero] using h3
  · simpa only [hb0,Nat.sub_zero] using hc3
  · simpa only [hb0,Nat.add_zero] using h5

#print axioms returning_phase_one_nine_seven_impossible
#print axioms returning_full_not_fifteen_twelve_thirteen_ten_tail
#print axioms returning_cap_not_fifteen_twelve_thirteen_ten_tail
#print axioms returning_full_three_twelve_low_carry
#print axioms returning_cap_three_twelve_low_carry
end NeutralNineCap.EightBulkThirteenTenHighCarry
