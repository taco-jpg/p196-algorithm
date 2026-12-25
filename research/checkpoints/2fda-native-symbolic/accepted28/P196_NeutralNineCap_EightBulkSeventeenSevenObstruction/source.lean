import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSeventeenFiveSeven

/-! The actual phase2/3 prefix rules exclude the phase5 seven branch.
No returned family is modified. The surviving earlier rows and their
own prefix carries are retained for the next physical consumer. -/
namespace NeutralNineCap.EightBulkSeventeenSevenObstruction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private theorem even_two_predecessor (T c : Nat) (hq : (T+c)/10=1) :
    evenTail [T,9,0,16,0,3,4,10] c 1 0=
      [T%10,10,7,7,3,7,5,2] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem odd_three_nine :
    oddTail [9,10,7,7,3,7,5] 1 2=
      [0,1,15,14,6,14,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem even_four_zero_one (c : Nat) (hc : c≤1) :
    evenTail [0,1,15,14,6,14,10] c 0 4=
      [1,7,11,11,11,6,5] := by
  have hq : c/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq]

private theorem nine_from_actual_exit (T c : Nat)
    (hT : T≤18) (hc : c≤1) (h : (T%10+c)/10=1) :
    T=9 ∧ c=1 := by
  have hm : T%10≤9 :=
    Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have hr : T%10=9 := by omega
  have hc1 : c=1 := by omega
  by_cases hl : T<10
  · have he : T%10=T := Nat.mod_eq_of_lt hl
    exact ⟨by omega,hc1⟩
  · have he : T%10=T-10 := by omega
    omega

private theorem seven_requires_one (c : Nat)
    (h : EightBulkElevenPredecessorArithmetic.Options 7 c) : c=1 := by
  unfold EightBulkElevenPredecessorArithmetic.Options at h
  omega

private theorem one_resets (c : Nat) (hc : c≤1) : (1+c)/10=0 :=
  Nat.div_eq_of_lt (by omega)

private theorem seven_image_forces_ten (S c e w D : Nat)
    (hS : S=9 ∨ S=10) (hc : c≤1) (he : e≤1)
    (hq : (S+c)/10=1) (hw : w=(S+c)%10+S%10)
    (hD : D=5+(w+e)/10+(w+1)%10) (h7 : D=7) :
    S=10 ∧ c=1 := by
  rcases hS with h9|h10
  · have hc1 : c=1 := by omega
    have hw9 : w=9 := by omega
    have hqe : (w+e)/10≤1 := by omega
    have hm : (w+1)%10=0 := by omega
    omega
  · have hwc : w=c := by omega
    have hqe : (w+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
    exact ⟨h10,by omega⟩

private theorem five_image_forces_nine (S c e w D : Nat)
    (hS : S=9 ∨ S=10) (hc : c≤1) (he : e≤1)
    (hq : (S+c)/10=1) (hw : w=(S+c)%10+S%10)
    (hD : D=5+(w+e)/10+(w+1)%10) (h5 : D=5) :
    S=9 ∧ c=1 ∧ w=9 ∧ e=0 := by
  rcases hS with h9|h10
  · have hc1 : c=1 := by omega
    have hw9 : w=9 := by omega
    have hm : (w+1)%10=0 := by omega
    have hqe : (w+e)/10=e := by omega
    exact ⟨h9,hc1,hw9,by omega⟩
  · have hwc : w=c := by omega
    have hqe : (w+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem ten_image_forces_nine (W c S : Nat)
    (hW : W=9 ∨ W=18) (hc : c≤1)
    (hS : S=(W+c)/10+W%10) (h10 : S=10) :
    W=9 ∧ c=1 := by
  rcases hW with h9|h18
  · have hq : (W+c)/10=c := by omega
    have hm : W%10=9 := by omega
    exact ⟨h9,by omega⟩
  · have hq : (W+c)/10=1 := by omega
    have hm : W%10=8 := by omega
    omega

/-- The two displayed rows use their actual prefixes. In particular,
the phase3 exit premise is before10, not merely after that coefficient. -/
theorem returning_phase_two_three_carry_impossible
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P2 P3 : List Nat)
    (h2 : word 2++R 2=P2++[9,0,16,0,3,4,10])
    (hc2 : exitCarry P2 1=1)
    (h3 : word 3++R 3=P3++[10,7,7,3,7,5])
    (hc3 : exitCarry P3 0=1) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have prefix_bound : ∀ t, t<7 → ∀ U S,
      X t=U++S → exitCarry U (C t)≤1 := by
    intro t ht U S hs
    exact exit_bound U (C t) (hW.low_binary t (by omega)) (by
      intro d hd
      apply hW.source_bounded t (by omega) d
      rw [hs]
      exact List.mem_append_left S hd)
  have hP2ne : P2≠[] := by
    intro hz
    have hl := congrArg List.length h2
    have hbulk : (word 2).length=8 := by
      change (wordAt 0 2).length=8
      exact EightBulkWidth.wordAt_length 0 2
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hbulk] at hl
    omega
  obtain ⟨Q,T,hP2⟩ : ∃ Q T, P2=Q++[T] := by
    rcases List.eq_nil_or_concat P2 with hz|⟨Q,T,hQ⟩
    · exact False.elim (hP2ne hz)
    · exact ⟨Q,T,by simpa only [List.concat_eq_append] using hQ⟩
  have hs2 : X 2=Q++[T,9,0,16,0,3,4,10] := by
    simpa only [hP2,List.append_assoc,List.singleton_append] using h2
  have hT18 : T≤18 := hW.source_bounded 2 (by decide) T (by rw [hs2]; simp)
  let e2 := exitCarry Q (C 2)
  have hqT : (T+e2)/10=1 := by
    rw [hP2,exit_append] at hc2
    simpa only [exitCarry,e2,C] using hc2
  have hw2 := hW.window2
  rw [hs2] at hw2
  obtain ⟨Q3,hQ3⟩ := even_window_split Q [9,0,16,0,3,4,10] T (C 2) 1 0 9
  have hs3 : X 3=Q3++[T%10,10,7,7,3,7,5] := by
    have he := hQ3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change Q3++evenTail [T,9,0,16,0,3,4,10] e2 1 0=X 3++[2] at he
    rw [even_two_predecessor T e2 hqT] at he
    have hh : (Q3++[T%10,10,7,7,3,7,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hpref3 : P3=Q3++[T%10] := by
    have he : P3++[10,7,7,3,7,5]=(Q3++[T%10])++[10,7,7,3,7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using h3.symm.trans hs3
    exact List.append_cancel_right he
  let e3 := exitCarry Q3 (C 3)
  have he3 : e3≤1 := prefix_bound 3 (by decide) Q3 _ hs3
  have hq3 : (T%10+e3)/10=1 := by
    rw [hpref3,exit_append] at hc3
    simpa only [exitCarry,e3,C] using hc3
  obtain ⟨hT9,he31⟩ := nine_from_actual_exit T e3 hT18 he3 hq3
  have hs3nine : X 3=Q3++[9,10,7,7,3,7,5] := by
    simpa only [hT9,Nat.reduceMod] using hs3
  have hw3 := hW.window3
  rw [hs3nine] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split Q3 [9,10,7,7,3,7,5] (C 3) 2
  have hs4 : X 4=P4++[0,1,15,14,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [9,10,7,7,3,7,5] e3 2=X 4++[4] at he
    rw [he31,odd_three_nine] at he
    have hh : (P4++[0,1,15,14,6,14,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let e4 := exitCarry P4 (C 4)
  have he4 : e4≤1 := prefix_bound 4 (by decide) P4 _ hs4
  have hw4 := hW.window4
  rw [hs4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [1,15,14,6,14,10] 0 (C 4) 0 4 9
  have hs5 : X 5=P5++[1,7,11,11,11,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [0,1,15,14,6,14,10] e4 0 4=X 5++[5] at he
    rw [even_four_zero_one e4 he4] at he
    have hh : (P5++[1,7,11,11,11,6])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hs5short : wordAt 0 5++R 5=(P5++[1])++[7,11,11,11,6] := by
    simpa only [List.append_assoc,List.singleton_append] using hs5
  have hopt : EightBulkElevenPredecessorArithmetic.Options 7
      (exitCarry (P5++[1]) (lowInAt 0 5)) := by
    apply EightBulkElevenPredecessors.phase_five_eleven_predecessor_options
      0 R (P5++[1]) 7 (by decide) hs5short
    intro t _htlo hthi
    have he := existingCorridorMiddleEdge k R hk h t
      (Nat.lt_of_le_of_lt hthi (by decide : 18<19))
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using he
  have he5 : exitCarry P5 (lowInAt 0 5)≤1 := by
    change exitCarry P5 (C 5)≤1
    exact prefix_bound 5 (by decide) P5 _ hs5
  have hz5 : exitCarry (P5++[1]) (lowInAt 0 5)=0 := by
    rw [exit_append]
    exact one_resets _ he5
  have ho5 : exitCarry (P5++[1]) (lowInAt 0 5)=1 :=
    seven_requires_one _ hopt
  exact Nat.zero_ne_one (hz5.symm.trans ho5)

private theorem phase_three_image
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (S : Nat)
    (hsource : word 3++R 3=P++[S,7,7,3,7,5])
    (hcarry : exitCarry (P++[S]) 0=1) :
    ∃ P4 w P5 D,
      word 4++R 4=P4++[w,15,14,6,14,10] ∧
      w=(S+exitCarry P 0)%10+S%10 ∧
      word 5++R 5=P5++[D,11,11,11,6] ∧
      D=5+(w+exitCarry P4 1)/10+(w+1)%10 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 3=P++[S,7,7,3,7,5] at hsource
  let c3 := exitCarry P (C 3)
  have hq : (S+c3)/10=1 := by
    rw [exit_append] at hcarry
    simpa only [exitCarry,c3,C] using hcarry
  let w := (S+c3)%10+S%10
  have hw3 := hW.window3
  rw [hsource] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P [S,7,7,3,7,5] (C 3) 2
  have hs4 : X 4=P4++[w,15,14,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [S,7,7,3,7,5] c3 2=X 4++[4] at he
    rw [existingFiveSevenOddThree S c3 hq] at he
    have hh : (P4++[w,15,14,6,14,10])++[4]=X 4++[4] := by
      simpa only [w,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hw18 : w≤18 := hW.source_bounded 4 (by decide) w (by rw [hs4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro z hz
    apply hW.source_bounded 4 (by decide) z
    rw [hs4]
    exact List.mem_append_left [w,15,14,6,14,10] hz)
  let D := 5+(w+c4)/10+(w+1)%10
  have hw4 := hW.window4
  rw [hs4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [15,14,6,14,10] w (C 4) 0 4 9
  have hs5 : X 5=P5++[D,11,11,11,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [w,15,14,6,14,10] c4 0 4=X 5++[5] at he
    rw [existingFiveSevenEvenFour w c4 hw18 hc4] at he
    have hh : (P5++[D,11,11,11,6])++[5]=X 5++[5] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  exact ⟨P4,w,P5,D,hs4,rfl,hs5,rfl⟩

private theorem actual_prefix_bound
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (t : Nat) (ht : t<7) (P S : List Nat)
    (hs : word t++R t=P++S) :
    exitCarry P (if t%2=0 then 1 else 0)≤1 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  exact exit_bound P (C t) (hW.low_binary t (by omega)) (by
    intro z hz
    apply hW.source_bounded t (by omega) z
    change z ∈ word t++R t
    rw [hs]
    exact List.mem_append_left S hz)

private theorem images_not_seven
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (himages : EightBulkSeventeenSecondPredecessors.PhaseTwoThreeImages R)
    (P5 : List Nat)
    (h5 : word 5++R 5=P5++[7,11,11,11,6]) : False := by
  obtain ⟨P2,W,P3,S,h2,hWopts,h3,hS,hformula,hcAfter⟩ := himages
  obtain ⟨P4,w,Q5,D,h4,hw,h5',hD⟩ :=
    phase_three_image k R hk h P3 S h3 hcAfter
  have hD7 : D=7 := by
    have he : (Q5++[D])++[11,11,11,6]=(P5++[7])++[11,11,11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using h5'.symm.trans h5
    have hh := congrArg (fun A : List Nat => A.getLastD 0) (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  have hc3 : exitCarry P3 0≤1 :=
    actual_prefix_bound k R hk h 3 (by decide) P3 _ h3
  have hc4 : exitCarry P4 1≤1 :=
    actual_prefix_bound k R hk h 4 (by decide) P4 _ h4
  have hq : (S+exitCarry P3 0)/10=1 := by
    rw [exit_append] at hcAfter
    exact hcAfter
  obtain ⟨hS10,hc31⟩ := seven_image_forces_ten S _ _ w D hS hc3 hc4 hq hw hD hD7
  have hc2 : exitCarry P2 1≤1 :=
    actual_prefix_bound k R hk h 2 (by decide) P2 _ h2
  obtain ⟨hW9,hc21⟩ := ten_image_forces_nine W _ S hWopts hc2 hformula hS10
  apply returning_phase_two_three_carry_impossible k R hk h P2 P3
  · simpa only [hW9] using h2
  · exact hc21
  · simpa only [hS10] using h3
  · exact hc31

/-- Every actual full root17 return has the same surviving phase3,
phase4 and phase5 corridor, with all three actual prefix carries. -/
theorem returning_full_seventeen_five_corridor
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[17,9,0,1,1,4]) :
    ∃ P3 P4 P5,
      word 3++R 3=P3++[9,7,7,3,7,5] ∧ exitCarry P3 0=1 ∧
      word 4++R 4=P4++[9,15,14,6,14,10] ∧ exitCarry P4 1=0 ∧
      word 5++R 5=P5++[5,11,11,11,6] ∧
      exitCarry P5 (lowInAt 0 5)=0 := by
  have hlen : 2≤P.length := by
    have hl := congrArg List.length hroot
    have hbulk : (word 0).length=8 := by decide
    simp only [List.length_append,List.length_cons,List.length_nil,hbulk] at hl
    omega
  have hPne : P≠[] := by
    intro hz
    simp only [hz,List.length_nil] at hlen
    omega
  obtain ⟨Q,a,hP⟩ : ∃ Q a, P=Q++[a] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,a,hQ⟩
    · exact False.elim (hPne hz)
    · exact ⟨Q,a,by simpa only [List.concat_eq_append] using hQ⟩
  have hQne : Q≠[] := by
    intro hz
    rw [hP,hz] at hlen
    simp only [List.nil_append,List.length_cons,List.length_nil] at hlen
    omega
  obtain ⟨T,z,hQ⟩ : ∃ T z, Q=T++[z] := by
    rcases List.eq_nil_or_concat Q with hz|⟨T,z,hT⟩
    · exact False.elim (hQne hz)
    · exact ⟨T,z,by simpa only [List.concat_eq_append] using hT⟩
  have hroot2 : word 0++R 0=T++[z,a,17,9,0,1,1,4] := by
    simpa only [hP,hQ,List.append_assoc,List.singleton_append] using hroot
  have himages :=
    (EightBulkSeventeenSecondPredecessors.returning_full_seventeen_second_corridor
      k R hk h T z a hroot2).2.2.2
  obtain ⟨Q5,D0,h5base,hpairs⟩ :=
    EightBulkSeventeenFiveSeven.returning_full_seventeen_five_seven k R hk h P hroot
  have hfive : ∃ P5, word 5++R 5=P5++[5,11,11,11,6] ∧
      exitCarry P5 (lowInAt 0 5)=0 := by
    rcases hpairs with h5|h7
    · exact ⟨Q5,by simpa only [h5.1] using h5base,h5.2⟩
    · have hs7 : word 5++R 5=Q5++[7,11,11,11,6] := by
        simpa only [h7.1] using h5base
      exact False.elim (images_not_seven k R hk h himages Q5 hs7)
  obtain ⟨P5,h5,hc5⟩ := hfive
  obtain ⟨_P2,_W,P3,S,_h2,_hWopts,h3,hS,_hformula,hcAfter⟩ := himages
  obtain ⟨P4,w,Q5',D,h4,hw,h5',hD⟩ :=
    phase_three_image k R hk h P3 S h3 hcAfter
  have hD5 : D=5 := by
    have he : (Q5'++[D])++[11,11,11,6]=(P5++[5])++[11,11,11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using h5'.symm.trans h5
    have hh := congrArg (fun A : List Nat => A.getLastD 0) (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  have hc3 : exitCarry P3 0≤1 :=
    actual_prefix_bound k R hk h 3 (by decide) P3 _ h3
  have hc4 : exitCarry P4 1≤1 :=
    actual_prefix_bound k R hk h 4 (by decide) P4 _ h4
  have hq : (S+exitCarry P3 0)/10=1 := by
    rw [exit_append] at hcAfter
    exact hcAfter
  obtain ⟨hS9,hc31,hw9,hc40⟩ :=
    five_image_forces_nine S _ _ w D hS hc3 hc4 hq hw hD hD5
  refine ⟨P3,P4,P5,?_,hc31,?_,hc40,h5,hc5⟩
  · simpa only [hS9] using h3
  · simpa only [hw9] using h4

/-- Free-cap form, retaining the actual complete eight-cell collar. -/
theorem returning_cap_seventeen_five_corridor
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[17,9,0,1,1,4]) :
    ∃ P3 P4 P5,
      word 3++R 3=P3++[9,7,7,3,7,5] ∧ exitCarry P3 0=1 ∧
      word 4++R 4=P4++[9,15,14,6,14,10] ∧ exitCarry P4 1=0 ∧
      word 5++R 5=P5++[5,11,11,11,6] ∧
      exitCarry P5 (lowInAt 0 5)=0 := by
  apply returning_full_seventeen_five_corridor k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_phase_two_three_carry_impossible
#print axioms returning_full_seventeen_five_corridor
#print axioms returning_cap_seventeen_five_corridor
end NeutralNineCap.EightBulkSeventeenSevenObstruction
