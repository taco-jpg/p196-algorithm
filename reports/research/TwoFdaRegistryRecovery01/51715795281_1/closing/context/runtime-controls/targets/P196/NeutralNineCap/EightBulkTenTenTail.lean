import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTenOpeningImages
import P196.NeutralNineCap.EightBulkTenRefinedPredecessors
import P196.NeutralNineCap.EightBulkTenPhaseTwo

/-! The ten predecessor is excluded from the actual ten-root branch.
The existing corridor is entered at the actual phase1 row; all later
windows, prefix carries and the positive whole return remain unchanged. -/
namespace NeutralNineCap.EightBulkTenTenTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The existing ten corridor depends only on its actual phase1 entry
and the later physical windows of the same returned family. -/
theorem returning_phase_one_zero_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (hsource : word 1++R 1=P1++[0,10,1,2,5]) :
    ∃ P3 P5,
      exitCarry P1 0=1 ∧
      word 3++R 3=P3++[2,3,7,5] ∧ exitCarry P3 0=1 ∧
      word 5++R 5=P5++[11,11,6] ∧ exitCarry P5 0=1 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h1 : X 1=P1++[0,10,1,2,5] := hsource
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro a ha
    apply hW.source_bounded 1 (by decide) a
    rw [h1]
    exact List.mem_append_left [0,10,1,2,5] ha)
  let t := c1+1
  have htlo : 1≤t := by dsimp only [t]; omega
  have hthi : t≤2 := by dsimp only [t]; omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [0,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[t,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [0,10,1,2,5] c1 5=X 2++[10] at he
    have hf : oddTail [0,10,1,2,5] c1 5=[t,0,3,4,10,10] := by
      simpa only [t,Nat.reduceMul,Nat.zero_add] using
        existingTenCorridorOddOne 0 c1 (by decide) hc1
    rw [hf] at he
    have hh : (P2++[t,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro a ha
    apply hW.source_bounded 2 (by decide) a
    rw [h2]
    exact List.mem_append_left [t,0,3,4,10] ha)
  have htmod : t%10=t := Nat.mod_eq_of_lt (by omega)
  have htdiv : (t+c2)/10=0 := Nat.div_eq_of_lt (by omega)
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [0,3,4,10] t (C 2) 1 0 9
  have h3 : X 3=P3++[t,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [t,0,3,4,10] c2 1 0=X 3++[2] at he
    have hf : evenTail [t,0,3,4,10] c2 1 0=[t,3,7,5,2] := by
      simpa only [htmod,htdiv,Nat.add_zero] using
        existingTenCorridorEvenTwo t c2 (by omega) hc2
    rw [hf] at he
    have hh : (P3++[t,3,7,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro a ha
    apply hW.source_bounded 3 (by decide) a
    rw [h3]
    exact List.mem_append_left [t,3,7,5] ha)
  let p := 2*t+c3
  have hplo : 2≤p := by dsimp only [p]; omega
  have hphi : p≤5 := by dsimp only [p]; omega
  have htmod3 : (t+c3)%10=t+c3 := Nat.mod_eq_of_lt (by omega)
  have htdiv3 : (t+c3)/10=0 := Nat.div_eq_of_lt (by omega)
  have hsum : t+c3+t=p := by dsimp only [p]; omega
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [t,3,7,5] (C 3) 2
  have h4 : X 4=P4++[p,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [t,3,7,5] c3 2=X 4++[4] at he
    have hf : oddTail [t,3,7,5] c3 2=[p,6,14,10,4] := by
      simpa only [htmod3,htmod,htdiv3,Nat.add_zero,hsum] using
        existingTenCorridorOddThree t c3 (by omega) hc3
    rw [hf] at he
    have hh : (P4++[p,6,14,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro a ha
    apply hW.source_bounded 4 (by decide) a
    rw [h4]
    exact List.mem_append_left [p,6,14,10] ha)
  have hpmod : p%10=p := Nat.mod_eq_of_lt (by omega)
  have hpdiv : (p+c4)/10=0 := Nat.div_eq_of_lt (by omega)
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [6,14,10] p (C 4) 0 4 9
  have h5 : X 5=P5++[p+6,11,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [p,6,14,10] c4 0 4=X 5++[5] at he
    have hf : evenTail [p,6,14,10] c4 0 4=[p+6,11,6,5] := by
      simpa only [hpmod,hpdiv,Nat.add_zero] using
        existingTenCorridorEvenFour p 0 c4 (by omega) (by decide) hc4
    rw [hf] at he
    have hh : (P5++[p+6,11,6])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hs5 : wordAt 0 5++R 5=(P5++[p+6])++[11,6] := by
    simpa only [List.append_assoc,List.singleton_append] using h5
  have e5 := existingCorridorMiddleEdge k R hk h 5 (by decide)
  have e6 := existingCorridorMiddleEdge k R hk h 6 (by decide)
  have e7 := existingCorridorMiddleEdge k R hk h 7 (by decide)
  have e8 := existingCorridorMiddleEdge k R hk h 8 (by decide)
  have e9 := existingCorridorMiddleEdge k R hk h 9 (by decide)
  have e10 := existingCorridorMiddleEdge k R hk h 10 (by decide)
  have e11 := existingCorridorMiddleEdge k R hk h 11 (by decide)
  have e12 := existingCorridorMiddleEdge k R hk h 12 (by decide)
  obtain ⟨Q5,d,_,b,_,_,_,hq5,hopts,_,_,_,_,_,_⟩ :=
    EightBulkCorridorRefinement.first_crop_corridor_refined 0
      (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      (P5++[p+6]) hs5 e5 e6 e7 e8 e9 e10 e11 e12
  have hprefix : P5++[p+6]=Q5++[d] := by
    have he : (P5++[p+6])++[11,6]=(Q5++[d])++[11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using h5.symm.trans hq5
    exact List.append_cancel_right he
  have hpd : p+6=d := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hprefix
    simpa only [List.getLastD_concat] using hh
  have hd : d=11 ∧ exitCarry Q5 (lowInAt 0 5)=1 := by
    rcases hopts with h11|h16
    · exact ⟨h11.1,h11.2.1⟩
    · omega
  have hp5 : p=5 := by omega
  have hpref : P5=Q5 := by
    have he : P5++[11]=Q5++[11] := by
      simpa only [hp5,hd.1,Nat.reduceAdd] using hprefix
    exact List.append_cancel_right he
  have hc11 : c1=1 := by
    dsimp only [p,t] at hp5
    omega
  have hc31 : c3=1 := by
    dsimp only [p,t] at hp5
    omega
  refine ⟨P3,P5,hc11,?_,hc31,?_,?_⟩
  · simpa only [t,hc11,Nat.reduceAdd] using h3
  · simpa only [hp5,Nat.reduceAdd] using h5
  · rw [hpref]
    exact hd.2

theorem returning_full_ten_ten_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,10,9,0,1,10,4]) : a=8 ∨ a=17 := by
  have hr0 : word 0++R 0=(P++[a])++[10+0,9,0,1,10,4] := by
    simpa only [Nat.add_zero,List.append_assoc,List.singleton_append] using hroot
  obtain ⟨Q1,hQ1⟩ := EightBulkTenOpeningImages.returning_ten_first_single
    k R hk h (P++[a]) 0 (by decide) hr0
  obtain ⟨Q3,_,hcQ1,hQ3,hcQ3,_,_⟩ :=
    returning_phase_one_zero_corridor k R hk h Q1 hQ1
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[a,10,9,0,1,10,4] at hroot
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro b hb
    apply hW.source_bounded 0 (by decide) b
    rw [hroot]
    exact List.mem_append_left [a,10,9,0,1,10,4] hb)
  let s := (a+c0)/10+(a+1)%10
  have hs : s≤10 := by dsimp only [s]; omega
  have hr1 : word 0++R 0=P++[a,10+0,9,0,1,10,4] := by
    simpa only [Nat.add_zero] using hroot
  obtain ⟨V1,hV1⟩ := EightBulkTenOpeningImages.returning_ten_first_pair
    k R hk h P a 0 (by decide) hr1
  have h1 : X 1=V1++[s,0,10,1,2,5] := by
    simpa [s,c0,C] using hV1
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := exit_bound V1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro b hb
    apply hW.source_bounded 1 (by decide) b
    rw [h1]
    exact List.mem_append_left [s,0,10,1,2,5] hb)
  have hprefix1 : Q1=V1++[s] := by
    have hh : Q1++[0,10,1,2,5]=(V1++[s])++[0,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  have hcarry1 : (s+c1)/10=1 := by
    rw [hprefix1,exit_append] at hcQ1
    simpa only [exitCarry,c1,C] using hcQ1
  have hs9 : 9≤s := by omega
  have haOptions : a=8 ∨ a=17 ∨ a=18 := by
    dsimp only [s] at hs9
    by_cases hlow : a≤8
    · have hd : (a+c0)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases hnine : a=9
      · have hd : (a+c0)/10≤1 := by omega
        have hm : (a+1)%10=0 := by omega
        omega
      · have hd : (a+c0)/10=1 := by omega
        have hm : (a+1)%10=a-9 := by omega
        omega
  rcases haOptions with ha8|ha17|ha18
  · exact Or.inl ha8
  · exact Or.inr ha17
  · apply False.elim
    have hd0 : (a+c0)/10=1 := by omega
    have hs10 : s=10 := by
      dsimp only [s]
      rw [hd0,ha18] <;> rfl
    have h1' : X 1=V1++[10,0,10,1,2,5] := by
      simpa only [hs10] using h1
    have hd1 : (10+c1)/10=1 := by omega
    have hm1 : (10+c1)%10=c1 := by omega
    have hw1 := hW.window1
    rw [h1'] at hw1
    obtain ⟨V2,hV2⟩ := odd_window_split V1 [10,0,10,1,2,5] (C 1) 5
    have h2 : X 2=V2++[c1,2,0,3,4,10] := by
      have he := hV2.symm.trans hw1
      change V2++oddTail [10,0,10,1,2,5] c1 5=X 2++[10] at he
      have hf : oddTail [10,0,10,1,2,5] c1 5=[c1,2,0,3,4,10,10] := by
        simpa only [hd1,hm1,Nat.reduceMod,Nat.reduceAdd,Nat.add_zero] using
          existingTenRefinedOddOne 10 c1 (by omega)
      rw [hf] at he
      have hh : (V2++[c1,2,0,3,4,10])++[10]=X 2++[10] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let c2 := exitCarry V2 (C 2)
    have hc2 : c2≤1 := exit_bound V2 (C 2) (hW.low_binary 2 (by decide)) (by
      intro b hb
      apply hW.source_bounded 2 (by decide) b
      rw [h2]
      exact List.mem_append_left [c1,2,0,3,4,10] hb)
    have hm2 : c1%10=c1 := Nat.mod_eq_of_lt (by omega)
    have hd2 : (c1+c2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hw2 := hW.window2
    rw [h2] at hw2
    obtain ⟨V3,hV3⟩ := even_window_split V2 [2,0,3,4,10] c1 (C 2) 1 0 9
    have h3 : X 3=V3++[c1+2,2,3,7,5] := by
      have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
      change V3++evenTail [c1,2,0,3,4,10] c2 1 0=X 3++[2] at he
      have hf : evenTail [c1,2,0,3,4,10] c2 1 0=[c1+2,2,3,7,5,2] := by
        simpa only [hm2,hd2,Nat.reduceAdd,Nat.add_zero] using
          existingTenRefinedEvenTwo c1 1 c2 (by omega) (by decide) hc2
      rw [hf] at he
      have hh : (V3++[c1+2,2,3,7,5])++[2]=X 3++[2] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let c3 := exitCarry V3 (C 3)
    have hc3 : c3≤1 := exit_bound V3 (C 3) (hW.low_binary 3 (by decide)) (by
      intro b hb
      apply hW.source_bounded 3 (by decide) b
      rw [h3]
      exact List.mem_append_left [c1+2,2,3,7,5] hb)
    have hprefix3 : Q3=V3++[c1+2] := by
      have hh : Q3++[2,3,7,5]=(V3++[c1+2])++[2,3,7,5] := by
        simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
      exact List.append_cancel_right hh
    have hcfalse : (c1+2+c3)/10=1 := by
      rw [hprefix3,exit_append] at hcQ3
      simpa only [exitCarry,c3,C] using hcQ3
    have hd3 : (c1+2+c3)/10=0 := Nat.div_eq_of_lt (by omega)
    omega

theorem returning_full_not_ten_ten_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[10,9,0,1,10,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hPn : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    change (wordAt 0 0++R 0).length=(P++[10,9,0,1,10,4]).length at hl
    simp only [hz,List.length_append,EightBulkWidth.wordAt_length,
      List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨P0,a,hP⟩
  · exact False.elim (hPn hz)
  · rw [List.concat_eq_append] at hP
    have hs0 : X 0=P0++[a,10,9,0,1,10,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have haopts :=
      returning_full_ten_ten_predecessors
        k R hk h P0 a hs0
    have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hs0]; simp)
    let c0 := exitCarry P0 (C 0)
    have hc0 : c0≤1 := exit_bound P0 (C 0) (hW.low_binary 0 (by decide)) (by
      intro b hb
      apply hW.source_bounded 0 (by decide) b
      rw [hs0]
      exact List.mem_append_left [a,10,9,0,1,10,4] hb)
    have hs : (a+c0)/10+(a+1)%10=9 := by
      rcases haopts with ha8|ha17
      · have hd : (a+c0)/10=0 := Nat.div_eq_of_lt (by omega)
        rw [hd,ha8] <;> rfl
      · have hd : (a+c0)/10=1 := by omega
        rw [hd,ha17] <;> rfl
    have hr1 : word 0++R 0=P0++[a,10+0,9,0,1,10,4] := by
      simpa only [Nat.add_zero] using hs0
    obtain ⟨P1,hP1⟩ := EightBulkTenOpeningImages.returning_ten_first_pair
      k R hk h P0 a 0 (by decide) hr1
    have hs1 : X 1=P1++[9,0,10,1,2,5] := by
      change X 1=P1++[0+(a+c0)/10+(a+1)%10,0,10,1,2,5] at hP1
      simpa only [Nat.zero_add,hs] using hP1
    have hroot1 : word 1++R 1=(P1++[9])++[0,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hs1
    obtain ⟨_,_,hcQ1,_,_,_,_⟩ :=
      returning_phase_one_zero_corridor k R hk h (P1++[9]) hroot1
    let c1 := exitCarry P1 (C 1)
    have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
      intro b hb
      apply hW.source_bounded 1 (by decide) b
      rw [hs1]
      exact List.mem_append_left [9,0,10,1,2,5] hb)
    have hcarry : (9+c1)/10=1 := by
      rw [exit_append] at hcQ1
      simpa only [exitCarry,c1,C] using hcQ1
    have hc11 : c1=1 := by omega
    have hw1 := hW.window1
    rw [hs1] at hw1
    obtain ⟨P2,hP2⟩ := odd_window_split P1 [9,0,10,1,2,5] (C 1) 5
    have hs2 : X 2=P2++[9,2,0,3,4,10] := by
      have he := hP2.symm.trans hw1
      change P2++oddTail [9,0,10,1,2,5] c1 5=X 2++[10] at he
      rw [hc11] at he
      have hf : oddTail [9,0,10,1,2,5] 1 5=[9,2,0,3,4,10,10] := rfl
      rw [hf] at he
      have hh : (P2++[9,2,0,3,4,10])++[10]=X 2++[10] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    apply EightBulkTenPhaseTwo.phase_two_nine_two_suffix_impossible 0 R P2 hs2
    intro t _ht0 ht1
    have hcut : rightFrameAtCut 0 t=rightFrameAt t := by
      simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
        using right_frame_time 0 t
    have hword : ∀ u, wordAt 0 u=word u := by
      intro u
      simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
        using wordAt_time 0 u
    simpa only [hcut,hword] using
      (existingCorridorMiddleEdge k R hk h t (by omega))


/-- The full bulk stays inside the arbitrary prefix of the free-cap form. -/
theorem returning_cap_not_ten_ten_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[10,9,0,1,10,4]) : False := by
  apply returning_full_not_ten_ten_tail k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

#print axioms returning_phase_one_zero_corridor
#print axioms returning_full_ten_ten_predecessors
#print axioms returning_full_not_ten_ten_tail
#print axioms returning_cap_not_ten_ten_tail
end NeutralNineCap.EightBulkTenTenTail
