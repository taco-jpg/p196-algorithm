import P196.NeutralNineCap.EightBulkDoubleElevenCorridor
import P196.NeutralNineCap.EightBulkCorrelatedPredecessors

/-! A correlated predecessor restriction for the actual root13 branch.
Every compared prefix belongs to its own complete accepted row.
Only existing suffix identities and the longer crop law are used. -/
namespace NeutralNineCap.EightBulkThirteenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private theorem seven_eight_options (d c e : Nat)
    (hd : d=7 ∨ d=8) (hc : c≤1) (he : e≤1)
    (h : (2*d+c)%10+6+(2*d+c+e)/10=11 ∨
         (2*d+c)%10+6+(2*d+c+e)/10=16) : d=7 ∧ c=0 := by
  have hm : (2*d+c)%10=2*d+c-10 := by omega
  have hq : (2*d+c+e)/10=1 := by omega
  omega

private theorem phase_three_seven_eight (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (d : Nat) (hd : d=7 ∨ d=8)
    (hsource : word 3++R 3=P++[d,3,7,5]) :
    d=7 ∧ exitCarry P 0=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 3=P++[d,3,7,5] at hsource
  let c := exitCarry P (C 3)
  have hc : c≤1 := exit_bound P (C 3) (hW.low_binary 3 (by decide)) (by
    intro a ha
    apply hW.source_bounded 3 (by decide) a
    rw [hsource]
    exact List.mem_append_left [d,3,7,5] ha)
  have hm : d%10=d := Nat.mod_eq_of_lt (by omega)
  have hm' : (d+c)%10=d+c := Nat.mod_eq_of_lt (by omega)
  have hq : (d+c)/10=0 := Nat.div_eq_of_lt (by omega)
  let w := 2*d+c
  have hw : w≤18 := by dsimp only [w]; omega
  have hsum : d+c+d=w := by dsimp only [w]; omega
  have hw3 := hW.window3
  rw [hsource] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P [d,3,7,5] (C 3) 2
  have h4 : X 4=P4++[w,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [d,3,7,5] c 2=X 4++[4] at he
    have hf : oddTail [d,3,7,5] c 2=[w,6,14,10,4] := by
      simpa only [hm,hm',hq,hsum,Nat.add_zero] using
        existingCorrelatedOddThree d c (by omega) hc
    rw [hf] at he
    have hh : (P4++[w,6,14,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let e := exitCarry P4 (C 4)
  have he : e≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro a ha
    apply hW.source_bounded 4 (by decide) a
    rw [h4]
    exact List.mem_append_left [w,6,14,10] ha)
  let L := w%10+6+(w+e)/10
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [6,14,10] w (C 4) 0 4 9
  have h5 : X 5=P5++[L,11,6] := by
    have hh := hP5.symm.trans hw4
    change P5++evenTail [w,6,14,10] e 0 4=X 5++[5] at hh
    have hf := existingCorrelatedEvenFour w 0 e hw (by decide) he
    simp only [Nat.add_zero] at hf
    rw [hf] at hh
    have hcat : (P5++[L,11,6])++[5]=X 5++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hcat).symm
  have hs5 : wordAt 0 5++R 5=(P5++[L])++[11,6] := by
    simpa only [List.append_assoc,List.singleton_append] using h5
  obtain ⟨Q5,b,_,_,_,_,_,hb,hbo,_,_,_,_,_,_⟩ :=
    EightBulkCorridorRefinement.first_crop_corridor_refined 0
      (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      (P5++[L]) hs5
      (existingCorridorMiddleEdge k R hk h 5 (by decide))
      (existingCorridorMiddleEdge k R hk h 6 (by decide))
      (existingCorridorMiddleEdge k R hk h 7 (by decide))
      (existingCorridorMiddleEdge k R hk h 8 (by decide))
      (existingCorridorMiddleEdge k R hk h 9 (by decide))
      (existingCorridorMiddleEdge k R hk h 10 (by decide))
      (existingCorridorMiddleEdge k R hk h 11 (by decide))
      (existingCorridorMiddleEdge k R hk h 12 (by decide))
  have hLb : L=b := by
    have ht : (P5++[L])++[11,6]=(Q5++[b])++[11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using h5.symm.trans hb
    simpa only [List.getLastD_concat] using
      congrArg (fun A : List Nat => A.getLastD 0) (List.append_cancel_right ht)
  have hopts : L=11 ∨ L=16 := by
    rcases hbo with h11|h16
    · exact Or.inl (hLb.trans h11.1)
    · exact Or.inr (hLb.trans h16.1)
  exact seven_eight_options d c e hd hc he hopts

private theorem phase_one_three (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (hsource : word 1++R 1=P1++[3,10,1,2,5]) :
    exitCarry P1 0=0 ∧
      ∃ P3, word 3++R 3=P3++[7,3,7,5] ∧ exitCarry P3 0=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 1=P1++[3,10,1,2,5] at hsource
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro a ha
    apply hW.source_bounded 1 (by decide) a
    rw [hsource]
    exact List.mem_append_left [3,10,1,2,5] ha)
  let v := 7+c1
  have hv8 : v≤8 := by dsimp only [v]; omega
  have hw1 := hW.window1
  rw [hsource] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [3,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[v,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [3,10,1,2,5] c1 5=X 2++[10] at he
    have hv : 2*3+c1+1=v := by dsimp only [v]; omega
    rw [existingCorrelatedOddOne 3 c1 (by decide) hc1,hv] at he
    have hh : (P2++[v,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro a ha
    apply hW.source_bounded 2 (by decide) a
    rw [h2]
    exact List.mem_append_left [v,0,3,4,10] ha)
  have hm : v%10=v := Nat.mod_eq_of_lt (by omega)
  have hq : (v+c2)/10=0 := Nat.div_eq_of_lt (by omega)
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [0,3,4,10] v (C 2) 1 0 9
  have h3 : X 3=P3++[v,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [v,0,3,4,10] c2 1 0=X 3++[2] at he
    have hf := existingCorrelatedEvenTwo v c2 (by omega) hc2
    simp only [hm,hq,Nat.add_zero] at hf
    rw [hf] at he
    have hh : (P3++[v,3,7,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  obtain ⟨hv7,hc3⟩ := phase_three_seven_eight k R hk h P3 v (by
    dsimp only [v]
    omega) h3
  have hc10 : c1=0 := by dsimp only [v] at hv7; omega
  exact ⟨hc10,P3,by simpa only [hv7] using h3,hc3⟩

macro "existingThirteenOddPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorrelatedPredecessors
    `NeutralNineCap.EightBulkCorrelatedPredecessors.odd_one_pair))

private theorem even_two_pair (t c : Nat) (ht : t≤18) (hc : c≤1) :
    evenTail [t,7,0,3,4,10] c 1 0=
      [7+(t+c)/10+t%10,7,3,7,5,2] := by
  have hq : (t+c)/10≤1 := by omega
  have hm : (7+(t+c)/10)%10=7+(t+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (7+(t+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem odd_three_pair (L c : Nat) (hsmall : L+c<10) :
    oddTail [L,7,3,7,5] c 2=[2*L+c,14,6,14,10,4] := by
  have hm : (L+c)%10=L+c := Nat.mod_eq_of_lt hsmall
  have hd : (L+c)/10=0 := Nat.div_eq_of_lt hsmall
  have hm0 : L%10=L := Nat.mod_eq_of_lt (by omega)
  have ha : L+c+L=2*L+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hm0,ha]

private theorem even_four_pair (A c : Nat) (hA0 : 10≤A) (hA1 : A≤18) (hc : c≤1) :
    evenTail [A,14,6,14,10] c 0 4=[A-4,11,11,6,5] := by
  have hq : (A+c)/10=1 := by omega
  have hm : (A+1)%10=A-9 := by omega
  have ha : 5+(A-9)=A-4 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,ha]

private theorem prefix_shape (s t L A c1 c2 c3 : Nat)
    (hs : 3≤s) (hc1 : c1≤1) (hc2 : c2≤1) (_hc3 : c3≤1)
    (ht : t=2*s+c1) (ht18 : t≤18)
    (hL : L=7+(t+c2)/10+t%10) (hsmall : L+c3≤9)
    (hA : A=2*L+c3) : s=5 ∧ L=8+c1 ∧ 16≤A := by
  have ht6 : 6≤t := by omega
  have ht10 : 10≤t := by
    by_cases hh : t<10
    · have hm : t%10=t := Nat.mod_eq_of_lt hh
      omega
    · omega
  have hm : t%10=t-10 := by omega
  have hq : (t+c2)/10=1 := by omega
  omega

private theorem root_options (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h : 3+(a+c)/10+(a+1)%10=5) : a=1 ∨ a=10 := by
  by_cases ha9 : a=9
  · have hm : (a+1)%10=0 := by omega
    have hq : (a+c)/10≤1 := by omega
    omega
  · by_cases hal : a<9
    · have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
      have hq : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · have hm : (a+1)%10=a-9 := by omega
      have hq : (a+c)/10=1 := by omega
      exact Or.inr (by omega)

private theorem select_twelve (A c : Nat) (hlo : 16≤A) (hhi : A≤18)
    (h : (A-4=11 ∧ c=0) ∨ (A-4=11 ∧ c=1) ∨
      (A-4=12 ∧ c=0) ∨ (A-4=15 ∧ c=1) ∨
      (A-4=16 ∧ c=0) ∨ (A-4=16 ∧ c=1)) : A=16 ∧ c=0 := by
  rcases h with h|h|h|h|h|h <;> omega

/-- The root13 branch fixes three actual prefixes and their correlated exits. -/
theorem returning_full_thirteen_correlated (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,13,9,0,1,1,4]) :
    (a=1 ∨ a=10) ∧
      ∃ P1 P3 P5,
        word 1++R 1=P1++[5,3,10,1,2,5] ∧ exitCarry P1 0=0 ∧
        word 3++R 3=P3++[8,7,3,7,5] ∧ exitCarry P3 0=0 ∧
        word 5++R 5=P5++[12,11,11,6] ∧ exitCarry P5 0=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hr : word 0++R 0=(P++[a])++[10+3,9,0,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append,Nat.reduceAdd] using hroot
  obtain ⟨Q1,hQ1⟩ := existingCorrelatedFirstPrefix k R hk h (P++[a]) 3 (by decide) hr
  obtain ⟨hcQ1,Q3,hQ3,hcQ3⟩ := phase_one_three k R hk h Q1 hQ1
  change X 0=P++[a,13,9,0,1,1,4] at hroot
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro z hz
    apply hW.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left [a,13,9,0,1,1,4] hz)
  let s := 3+(a+c0)/10+(a+1)%10
  have hs3 : 3≤s := by dsimp only [s]; omega
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [13,9,0,1,1,4] a (C 0) 1 0 9
  have h1 : X 1=P1++[s,3,10,1,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [a,13,9,0,1,1,4] c0 1 0=X 1++[5] at he
    have hf := existingCorrelatedFirstPair a 3 c0 ha (by decide) hc0
    rw [hf] at he
    have hh : (P1++[s,3,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro z hz
    apply hW.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left [s,3,10,1,2,5] hz)
  have hpref1 : Q1=P1++[s] := by
    have he : Q1++[3,10,1,2,5]=(P1++[s])++[3,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right he
  have hq1 : (s+c1)/10=0 := by
    rw [hpref1,exit_append] at hcQ1
    simpa only [exitCarry,c1,C] using hcQ1
  have hsc : s+c1<10 := by omega
  have hm : s%10=s := Nat.mod_eq_of_lt (by omega)
  have hm' : (s+c1)%10=s+c1 := Nat.mod_eq_of_lt hsc
  let t := 2*s+c1
  have hsum : s+c1+s=t := by dsimp only [t]; omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [s,3,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[t,7,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [s,3,10,1,2,5] c1 5=X 2++[10] at he
    have hf := existingThirteenOddPair s 3 c1 (by decide) (by omega)
    simp only [hq1,hm,hm',hsum,Nat.reduceMul,Nat.add_zero,Nat.reduceAdd] at hf
    rw [hf] at he
    have hh : (P2++[t,7,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro z hz
    apply hW.source_bounded 2 (by decide) z
    rw [h2]
    exact List.mem_append_left [t,7,0,3,4,10] hz)
  have ht18 : t≤18 := hW.source_bounded 2 (by decide) t (by rw [h2]; simp)
  let L := 7+(t+c2)/10+t%10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [7,0,3,4,10] t (C 2) 1 0 9
  have h3 : X 3=P3++[L,7,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [t,7,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [even_two_pair t c2 ht18 hc2] at he
    have hh : (P3++[L,7,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro z hz
    apply hW.source_bounded 3 (by decide) z
    rw [h3]
    exact List.mem_append_left [L,7,3,7,5] hz)
  have hpref3 : Q3=P3++[L] := by
    have he : Q3++[7,3,7,5]=(P3++[L])++[7,3,7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right he
  have hq3 : (L+c3)/10=0 := by
    rw [hpref3,exit_append] at hcQ3
    simpa only [exitCarry,c3,C] using hcQ3
  have hsmall : L+c3≤9 := by omega
  let A := 2*L+c3
  have hshape := prefix_shape s t L A c1 c2 c3 hs3 hc1 hc2 hc3 rfl ht18 rfl hsmall rfl
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [L,7,3,7,5] (C 3) 2
  have h4 : X 4=P4++[A,14,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [L,7,3,7,5] c3 2=X 4++[4] at he
    rw [odd_three_pair L c3 (by omega)] at he
    have hh : (P4++[A,14,6,14,10])++[4]=X 4++[4] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hA18 : A≤18 := hW.source_bounded 4 (by decide) A (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro z hz
    apply hW.source_bounded 4 (by decide) z
    rw [h4]
    exact List.mem_append_left [A,14,6,14,10] hz)
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [14,6,14,10] A (C 4) 0 4 9
  have h5 : X 5=P5++[A-4,11,11,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [A,14,6,14,10] c4 0 4=X 5++[5] at he
    rw [even_four_pair A c4 (by omega) hA18 hc4] at he
    have hh : (P5++[A-4,11,11,6])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hpairs := EightBulkDoubleElevenCorridor.phase_five_double_eleven_options
    0 R P5 (A-4) h5 (fun t _htlo hthi => by
      have hcut : rightFrameAtCut 0 t=rightFrameAt t := by
        simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
          using right_frame_time 0 t
      have hword : ∀ u, wordAt 0 u=word u := by
        intro u
        simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
          using wordAt_time 0 u
      simpa only [hcut,hword] using
        (existingCorridorMiddleEdge k R hk h t (by omega)))
  have hsel := select_twelve A (exitCarry P5 (lowInAt 0 5)) hshape.2.2 hA18 hpairs
  have hprefixes : c1=0 ∧ L=8 ∧ c3=0 := by
    have hL := hshape.2.1
    have hA : 2*L+c3=16 := hsel.1
    omega
  refine ⟨root_options a c0 ha hc0 hshape.1,P1,P3,P5,?_,hprefixes.1,
    ?_,hprefixes.2.2,?_,hsel.2⟩
  · simpa only [hshape.1] using h1
  · simpa only [hprefixes.2.1] using h3
  · simpa only [hsel.1,Nat.reduceSub] using h5

/-- The immediate root predecessor and the phase5 suffix projection. -/
theorem returning_full_thirteen_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,13,9,0,1,1,4]) :
    (a=1 ∨ a=10) ∧
      ∃ P5, word 5++R 5=P5++[12,11,11,6] ∧ exitCarry P5 0=0 := by
  obtain ⟨ha,_,_,P5,_,_,_,_,h5,hc5⟩ :=
    returning_full_thirteen_correlated k R hk h P a hroot
  exact ⟨ha,P5,h5,hc5⟩

/-- Free-cap form, with the complete original bulk collar retained. -/
theorem returning_cap_thirteen_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : R 0=P++[a,13,9,0,1,1,4]) :
    (a=1 ∨ a=10) ∧
      ∃ P5, word 5++R 5=P5++[12,11,11,6] ∧ exitCarry P5 0=0 := by
  apply returning_full_thirteen_corridor k R hk h (word 0++P) a
  simp only [hroot,List.append_assoc]

#print axioms returning_full_thirteen_correlated
#print axioms returning_full_thirteen_corridor
#print axioms returning_cap_thirteen_corridor
end NeutralNineCap.EightBulkThirteenPredecessors
