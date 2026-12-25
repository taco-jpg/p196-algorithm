import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThirteenPredecessors

/-! A correlated predecessor restriction for the actual root17 branch.
Every compared prefix belongs to its own complete accepted row.
Only existing suffix identities and the longer crop law are used. -/
namespace NeutralNineCap.EightBulkSeventeenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private theorem six_seven_options (d c e : Nat)
    (hd : d=6 ∨ d=7) (hc : c≤1) (he : e≤1)
    (h : (2*d+c)%10+6+(2*d+c+e)/10=11 ∨
         (2*d+c)%10+6+(2*d+c+e)/10=16) : d=7 ∧ c=0 := by
  have hm : (2*d+c)%10=2*d+c-10 := by omega
  have hq : (2*d+c+e)/10=1 := by omega
  omega

private theorem phase_three_six_seven (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (d : Nat) (hd : d=6 ∨ d=7)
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
  exact six_seven_options d c e hd hc he hopts

private theorem phase_one_seven (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (hsource : word 1++R 1=P1++[7,10,1,2,5]) :
    exitCarry P1 0=1 ∧
      ∃ P3, word 3++R 3=P3++[7,3,7,5] ∧ exitCarry P3 0=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 1=P1++[7,10,1,2,5] at hsource
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro a ha
    apply hW.source_bounded 1 (by decide) a
    rw [hsource]
    exact List.mem_append_left [7,10,1,2,5] ha)
  let v := 15+c1
  have hv16 : v≤16 := by dsimp only [v]; omega
  have hw1 := hW.window1
  rw [hsource] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [7,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[v,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [7,10,1,2,5] c1 5=X 2++[10] at he
    have hv : 2*7+c1+1=v := by dsimp only [v]; omega
    rw [existingCorrelatedOddOne 7 c1 (by decide) hc1,hv] at he
    have hh : (P2++[v,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro a ha
    apply hW.source_bounded 2 (by decide) a
    rw [h2]
    exact List.mem_append_left [v,0,3,4,10] ha)
  have hm : v%10=5+c1 := by dsimp only [v]; omega
  have hq : (v+c2)/10=1 := by dsimp only [v]; omega
  let d := 6+c1
  have hadd : (5+c1)+1=d := by dsimp only [d]; omega
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [0,3,4,10] v (C 2) 1 0 9
  have h3 : X 3=P3++[d,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [v,0,3,4,10] c2 1 0=X 3++[2] at he
    have hf := existingCorrelatedEvenTwo v c2 (by omega) hc2
    simp only [hm,hq,hadd] at hf
    rw [hf] at he
    have hh : (P3++[d,3,7,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  obtain ⟨hd7,hc3⟩ := phase_three_six_seven k R hk h P3 d (by
    dsimp only [d]
    omega) h3
  have hc11 : c1=1 := by dsimp only [d] at hd7; omega
  exact ⟨hc11,P3,by simpa only [hd7] using h3,hc3⟩

macro "existingSeventeenOddThreePair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenPredecessors.odd_three_pair))
macro "existingSeventeenEvenFourPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenPredecessors.even_four_pair))

private theorem even_two_pair (t c : Nat) (ht : t≤18) (hc : c≤1) :
    evenTail [t,16,0,3,4,10] c 1 0=
      [6+(t+c)/10+(t+1)%10,7,3,7,5,2] := by
  have hq : (t+c)/10≤1 := by omega
  have hm : (16+(t+c)/10)%10=6+(t+c)/10 := by omega
  have hd : (16+(t+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem image_options (L A c3 c5 : Nat)
    (hL : 6≤L) (hc3 : c3≤1) (_hsmall : L+c3≤9)
    (hA : A=2*L+c3) (hA18 : A≤18)
    (h : (A-4=11 ∧ c5=0) ∨ (A-4=11 ∧ c5=1) ∨
      (A-4=12 ∧ c5=0) ∨ (A-4=15 ∧ c5=1) ∨
      (A-4=16 ∧ c5=0) ∨ (A-4=16 ∧ c5=1)) :
    (L=7 ∧ c3=1 ∧ A=15) ∨ (L=8 ∧ c3=0 ∧ A=16 ∧ c5=0) := by
  rcases h with h|h|h|h|h|h <;> omega

private theorem middle_inverse (t c L : Nat) (ht : t≤18) (hc : c≤1)
    (hL : L=6+(t+c)/10+(t+1)%10) (hoptions : L=7 ∨ L=8) :
    t=0 ∨ t=1 ∨ t=9 ∨ t=10 := by
  by_cases ht9 : t=9
  · exact Or.inr (Or.inr (Or.inl ht9))
  · by_cases hsmall : t<9
    · have hq : (t+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
      omega
    · have hq : (t+c)/10=1 := by omega
      have hm : (t+1)%10=t-9 := by omega
      omega

/-- The s=9 boundary also gives t=9 and is retained separately. -/
private theorem source_inverse (s t c : Nat)
    (_hs : 7≤s) (hs18 : s≤18) (hc : c≤1)
    (hq : (s+c)/10=1) (ht : t=(s+c)%10+s%10)
    (hopts : t=0 ∨ t=1 ∨ t=9 ∨ t=10) :
    (s=9 ∨ s=10 ∨ s=14 ∨ s=15) ∧ (s=15 → c=0 ∧ t=10) := by
  by_cases hs9 : s=9
  · exact ⟨Or.inl hs9,by intro hh; omega⟩
  · have hs10 : 10≤s := by omega
    have hm : s%10=s-10 := by omega
    have hm' : (s+c)%10=s+c-10 := by omega
    rw [hm,hm'] at ht
    omega

private theorem root_options (a c s : Nat) (ha : a≤18) (hc : c≤1)
    (hs : s=7+(a+c)/10+(a+1)%10) (hopts : s=9 ∨ s=10 ∨ s=14 ∨ s=15) :
    a∈[1,2,6,7,10,11,15,16] := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  by_cases ha9 : a=9
  · have hm : (a+1)%10=0 := by omega
    have hq : (a+c)/10≤1 := by omega
    omega
  · by_cases hal : a<9
    · have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
      have hq : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
    · have hm : (a+1)%10=a-9 := by omega
      have hq : (a+c)/10=1 := by omega
      omega

/-- The root17 branch has eight possible immediate predecessors.
Its charge-compatible predecessor16 fixes three same-row carry pairs. -/
theorem returning_full_seventeen_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,17,9,0,1,1,4]) :
    a∈[1,2,6,7,10,11,15,16] ∧
      (a=16 → ∃ P1 P3 P5,
        word 1++R 1=P1++[15,7,10,1,2,5] ∧ exitCarry P1 0=0 ∧
        word 3++R 3=P3++[8,7,3,7,5] ∧ exitCarry P3 0=0 ∧
        word 5++R 5=P5++[12,11,11,6] ∧ exitCarry P5 0=0) := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hr : word 0++R 0=(P++[a])++[10+7,9,0,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append,Nat.reduceAdd] using hroot
  obtain ⟨Q1,hQ1⟩ := existingCorrelatedFirstPrefix k R hk h (P++[a]) 7 (by decide) hr
  obtain ⟨hcQ1,Q3,hQ3,hcQ3⟩ := phase_one_seven k R hk h Q1 hQ1
  change X 0=P++[a,17,9,0,1,1,4] at hroot
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro z hz
    apply hW.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left [a,17,9,0,1,1,4] hz)
  let s := 7+(a+c0)/10+(a+1)%10
  have hs7 : 7≤s := by dsimp only [s]; omega
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [17,9,0,1,1,4] a (C 0) 1 0 9
  have h1 : X 1=P1++[s,7,10,1,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [a,17,9,0,1,1,4] c0 1 0=X 1++[5] at he
    have hf := existingCorrelatedFirstPair a 7 c0 ha (by decide) hc0
    rw [hf] at he
    have hh : (P1++[s,7,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hs18 : s≤18 := hW.source_bounded 1 (by decide) s (by rw [h1]; simp)
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro z hz
    apply hW.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left [s,7,10,1,2,5] hz)
  have hpref1 : Q1=P1++[s] := by
    have he : Q1++[7,10,1,2,5]=(P1++[s])++[7,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right he
  have hq1 : (s+c1)/10=1 := by
    rw [hpref1,exit_append] at hcQ1
    simpa only [exitCarry,c1,C] using hcQ1
  let t := (s+c1)%10+s%10
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [s,7,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[t,16,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [s,7,10,1,2,5] c1 5=X 2++[10] at he
    have hf := existingThirteenOddPair s 7 c1 (by decide) (by omega)
    simp only [hq1,Nat.reduceMul,Nat.reduceAdd] at hf
    rw [hf] at he
    have hh : (P2++[t,16,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [t,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro z hz
    apply hW.source_bounded 2 (by decide) z
    rw [h2]
    exact List.mem_append_left [t,16,0,3,4,10] hz)
  have ht18 : t≤18 := hW.source_bounded 2 (by decide) t (by rw [h2]; simp)
  let L := 6+(t+c2)/10+(t+1)%10
  have hL6 : 6≤L := by dsimp only [L]; omega
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [16,0,3,4,10] t (C 2) 1 0 9
  have h3 : X 3=P3++[L,7,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [t,16,0,3,4,10] c2 1 0=X 3++[2] at he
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
  have hA12 : 12≤A := by dsimp only [A]; omega
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [L,7,3,7,5] (C 3) 2
  have h4 : X 4=P4++[A,14,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [L,7,3,7,5] c3 2=X 4++[4] at he
    rw [existingSeventeenOddThreePair L c3 (by omega)] at he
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
    rw [existingSeventeenEvenFourPair A c4 (by omega) hA18 hc4] at he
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
  have himages := image_options L A c3 (exitCarry P5 (lowInAt 0 5))
    hL6 hc3 hsmall rfl hA18 hpairs
  have hLopts : L=7 ∨ L=8 := by
    rcases himages with h7|h8
    · exact Or.inl h7.1
    · exact Or.inr h8.1
  have htopts := middle_inverse t c2 L ht18 hc2 rfl hLopts
  have hsopts := source_inverse s t c1 hs7 hs18 hc1 hq1 rfl htopts
  refine ⟨root_options a c0 s ha hc0 rfl hsopts.1,?_⟩
  intro ha16
  have hs15 : s=15 := by
    have hq : (a+c0)/10=1 := by omega
    have hm : (a+1)%10=7 := by omega
    dsimp only [s]
    omega
  obtain ⟨hc10,ht10⟩ := hsopts.2 hs15
  have hL8 : L=8 := by
    have hq : (t+c2)/10=1 := by omega
    have hm : (t+1)%10=1 := by omega
    dsimp only [L]
    omega
  have hselected : c3=0 ∧ A=16 ∧ exitCarry P5 (lowInAt 0 5)=0 := by
    rcases himages with h7|h8
    · omega
    · exact h8.2
  refine ⟨P1,P3,P5,?_,hc10,?_,hselected.1,?_,hselected.2.2⟩
  · simpa only [hs15] using h1
  · simpa only [hL8] using h3
  · simpa only [hselected.2.1,Nat.reduceSub] using h5

/-- Free-cap form, with the complete original collar retained. -/
theorem returning_cap_seventeen_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hroot : R 0=P++[a,17,9,0,1,1,4]) :
    a∈[1,2,6,7,10,11,15,16] ∧
      (a=16 → ∃ P1 P3 P5,
        word 1++R 1=P1++[15,7,10,1,2,5] ∧ exitCarry P1 0=0 ∧
        word 3++R 3=P3++[8,7,3,7,5] ∧ exitCarry P3 0=0 ∧
        word 5++R 5=P5++[12,11,11,6] ∧ exitCarry P5 0=0) := by
  apply returning_full_seventeen_corridor k R hk h (word 0++P) a
  simp only [hroot,List.append_assoc]

#print axioms returning_full_seventeen_corridor
#print axioms returning_cap_seventeen_corridor
end NeutralNineCap.EightBulkSeventeenPredecessors
