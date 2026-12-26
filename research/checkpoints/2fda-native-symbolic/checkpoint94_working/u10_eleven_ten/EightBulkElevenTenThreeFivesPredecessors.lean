import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThreeSixOpeningPrefix
import P196.NeutralNineCap.EightBulkOddTenThreeFivesClosing

/-! The original phase1 suffix [3,6,10,10,6,5] fixes two later
same-prefix carries. Extending it by its genuine preceding coefficient
leaves only 4/carry0 or 8/carry1, with a phase3 coefficient14/reset0.
The original w11 root therefore has preceding coefficient2 or6. -/
namespace NeutralNineCap.EightBulkElevenTenThreeFivesPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFirstCropFivePrefixAlphabet
open NeutralNineCap.EightBulkFirstCropTenFourPrefix
open NeutralNineCap.EightBulkThreeSixOpeningPrefix
open NeutralNineCap.EightBulkOddTenThreeFivesClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingThreeSixLowSelection" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_selection))

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem middle_four (a c : Nat) (h : TwoCellOptions 4 a c) :
    MiddleOptions a c := by
  rcases h with ⟨h2,_⟩|⟨_,hm⟩|⟨h6,_⟩
  · exact False.elim ((by decide : (4 : Nat) ≠ 2) h2)
  · exact hm
  · exact False.elim ((by decide : (4 : Nat) ≠ 6) h6)

private theorem middle_lower (a c : Nat) (h : MiddleOptions a c) : 10≤a := by
  rcases h with h10|⟨h11,_⟩|⟨h12,_⟩|h13 <;> omega

private theorem image1 :
    oddTail [3,6,10,10,6,5] 0 5=[6,13,1,1,13,10,10] := by rfl

private theorem image2 (c : Nat) (hc : c≤1) :
    evenTail [6,13,1,1,13,10] c 1 0=[10,5,2,5,5,2] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image3 (c : Nat) (hc : c≤1) :
    oddTail [10,5,2,5,5] c 2=[c,11,4,10,10,4] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image4 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [c,11,4,10,10] d 0 4=[2+c,6,5,2,5] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem image5 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    oddTail [2+c,6,5,2] d 5=[4+2*c+d,12,10,4,10] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem image6 (c d e : Nat) (hc : c≤1) (hd : d≤1) (he : e≤1) :
    evenTail [4+2*c+d,12,10,4] e 1 0=[7+2*c+d,4,5,5] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;>
    rcases bit_options e he with rfl|rfl <;> rfl

private theorem binary_maximum (c d : Nat) (hc : c≤1) (hd : d≤1)
    (h : 10≤7+2*c+d) : c=1 ∧ d=1 := by omega

private theorem profile_select (c3 c5 c7 : Nat)
    (h3 : c3≤1) (h5 : c5≤1)
    (h : TwoCellOptions 4 (7+2*c3+c5) c7) :
    c3=1 ∧ c5=1 :=
  binary_maximum c3 c5 h3 h5
    (middle_lower _ c7 (middle_four _ c7 h))

private theorem phase_one_carry_zero_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (h1 : word 1++R 1=P1++[3,6,10,10,6,5])
    (hcarry : exitCarry P1 0=0) :
    ∃ Q3 Q5 : List Nat,
      word 3++R 3=Q3++[10,5,2,5,5] ∧ exitCarry Q3 0=1 ∧
      word 5++R 5=Q5++[3,6,5,2] ∧ exitCarry Q5 0=1 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 1=P1++[3,6,10,10,6,5] at h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [3,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[6,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [3,6,10,10,6,5] (exitCarry P1 0) 5=X 2++[10] at he
    rw [hcarry,image1] at he
    have hh : (P2++[6,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [13,1,1,13,10] 6 (C 2) 1 0 9
  have h3 : X 3=P3++[10,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [6,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [image2 c2 hc2] at he
    have hh : (P3++[10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [10,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[c3,11,4,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [10,5,2,5,5] c3 2=X 4++[4] at he
    rw [image3 c3 hc3] at he
    have hh : (P4++[c3,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C _ hW 4 (by decide) P4 _ h4
  obtain ⟨P5,hw4⟩ := even_window_split P4 [11,4,10,10] c3 (C 4) 0 4 9
  have h5 : X 5=P5++[2+c3,6,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [c3,11,4,10,10] c4 0 4=X 5++[5] at he
    rw [image4 c3 c4 hc3 hc4] at he
    have hh : (P5++[2+c3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C _ hW 5 (by decide) P5 _ h5
  let F := 4+2*c3+c5
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [2+c3,6,5,2] (C 5) 5
  have h6 : X 6=P6++[F,12,10,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [2+c3,6,5,2] c5 5=X 6++[10] at he
    rw [image5 c3 c5 hc3 hc5] at he
    have hh : (P6++[F,12,10,4])++[10]=X 6++[10] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C _ hW 6 (by decide) P6 _ h6
  let G := 7+2*c3+c5
  obtain ⟨P7,hw6⟩ := even_window_split P6 [12,10,4] F (C 6) 1 0 9
  have h7 : X 7=P7++[G,4,5] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [4+2*c3+c5,12,10,4] c6 1 0=X 7++[5] at he
    rw [image6 c3 c5 c6 hc3 hc5 hc6] at he
    have hh : (P7++[G,4,5])++[5]=X 7++[5] := by
      simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsteps (t : Nat) (ht : t<19) :
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using existingCorridorMiddleEdge k R hk h t ht
  have h7cut : wordAt 0 7++R 7=P7++[G,4,5] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h7
  let c7 := exitCarry P7 (lowInAt 0 7)
  have hopts : TwoCellOptions 4 G c7 :=
    phase7_five_prefix_options 0
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
      P7 G 4 h7cut
      (hsteps 7 (by decide)) (hsteps 8 (by decide)) (hsteps 9 (by decide))
      (hsteps 10 (by decide)) (hsteps 11 (by decide)) (hsteps 12 (by decide))
      (hsteps 13 (by decide)) (hsteps 14 (by decide))
  obtain ⟨hc31,hc51⟩ := profile_select c3 c5 c7 hc3 hc5 hopts
  refine ⟨P3,P5,h3,hc31,?_,hc51⟩
  simpa only [hc31,Nat.reduceAdd] using h5

private theorem extended_image1 (a c : Nat) (hq : (a+c)/10=0) :
    oddTail [a,3,6,10,10,6,5] c 5=
      [(a+c)%10+a%10,6,13,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem extended_image2 (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,6,13,1,1,13,10] c 1 0=
      [6+(a+c)/10+a%10,10,5,2,5,5,2] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (6+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (6+(a+c)/10)%10=6+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem extended_image3 (a c : Nat) (hq : (a+c)/10=1) :
    oddTail [a,10,5,2,5,5] c 2=
      [(a+c)%10+(a+1)%10,1,11,4,10,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem extended_image4 (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,1,11,4,10,10] c 0 4=
      [1+(a+c)/10+a%10,3,6,5,2,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (1+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(a+c)/10)%10=1+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem extended_image5 (a c : Nat) (hq : (a+c)/10=1) :
    oddTail [a,3,6,5,2] c 5=
      [(a+c)%10+a%10,7,12,10,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem extended_image6 (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,7,12,10,4] c 1 0=
      [7+(a+c)/10+a%10,10,4,5,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (7+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (7+(a+c)/10)%10=7+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem third_upper (a c : Nat) (ha : a≤18) (hc : c≤1) :
    6+(a+c)/10+a%10≤16 := by
  have hq : (a+c)/10≤1 := by omega
  have hm : a%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem sixteen_third_impossible (c d e : Nat)
    (hc : c≤1) (hd : d≤1) (he : e≤1)
    (h : let K := (16+c)%10+(16+1)%10;
      (1+(K+d)/10+K%10+e)/10=1) : False := by
  dsimp only at h
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;>
    rcases bit_options e he with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at h <;> omega

private theorem third_below_sixteen (a c d e : Nat)
    (ha : a≤16) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (h : let K := (a+c)%10+(a+1)%10;
      (1+(K+d)/10+K%10+e)/10=1) : a≤15 := by
  by_cases h16 : a=16
  · subst a
    exact False.elim (sixteen_third_impossible c d e hc hd he h)
  · omega

private theorem third_predecessor (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h : 6+(a+c)/10+a%10=14) : a=8 ∨ a=17 := by
  by_cases hs : a<10
  · have hm : a%10=a := Nat.mod_eq_of_lt hs
    rw [hm] at h
    have ha8 : a≤8 := by omega
    have hq : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hq] at h
    exact Or.inl (by omega)
  · have hlo : 10≤a := by omega
    have hq : (a+c)/10=1 := by omega
    have hm : a%10=a-10 := by omega
    rw [hq,hm] at h
    exact Or.inr (by omega)

private theorem first_predecessor (a c : Nat) (hc : c≤1)
    (hr : (a+c)/10=0)
    (h : (a+c)%10+a%10=8 ∨ (a+c)%10+a%10=17) :
    (a=4 ∧ c=0) ∨ (a=8 ∧ c=1) := by
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
  have hn : a%10=a := Nat.mod_eq_of_lt (by omega)
  rw [hm,hn] at h
  rcases h with h8|h17
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

theorem returning_full_phase_one_three_six_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (H : Nat)
    (hroot : word 1++R 1=P1++[H,3,6,10,10,6,5]) :
    ((H=4 ∧ exitCarry P1 0=0) ∨ (H=8 ∧ exitCarry P1 0=1)) ∧
      ∃ P3 : List Nat,
        word 3++R 3=P3++[14,10,5,2,5,5] ∧ exitCarry P3 0=0 := by
  have hshort : word 1++R 1=(P1++[H])++[3,6,10,10,6,5] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hcarry := returning_full_phase_one_three_six_prefix_zero k R hk h (P1++[H]) hshort
  obtain ⟨Q3,Q5,hQ3,hc3Q,hQ5,hc5Q⟩ :=
    phase_one_carry_zero_profile k R hk h (P1++[H]) hshort hcarry
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h1 : X 1=P1++[H,3,6,10,10,6,5] := hroot
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) P1 _ h1
  have hHcarry : (H+c1)/10=0 := by
    rw [exit_append] at hcarry
    change (H+c1)/10=0 at hcarry
    exact hcarry
  let I := (H+c1)%10+H%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [H,3,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[I,6,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [H,3,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [extended_image1 H c1 hHcarry] at he
    have hh : (P2++[I,6,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hI : I≤18 := hW.source_bounded 2 (by decide) I (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  let J := 6+(I+c2)/10+I%10
  have hJ16 : J≤16 := third_upper I c2 hI hc2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [6,13,1,1,13,10] I (C 2) 1 0 9
  have h3 : X 3=P3++[J,10,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [I,6,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [extended_image2 I c2 hI hc2] at he
    have hh : (P3++[J,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [J,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame3 : Q3=P3++[J] := by
    have hh : Q3++[10,5,2,5,5]=(P3++[J])++[10,5,2,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  have hJreset : (J+c3)/10=1 := by
    have hh := hc3Q
    rw [hsame3,exit_append] at hh
    change (J+c3)/10=1 at hh
    exact hh
  let K := (J+c3)%10+(J+1)%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [J,10,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[K,1,11,4,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [J,10,5,2,5,5] c3 2=X 4++[4] at he
    rw [extended_image3 J c3 hJreset] at he
    have hh : (P4++[K,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hK18 : K≤18 := hW.source_bounded 4 (by decide) K (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C _ hW 4 (by decide) P4 _ h4
  let L := 1+(K+c4)/10+K%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [1,11,4,10,10] K (C 4) 0 4 9
  have h5 : X 5=P5++[L,3,6,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [K,1,11,4,10,10] c4 0 4=X 5++[5] at he
    rw [extended_image4 K c4 hK18 hc4] at he
    have hh : (P5++[L,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame5 : Q5=P5++[L] := by
    have hh : Q5++[3,6,5,2]=(P5++[L])++[3,6,5,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ5.symm.trans h5
    exact List.append_cancel_right hh
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C _ hW 5 (by decide) P5 _ h5
  have hLreset : (L+c5)/10=1 := by
    have hh := hc5Q
    rw [hsame5,exit_append] at hh
    change (L+c5)/10=1 at hh
    exact hh
  have hJ15 : J≤15 := third_below_sixteen J c3 c4 c5
    hJ16 hc3 hc4 hc5 hLreset
  let M := (L+c5)%10+L%10
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [L,3,6,5,2] (C 5) 5
  have h6 : X 6=P6++[M,7,12,10,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [L,3,6,5,2] c5 5=X 6++[10] at he
    rw [extended_image5 L c5 hLreset] at he
    have hh : (P6++[M,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [M,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hM18 : M≤18 := hW.source_bounded 6 (by decide) M (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C _ hW 6 (by decide) P6 _ h6
  let N := 7+(M+c6)/10+M%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [7,12,10,4] M (C 6) 1 0 9
  have h7 : X 7=P7++[N,10,4,5] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [M,7,12,10,4] c6 1 0=X 7++[5] at he
    rw [extended_image6 M c6 hM18 hc6] at he
    have hh : (P7++[N,10,4,5])++[5]=X 7++[5] := by
      simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsteps (t : Nat) (ht : t<19) :
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using existingCorridorMiddleEdge k R hk h t ht
  have h7cut : wordAt 0 7++R 7=P7++[N,10,4,5] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h7
  let c7 := exitCarry P7 (lowInAt 0 7)
  have hopts : TenFourOptions N c7 :=
    phase7_ten_four_prefix_options 0
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
      P7 N h7cut
      (hsteps 7 (by decide)) (hsteps 8 (by decide)) (hsteps 9 (by decide))
      (hsteps 10 (by decide)) (hsteps 11 (by decide)) (hsteps 12 (by decide))
      (hsteps 13 (by decide)) (hsteps 14 (by decide))
  have hselected := existingThreeSixLowSelection J c3 c4 c5 c6 c7
    hJ15 hc3 hc4 hc5 hc6 hJreset hLreset hopts
  have hIopts : I=8 ∨ I=17 := third_predecessor I c2 hI hc2 hselected.1
  refine ⟨first_predecessor H c1 hc1 hHcarry hIopts,P3,?_,hselected.2.1⟩
  simpa only [hselected.1] using h3

private theorem root_image (v c : Nat) (hv : v≤18) (hc : c≤1) :
    evenTail [v,11,10,5,5,5,1,4] c 1 0=
      [1+(v+c)/10+(v+1)%10,3,6,10,10,6,5,5] := by
  have hq : (v+c)/10≤1 := by omega
  have hd : (11+(v+c)/10)/10=1 := by omega
  have hm : (11+(v+c)/10)%10=1+(v+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem closing_upper (v : Nat)
    (h : v≤9 ∨ v+4≤11) : v≤9 := by omega

private theorem root_predecessor (v c : Nat) (hv : v≤9) (hc : c≤1)
    (h : 1+(v+c)/10+(v+1)%10=4 ∨ 1+(v+c)/10+(v+1)%10=8) :
    v=2 ∨ v=6 := by
  by_cases h9 : v=9
  · have hq : (v+c)/10≤1 := by omega
    have hm : (v+1)%10=0 := by simp only [h9,Nat.reduceAdd,Nat.reduceMod]
    rw [hm] at h
    rcases h with h4|h8 <;> omega
  · have h8 : v≤8 := by omega
    have hq : (v+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at h
    rcases h with h4|h8'
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- The genuine coefficient before the w11 root is restricted by
the actual opening rows and the same full return's closing prefix. -/
theorem returning_full_eleven_ten_three_fives_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat)
    (hroot : word 0++R 0=P++[v,11,10,5,5,5,1,4]) :
    v=2 ∨ v=6 := by
  have hv9 : v≤9 := closing_upper v
    (returning_full_odd_ten_three_fives_predecessor_bound k R hk h P v 11
      (by decide) (by decide) hroot)
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[v,11,10,5,5,5,1,4] at hroot
  have hv18 : v≤18 := hW.source_bounded 0 (by decide) v (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C _ hW 0 (by decide) P _ hroot
  let H := 1+(v+c0)/10+(v+1)%10
  obtain ⟨P1,hw0⟩ := even_window_split P [11,10,5,5,5,1,4] v (C 0) 1 0 9
  have h1 : X 1=P1++[H,3,6,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [v,11,10,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [root_image v c0 hv18 hc0] at he
    have hh : (P1++[H,3,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hselected := (returning_full_phase_one_three_six_predecessor k R hk h P1 H h1).1
  have hH : H=4 ∨ H=8 := hselected.elim (fun h4 => Or.inl h4.1) (fun h8 => Or.inr h8.1)
  exact root_predecessor v c0 hv9 hc0 hH

theorem returning_cap_eleven_ten_three_fives_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat)
    (hroot : R 0=P++[v,11,10,5,5,5,1,4]) :
    v=2 ∨ v=6 := by
  have hfull : word 0++R 0=(word 0++P)++[v,11,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[v,11,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[v,11,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [v,11,10,5,5,5,1,4]).symm
  exact returning_full_eleven_ten_three_fives_predecessor k R hk h (word 0++P) v hfull

#print axioms returning_full_phase_one_three_six_predecessor
#print axioms returning_full_eleven_ten_three_fives_predecessor
#print axioms returning_cap_eleven_ten_three_fives_predecessor
end NeutralNineCap.EightBulkElevenTenThreeFivesPredecessors
