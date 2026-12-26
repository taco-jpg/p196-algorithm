import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix

/-! The original w6 root is incompatible with the actual phase3 reset.
The original opening already forces its two preceding coefficients to
produce a phase1 predecessor at least7 before14. Its two genuine images
force a phase3 predecessor at least10 before the same14/reset0.
All prefixes and carries belong to the unchanged complete return. -/
namespace NeutralNineCap.EightBulkSixTenThreeFivesOpeningExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFirstCropTenFourPrefix
open NeutralNineCap.EightBulkSevenSixOpeningPrefix

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingSixTenOpeningShortProfile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.phase_one_seven_profile))

macro "existingSixTenOpeningThirdBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.third_bounds))

macro "existingSixTenOpeningSelection" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_selection))

macro "existingSixTenOpeningImage1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_image1))

macro "existingSixTenOpeningImage2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_image2))

macro "existingSixTenOpeningImage3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_image3))

macro "existingSixTenOpeningImage4" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_image4))

macro "existingSixTenOpeningImage5" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_image5))

macro "existingSixTenOpeningImage6" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenSixOpeningPrefix
    `NeutralNineCap.EightBulkSevenSixOpeningPrefix.extended_image6))

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem root_prefix_nonempty (R0 P : List Nat) (a : Nat) (A : List Nat)
    (ha : a≠0) (h : word 0++R0=P++a::A) : P≠[] := by
  intro hp
  have hw : word 0=[0,16,5,8,3,11,14,9] := by rfl
  have hh : 0::([16,5,8,3,11,14,9]++R0)=a::A := by
    simpa only [hw,hp,List.nil_append,List.cons_append] using h
  have he : (0 : Nat)=a := (List.cons.inj hh).1
  exact ha he.symm

private theorem fourteen_reset (c : Nat)
    (h : (14=14 ∧ c=0) ∨ (14=18 ∧ c=1)) : c=0 := by
  rcases h with h0|h1
  · exact h0.2
  · exact False.elim ((by decide : (14 : Nat) ≠ 18) h1.1)

private theorem zero_exit_upper (b c : Nat) (h : (b+c)/10=0) : b≤9 := by omega

private theorem phase_one_seven_fourteen_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (H : Nat)
    (hroot : word 1++R 1=P1++[H,7,6,10,10,6,5]) :
    ∃ P3 : List Nat, word 3++R 3=P3++[14,10,5,2,5,5] ∧
      exitCarry P3 0=0 := by
  have hshort : word 1++R 1=(P1++[H])++[7,6,10,10,6,5] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨hcarry,Q3,Q5,hQ3,hc3Q,hQ5,hc5Q⟩ :=
    existingSixTenOpeningShortProfile k R hk h (P1++[H]) hshort
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h1 : X 1=P1++[H,7,6,10,10,6,5] := hroot
  let c1 := exitCarry P1 (C 1)
  have hHcarry : (H+c1)/10=1 := by
    rw [exit_append] at hcarry
    change (H+c1)/10=1 at hcarry
    exact hcarry
  let I := (H+c1)%10+H%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [H,7,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[I,15,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [H,7,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [existingSixTenOpeningImage1 H c1 hHcarry] at he
    have hh : (P2++[I,15,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hI : I≤18 := hW.source_bounded 2 (by decide) I (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  let J := 5+(I+c2)/10+(I+1)%10
  have hJ15 : J≤15 := (existingSixTenOpeningThirdBounds I c2 hI hc2).2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [15,13,1,1,13,10] I (C 2) 1 0 9
  have h3 : X 3=P3++[J,10,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [I,15,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [existingSixTenOpeningImage2 I c2 hI hc2] at he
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
    rw [existingSixTenOpeningImage3 J c3 hJreset] at he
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
    rw [existingSixTenOpeningImage4 K c4 hK18 hc4] at he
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
  let M := (L+c5)%10+L%10
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [L,3,6,5,2] (C 5) 5
  have h6 : X 6=P6++[M,7,12,10,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [L,3,6,5,2] c5 5=X 6++[10] at he
    rw [existingSixTenOpeningImage5 L c5 hLreset] at he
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
    rw [existingSixTenOpeningImage6 M c6 hM18 hc6] at he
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
  have hselected := existingSixTenOpeningSelection J c3 c4 c5 c6 c7
    hJ15 hc3 hc4 hc5 hc6 hJreset hLreset hopts
  refine ⟨P3,?_,?_⟩
  · simpa only [hselected.1] using h3
  · change c3=0
    exact hselected.2.1

private theorem eight_root_image (z c : Nat) (hz : z≤18) (hc : c≤1) :
    evenTail [z,8,6,10,5,5,5,1,4] c 1 0=
      [8+(z+c)/10+z%10,14,7,6,10,10,6,5,5] := by
  have hq : (z+c)/10≤1 := by omega
  have hd : (8+(z+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (8+(z+c)/10)%10=8+(z+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem seventeen_root_image (z c : Nat) (hz : z≤18) (hc : c≤1) :
    evenTail [z,17,6,10,5,5,5,1,4] c 1 0=
      [7+(z+c)/10+(z+1)%10,14,7,6,10,10,6,5,5] := by
  have hq : (z+c)/10≤1 := by omega
  have hd : (17+(z+c)/10)/10=1 := by omega
  have hm : (17+(z+c)/10)%10=7+(z+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem root_leading_image (v z c : Nat) (hv : v=8 ∨ v=17)
    (hz : z≤18) (hc : c≤1) :
    ∃ B : Nat, 7≤B ∧
      evenTail [z,v,6,10,5,5,5,1,4] c 1 0=
        [B,14,7,6,10,10,6,5,5] := by
  rcases hv with rfl|rfl
  · exact ⟨8+(z+c)/10+z%10,by omega,eight_root_image z c hz hc⟩
  · exact ⟨7+(z+c)/10+(z+1)%10,by omega,seventeen_root_image z c hz hc⟩

/-- The reverse carry from14 into the genuine preceding coefficient is1. -/
private theorem opening_image1 (b c : Nat) (hreset : (b+c)/10=0) :
    oddTail [b,14,7,6,10,10,6,5] c 5=
      [(b+c)%10+(b+1)%10,8,15,13,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hreset]

private theorem opening_image2 (i c : Nat) (hi : i≤18) (hc : c≤1) :
    evenTail [i,8,15,13,1,1,13,10] c 1 0=
      [8+(i+c)/10+i%10,14,10,5,2,5,5,2] := by
  have hq : (i+c)/10≤1 := by omega
  have hd : (8+(i+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (8+(i+c)/10)%10=8+(i+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem seventh_first_lower (c d : Nat) (hc : c≤1) (hd : d≤1) :
    10≤8+(((7+c)%10+(7+1)%10)+d)/10+
      ((7+c)%10+(7+1)%10)%10 := by
  have hm : (7+c)%10=7+c := Nat.mod_eq_of_lt (by omega)
  have hI : (7+c)%10+(7+1)%10=15+c := by
    rw [hm]
    change 7+c+8=15+c
    omega
  rw [hI]
  have hq : (15+c+d)/10=1 := by omega
  have hr : (15+c)%10=5+c := by omega
  rw [hq,hr]
  omega

private theorem eighth_first_lower (c d : Nat) (hc : c≤1) (hd : d≤1) :
    10≤8+(((8+c)%10+(8+1)%10)+d)/10+
      ((8+c)%10+(8+1)%10)%10 := by
  have hm : (8+c)%10=8+c := Nat.mod_eq_of_lt (by omega)
  have hI : (8+c)%10+(8+1)%10=17+c := by
    rw [hm]
    change 8+c+9=17+c
    omega
  rw [hI]
  have hq : (17+c+d)/10=1 := by omega
  have hr : (17+c)%10=7+c := by omega
  rw [hq,hr]
  omega

private theorem ninth_first_lower (c d : Nat) (hreset : (9+c)/10=0) :
    10≤8+(((9+c)%10+(9+1)%10)+d)/10+
      ((9+c)%10+(9+1)%10)%10 := by
  have hc : c=0 := by omega
  have hI : (9+c)%10+(9+1)%10=9 := by rw [hc]; rfl
  rw [hI]
  change 10≤8+(9+d)/10+9
  omega

private theorem third_leading_lower (b c d : Nat)
    (hb7 : 7≤b) (hb9 : b≤9) (hc : c≤1) (hd : d≤1)
    (hreset : (b+c)/10=0) :
    10≤8+(((b+c)%10+(b+1)%10)+d)/10+
      ((b+c)%10+(b+1)%10)%10 := by
  have hb : b=7 ∨ b=8 ∨ b=9 := by omega
  rcases hb with rfl|rfl|rfl
  · exact seventh_first_lower c d hc hd
  · exact eighth_first_lower c d hc hd
  · exact ninth_first_lower c d hreset

private theorem large_zero_impossible (a c : Nat)
    (ha : 10≤a) (hreset : (a+c)/10=0) : False := by omega

private theorem chosen_nonzero (v : Nat) (hv : v=8 ∨ v=17) : v≠0 := by
  rcases hv with rfl|rfl <;> decide

private theorem phase_one_large_prefix_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (B : Nat)
    (hroot : word 1++R 1=P1++[B,14,7,6,10,10,6,5])
    (hB7 : 7≤B) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h1 : X 1=P1++[B,14,7,6,10,10,6,5] := hroot
  have hshort : word 1++R 1=(P1++[B])++[14,7,6,10,10,6,5] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hchoice := returning_full_phase_one_seven_predecessor
    k R hk h (P1++[B]) 14 hshort
  have hzero : exitCarry (P1++[B]) 0=0 :=
    fourteen_reset (exitCarry (P1++[B]) 0) hchoice
  obtain ⟨Q3,hQ3,hcQ3⟩ := phase_one_seven_fourteen_profile
    k R hk h (P1++[B]) 14 hshort
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) P1 _ h1
  have hBreset : (B+c1)/10=0 := by
    rw [exit_append] at hzero
    change (B+c1)/10=0 at hzero
    exact hzero
  have hB9 : B≤9 := zero_exit_upper B c1 hBreset
  let I := (B+c1)%10+(B+1)%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [B,14,7,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[I,8,15,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [B,14,7,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [opening_image1 B c1 hBreset] at he
    have hh : (P2++[I,8,15,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hI : I≤18 := hW.source_bounded 2 (by decide) I (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  let J := 8+(I+c2)/10+I%10
  have hJ10 : 10≤J := third_leading_lower B c1 c2 hB7 hB9 hc1 hc2 hBreset
  obtain ⟨P3,hw2⟩ := even_window_split P2 [8,15,13,1,1,13,10] I (C 2) 1 0 9
  have h3 : X 3=P3++[J,14,10,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [I,8,15,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [opening_image2 I c2 hI hc2] at he
    have hh : (P3++[J,14,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [J,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame : Q3=P3++[J] := by
    have hh : Q3++[14,10,5,2,5,5]=(P3++[J])++[14,10,5,2,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  have hbad : (J+exitCarry P3 0)/10=0 := by
    have hh := hcQ3
    rw [hsame,exit_append] at hh
    change (J+exitCarry P3 0)/10=0 at hh
    exact hh
  exact large_zero_impossible J (exitCarry P3 0) hJ10 hbad

private theorem original_extended_root_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z v : Nat) (hv : v=8 ∨ v=17)
    (hroot : word 0++R 0=P++[z,v,6,10,5,5,5,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[z,v,6,10,5,5,5,1,4] at hroot
  have hz : z≤18 := hW.source_bounded 0 (by decide) z (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C _ hW 0 (by decide) P _ hroot
  obtain ⟨B,hB7,himage⟩ := root_leading_image v z c0 hv hz hc0
  obtain ⟨P1,hw0⟩ := even_window_split P [v,6,10,5,5,5,1,4] z (C 0) 1 0 9
  have h1 : X 1=P1++[B,14,7,6,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [z,v,6,10,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [himage] at he
    have hh : (P1++[B,14,7,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  exact phase_one_large_prefix_impossible k R hk h P1 B h1 hB7

theorem returning_full_six_ten_three_fives_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[6,10,5,5,5,1,4]) : False := by
  have hPne : P≠[] :=
    root_prefix_nonempty (R 0) P 6 [10,5,5,5,1,4] (by decide) hroot
  rcases List.eq_nil_or_concat P with hp0|⟨Q,v,hP⟩
  · exact hPne hp0
  · rw [List.concat_eq_append] at hP
    have hvroot : word 0++R 0=Q++[v,6,10,5,5,5,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have hv : v=8 ∨ v=17 :=
      returning_full_six_or_fifteen_ten_three_fives_predecessor
        k R hk h Q v 6 (Or.inl rfl) hvroot
    have hQne : Q≠[] :=
      root_prefix_nonempty (R 0) Q v [6,10,5,5,5,1,4] (chosen_nonzero v hv) hvroot
    rcases List.eq_nil_or_concat Q with hq0|⟨S,z,hQ⟩
    · exact hQne hq0
    · rw [List.concat_eq_append] at hQ
      have hzroot : word 0++R 0=S++[z,v,6,10,5,5,5,1,4] := by
        simpa only [hQ,List.append_assoc,List.singleton_append] using hvroot
      exact original_extended_root_impossible k R hk h S z v hv hzroot

theorem returning_cap_six_ten_three_fives_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[6,10,5,5,5,1,4]) : False := by
  have hfull : word 0++R 0=(word 0++P)++[6,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[6,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[6,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [6,10,5,5,5,1,4]).symm
  exact returning_full_six_ten_three_fives_impossible k R hk h (word 0++P) hfull

#print axioms returning_full_six_ten_three_fives_impossible
#print axioms returning_cap_six_ten_three_fives_impossible
end NeutralNineCap.EightBulkSixTenThreeFivesOpeningExclusion
