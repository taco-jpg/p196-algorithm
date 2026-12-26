import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge

/-! An actual phase3 predecessor between3 and6 before[2,9,14,10,5,2,5,5]
cannot have carry0 when the same later prefixes retain the small route. -/
namespace NeutralNineCap.EightBulkPhaseThreeTwoSmallCarry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private def fifth (a : Nat) : Nat :=
  if a=3 then 11 else if a=4 then 13 else if a=5 then 6 else 8

private def sixth (a c : Nat) : Nat :=
  if a=3 then 3+c else 7+c

private def ninth (a c : Nat) : Nat := 1+(a+c)/10+a%10

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem small (a : Nat) (hl : 3≤a) (hh : a≤6) :
    a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem image3 (a : Nat) (hl : 3≤a) (hh : a≤6) :
    oddTail [a,2,9,14,10,5,2,5,5] 0 2=
      [2*a,5,9,9,1,11,4,10,10,4] := by
  rcases small a hl hh with rfl|rfl|rfl|rfl <;> rfl

private theorem image4 (a c : Nat) (hl : 3≤a) (hh : a≤6) (hc : c≤1) :
    evenTail [2*a,5,9,9,1,11,4,10,10] c 0 4=
      [fifth a,14,18,10,3,6,5,2,5] := by
  rcases small a hl hh with rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;> rfl

private theorem fifth_large (a c : Nat) (hl : 3≤a) (hh : a≤6) (hc : c≤1)
    (h : (fifth a+c)/10=1) : a=3 ∨ a=4 := by
  rcases small a hl hh with ha|ha|ha|ha
  · exact Or.inl ha
  · exact Or.inr ha
  · rw [ha] at h
    rcases bit c hc with rfl|rfl <;> simp [fifth] at h
  · rw [ha] at h
    rcases bit c hc with rfl|rfl <;> simp [fifth] at h

private theorem image5 (a c : Nat) (ha : a=3 ∨ a=4) (hc : c≤1) :
    oddTail [fifth a,14,18,10,3,6,5,2] c 5=
      [sixth a c,10,18,1,7,12,10,4,10] := by
  rcases ha with rfl|rfl <;> rcases bit c hc with rfl|rfl <;> rfl

private theorem sixth_options (a c : Nat) (ha : a=3 ∨ a=4) (hc : c≤1) :
    sixth a c=3 ∨ sixth a c=4 ∨ sixth a c=7 ∨ sixth a c=8 := by
  rcases ha with rfl|rfl <;> rcases bit c hc with rfl|rfl <;> decide

private theorem image6 (z c : Nat) (hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8) (hc : c≤1) :
    evenTail [z,10,18,1,7,12,10,4] c 1 0=
      [z+1,10,10,8,10,4,5,5] := by
  rcases hz with rfl|rfl|rfl|rfl <;> rcases bit c hc with rfl|rfl <;> rfl

private theorem seventh_options (z : Nat) (hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8) :
    z+1=4 ∨ z+1=5 ∨ z+1=8 ∨ z+1=9 := by
  rcases hz with rfl|rfl|rfl|rfl <;> decide

private theorem crop_image (P : List Nat) (a l : Nat) :
    aligned (P++[a]) l 1=
      aligned P l ((a+1)/10)++[(a+exitCarry P l)%10+(a+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem eighth_options (a c : Nat)
    (ha : a=4 ∨ a=5 ∨ a=8 ∨ a=9) (hc : c≤1)
    (hzero : (a+c)/10=0) :
    (a+c)%10+(a+1)%10=9 ∨ (a+c)%10+(a+1)%10=10 ∨
    (a+c)%10+(a+1)%10=11 ∨ (a+c)%10+(a+1)%10=12 ∨
    (a+c)%10+(a+1)%10=17 ∨ (a+c)%10+(a+1)%10=18 := by
  rcases ha with rfl|rfl|rfl|rfl <;> rcases bit c hc with rfl|rfl
  all_goals first | decide | simp at hzero

private theorem image8 (a c : Nat)
    (ha : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=17 ∨ a=18) (hc : c≤1) :
    evenTail [a,1,1,18,0,9,10,10] c 0 4=
      [ninth a c,2,10,9,10,0,2,5] := by
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;> rfl

private theorem ninth_excluded (a c : Nat)
    (ha : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=17 ∨ a=18) (hc : c≤1) :
    ninth a c≠0 ∧ ninth a c≠1 ∧ ninth a c≠5 := by
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;> decide

/-- The actual crop and its next predecessor distinguish carry0 from carry1. -/
theorem phase3_two_small_prefix_carry_one
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (T Q5 Q7 Q8 P9 : List Nat) (a l7 l8 j8 head : Nat)
    (ha3 : 3≤a) (ha6 : a≤6) (hl7 : l7≤1) (hl8 : l8≤1)
    (hb7 : bounded (X 7)) (hb8 : bounded (X 8))
    (h3 : X 3=T++[a,2,9,14,10,5,2,5,5])
    (h5 : X 5=Q5++[14,18,10,3,6,5,2])
    (hc5 : exitCarry Q5 (C 5)=1)
    (h7 : X 7=Q7++[10,10,8,10,4,5])
    (hc7 : exitCarry Q7 l7=0)
    (hcrop : aligned Q7 l7 1=[head]++Q8)
    (h8 : X 8=Q8++[1,1,18,0,9,10,10]) (hne8 : Q8≠[])
    (hw8 : window (X 8) l8 0 [4+exitCarry (X 8) l8] [j8] []=X 9++[5])
    (h9 : X 9=P9++[2,10,9,10,0,2])
    (hpred : ∃ U x, P9=U++[x] ∧ (x=0 ∨ x=1 ∨ x=5)) :
    exitCarry T (C 3)=1 := by
  have hcT := prefix_bound X C J hW 3 (by decide) T [a,2,9,14,10,5,2,5,5] h3
  rcases bit (exitCarry T (C 3)) hcT with hzero|hone
  · apply False.elim
    have hw3 := hW.window3
    rw [h3] at hw3
    obtain ⟨P4,hP4⟩ := odd_window_split T [a,2,9,14,10,5,2,5,5] (C 3) 2
    have hX4 : X 4=P4++[2*a,5,9,9,1,11,4,10,10] := by
      have hh := hP4.symm.trans hw3
      rw [hzero,image3 a ha3 ha6] at hh
      have he : (P4++[2*a,5,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    let c4 := exitCarry P4 (C 4)
    have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
      P4 [2*a,5,9,9,1,11,4,10,10] hX4
    have hw4 := hW.window4
    rw [hX4] at hw4
    obtain ⟨P5,hP5⟩ := even_window_split P4 [5,9,9,1,11,4,10,10] (2*a)
      (C 4) 0 4 (J 4)
    have hX5 : X 5=P5++[fifth a,14,18,10,3,6,5,2] := by
      have hh := hP5.symm.trans hw4
      change P5++evenTail [2*a,5,9,9,1,11,4,10,10] c4 0 4=X 5++[5] at hh
      rw [image4 a c4 ha3 ha6 hc4] at hh
      have he : (P5++[fifth a,14,18,10,3,6,5,2])++[5]=X 5++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame5 : Q5=P5++[fifth a] := by
      have hh : Q5++[14,18,10,3,6,5,2]=(P5++[fifth a])++[14,18,10,3,6,5,2] := by
        simpa only [List.append_assoc,List.singleton_append] using h5.symm.trans hX5
      exact List.append_cancel_right hh
    let c5 := exitCarry P5 (C 5)
    have hcP5 : c5≤1 := prefix_bound X C J hW 5 (by decide)
      P5 [fifth a,14,18,10,3,6,5,2] hX5
    have hq5 : (fifth a+c5)/10=1 := by
      have hh := hc5
      rw [hsame5,exit_append] at hh
      exact hh
    have ha := fifth_large a c5 ha3 ha6 hcP5 hq5
    let z := sixth a c5
    have hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8 := sixth_options a c5 ha hcP5
    have hw5 := hW.window5
    rw [hX5] at hw5
    obtain ⟨P6,hP6⟩ := odd_window_split P5 [fifth a,14,18,10,3,6,5,2] (C 5) 5
    have hX6 : X 6=P6++[z,10,18,1,7,12,10,4] := by
      have hh := hP6.symm.trans hw5
      change P6++oddTail [fifth a,14,18,10,3,6,5,2] c5 5=X 6++[10] at hh
      rw [image5 a c5 ha hcP5] at hh
      have he : (P6++[z,10,18,1,7,12,10,4])++[10]=X 6++[10] := by
        simpa only [z,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    let c6 := exitCarry P6 (C 6)
    have hc6 : c6≤1 := prefix_bound X C J hW 6 (by decide)
      P6 [z,10,18,1,7,12,10,4] hX6
    have hw6 := hW.window6
    rw [hX6] at hw6
    obtain ⟨P7,hP7⟩ := even_window_split P6 [10,18,1,7,12,10,4] z (C 6) 1 0 (J 6)
    simp only [Nat.zero_add] at hP7
    have hX7 : X 7=P7++[z+1,10,10,8,10,4,5] := by
      have hh := hP7.symm.trans hw6
      change P7++evenTail [z,10,18,1,7,12,10,4] c6 1 0=X 7++[5] at hh
      rw [image6 z c6 hz hc6] at hh
      have he : (P7++[z+1,10,10,8,10,4,5])++[5]=X 7++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame7 : Q7=P7++[z+1] := by
      have hh : Q7++[10,10,8,10,4,5]=(P7++[z+1])++[10,10,8,10,4,5] := by
        simpa only [List.append_assoc,List.singleton_append] using h7.symm.trans hX7
      exact List.append_cancel_right hh
    let c7 := exitCarry P7 l7
    have hcP7 : c7≤1 := exit_bound P7 l7 hl7 (fun x hx => by
      apply hb7 x
      rw [hX7]
      exact List.mem_append_left _ hx)
    have hq7 : (z+1+c7)/10=0 := by
      have hh := hc7
      rw [hsame7,exit_append] at hh
      exact hh
    have hAoptions := eighth_options (z+1) c7 (seventh_options z hz) hcP7 hq7
    rcases List.eq_nil_or_concat Q8 with hn|⟨U8,A,hQ8⟩
    · exact hne8 hn
    · rw [List.concat_eq_append] at hQ8
      have hlast : (z+1+c7)%10+(z+1+1)%10=A := by
        have hh := hcrop
        rw [hsame7,crop_image,hQ8] at hh
        have he : aligned P7 l7 ((z+1+1)/10)++[(z+1+c7)%10+(z+1+1)%10]=
            ([head]++U8)++[A] := by
          simpa only [c7,List.append_assoc] using hh
        exact last_cell_eq _ _ _ _ he
      have hA : A=9 ∨ A=10 ∨ A=11 ∨ A=12 ∨ A=17 ∨ A=18 := by
        rw [←hlast]
        exact hAoptions
      have hX8 : X 8=U8++[A,1,1,18,0,9,10,10] := by
        simpa only [hQ8,List.append_assoc,List.singleton_append] using h8
      let c8 := exitCarry U8 l8
      have hc8 : c8≤1 := exit_bound U8 l8 hl8 (fun x hx => by
        apply hb8 x
        rw [hX8]
        exact List.mem_append_left _ hx)
      have hw8' := hw8
      rw [hX8] at hw8'
      obtain ⟨U9,hU9⟩ := even_window_split U8 [1,1,18,0,9,10,10] A l8 0 4 j8
      have hX9 : X 9=U9++[ninth A c8,2,10,9,10,0,2] := by
        have hh := hU9.symm.trans hw8'
        change U9++evenTail [A,1,1,18,0,9,10,10] c8 0 4=X 9++[5] at hh
        rw [image8 A c8 hA hc8] at hh
        have he : (U9++[ninth A c8,2,10,9,10,0,2])++[5]=X 9++[5] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
        exact (List.append_cancel_right he).symm
      have hsame9 : P9=U9++[ninth A c8] := by
        have hh : P9++[2,10,9,10,0,2]=(U9++[ninth A c8])++[2,10,9,10,0,2] := by
          simpa only [List.append_assoc,List.singleton_append] using h9.symm.trans hX9
        exact List.append_cancel_right hh
      obtain ⟨U,x,hP9,hx⟩ := hpred
      have hd : ninth A c8=x := last_cell_eq _ _ _ _ (hsame9.symm.trans hP9)
      have hn := ninth_excluded A c8 hA hc8
      rcases hx with h0|h1|h5
      · exact hn.1 (hd.trans h0)
      · exact hn.2.1 (hd.trans h1)
      · exact hn.2.2 (hd.trans h5)
  · exact hone

#print axioms phase3_two_small_prefix_carry_one
end NeutralNineCap.EightBulkPhaseThreeTwoSmallCarry
