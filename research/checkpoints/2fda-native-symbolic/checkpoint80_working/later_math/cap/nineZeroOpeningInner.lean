import P196.NeutralNineCap.EightBulkClosingPrefix
import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge

/-! Two genuine opening carry-one observations force the last inner cell
to be9 with preceding carry1, or10 with preceding carry0. The final
zero-window case keeps high inlet0. A separate actual phase3-to5 argument
excludes the9 case when the same phase5 prefix has carry0. -/
namespace NeutralNineCap.EightBulkNineZeroOpeningInner
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem window_last_upper (Q : List Nat) (h low J : Nat)
    (hJ : J≤9) :
    ∃ W : List Nat, ∃ b : Nat,
      window Q 1 h [low] [J] []=W++[b] ∧ b≤low+9 := by
  rcases List.eq_nil_or_concat Q with hq|⟨W,b,hQ⟩
  · rw [hq]
    exact ⟨[],low+J,rfl,by omega⟩
  · rw [List.concat_eq_append] at hQ
    let V := window W 1 ((b+h)/10) [(b+exitCarry W 1)%10] [J] []
    refine ⟨V,low+(b+h)%10,?_,?_⟩
    · rw [hQ]
      exact padded_window_append W b h low J
    · have hm := Nat.mod_lt (b+h) (by decide : 0<10)
      omega

private theorem aligned_last (W : List Nat) (b : Nat) :
    aligned (W++[b]) 0 1=
      aligned W 0 ((b+1)/10)++[(b+exitCarry W 0)%10+(b+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem tail_select (b c1 c2 c3 : Nat)
    (hb : b≤14) (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1)
    (hfirst : (b+c1)/10=1)
    (hlast : ((((b+c1)%10+(b+1)%10+c2)/10+
      ((b+c1)%10+(b+1)%10)%10)+c3)/10=1) :
    b=14 ∧ c1=0 := by
  have hcases : b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c1 hc1 with rfl|rfl <;>
    rcases bit c2 hc2 with rfl|rfl <;>
    rcases bit c3 hc3 with rfl|rfl <;>
    simp_all

theorem nine_zero_opening_inner
    (Q S1 S2 S3 : List Nat) (h low : Nat) (hlow : low≤5)
    (hb1 : bounded S1) (hb2 : bounded S2) (hb3 : bounded S3)
    (hS1 : S1=window Q 1 h [low] [9] [])
    (hcS1 : exitCarry S1 0=1)
    (hS2 : S2=aligned S1 0 1)
    (hS3 : S3=window S2 1 0 [exitCarry S2 1] [9] [])
    (hcS3 : exitCarry S3 0=1) :
    low=5 ∧
      ((∃ V : List Nat, S3=V++[9] ∧ exitCarry V 0=1) ∨
       (∃ V : List Nat, S3=V++[10] ∧ exitCarry V 0=0)) := by
  obtain ⟨W,b,hwindow,hb⟩ := window_last_upper Q h low 9 (by decide)
  have hS1split : S1=W++[b] := hS1.trans hwindow
  have hb14 : b≤14 := by omega
  have hbW : bounded W := fun a ha => hb1 a (by
    rw [hS1split]
    exact List.mem_append_left [b] ha)
  let c1 := exitCarry W 0
  have hc1 : c1≤1 := exit_bound W 0 (by decide) hbW
  have hfirst : (b+c1)/10=1 := by
    have hh := hcS1
    rw [hS1split,exit_append] at hh
    exact hh
  let D := (b+c1)%10+(b+1)%10
  let V2 := aligned W 0 ((b+1)/10)
  have hS2split : S2=V2++[D] := by
    rw [hS2,hS1split,aligned_last]
  have hbV2 : bounded V2 := fun a ha => hb2 a (by
    rw [hS2split]
    exact List.mem_append_left [D] ha)
  let c2 := exitCarry V2 1
  have hc2 : c2≤1 := exit_bound V2 1 (by decide) hbV2
  have hS2carry : exitCarry S2 1=(D+c2)/10 := by
    simp only [hS2split,exit_append,exitCarry]
  let V3 := window V2 1 (D/10) [(D+c2)%10] [9] []
  have hS3split : S3=V3++[(D+c2)/10+D%10] := by
    rw [hS3,hS2carry,hS2split]
    simpa only [V3,c2,Nat.add_zero] using
      padded_window_append V2 D 0 ((D+c2)/10) 9
  have hbV3 : bounded V3 := fun a ha => hb3 a (by
    rw [hS3split]
    exact List.mem_append_left [(D+c2)/10+D%10] ha)
  let c3 := exitCarry V3 0
  have hc3 : c3≤1 := exit_bound V3 0 (by decide) hbV3
  have hlast : ((D+c2)/10+D%10+c3)/10=1 := by
    have hh := hcS3
    rw [hS3split,exit_append] at hh
    exact hh
  have hs := tail_select b c1 c2 c3 hb14 hc1 hc2 hc3 hfirst
    (by simpa only [D] using hlast)
  have hD : D=9 := by simp only [D,hs.1,hs.2,
    Nat.reduceAdd,Nat.reduceMod]
  have hlow5 : low=5 := by omega
  refine ⟨hlow5,?_⟩
  rcases bit c2 hc2 with hc20|hc21
  · left
    have hcarry : (9+c3)/10=1 := by
      simpa only [hD,hc20,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hlast
    have hc31 : c3=1 := by omega
    refine ⟨V3,?_,hc31⟩
    simpa only [hD,hc20,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hS3split
  · right
    have hV3 : V3=window V2 1 0 [0] [9] [] := by
      simp only [V3,hD,hc21,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hzero : exitCarry V3 0=0 := by
      rw [hV3]
      apply EightBulkClosingPrefix.one_prefix_zero_window_exit_zero
      · exact hbV2
      · exact hc21
      · decide
      · simpa only [←hV3] using hbV3
    refine ⟨V3,?_,hzero⟩
    simpa only [hD,hc21,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hS3split

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem nine_image3 :
    oddTail [9,0,1,9,14,10,5,2,5,5] 1 2=
      [9,1,3,9,9,1,11,4,10,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem nine_image4 (c : Nat) (hc : c≤1) :
    evenTail [9,1,3,9,9,1,11,4,10,10] c 0 4=
      [10+c,4,12,18,10,3,6,5,2,5] := by
  rcases bit c hc with rfl|rfl <;>
    simp [evenTail,digits,exitCarry]

private theorem high_exit (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (10+c+d)/10=1 := by omega

theorem phase3_nine_zero_one_fifth_zero_impossible
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (V P5 : List Nat)
    (hrow3 : X 3=V++[9,0,1,9,14,10,5,2,5,5])
    (hcV : exitCarry V (C 3)=1)
    (hrow5 : X 5=P5++[4,12,18,10,3,6,5,2])
    (hcP5 : exitCarry P5 (C 5)=0) : False := by
  obtain ⟨V4,hw4⟩ := odd_window_split V [9,0,1,9,14,10,5,2,5,5] (C 3) 2
  have hX4 : X 4=V4++[9,1,3,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hrow3] at hw
    have hh := hw4.symm.trans hw
    rw [hcV,nine_image3] at hh
    have he : (V4++[9,1,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c4 := exitCarry V4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
    V4 [9,1,3,9,9,1,11,4,10,10] hX4
  obtain ⟨V5,hw5⟩ := even_window_split V4 [1,3,9,9,1,11,4,10,10] 9 (C 4) 0 4 (J 4)
  have hX5 : X 5=V5++[10+c4,4,12,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [hX4] at hw
    have hh := hw5.symm.trans hw
    rw [nine_image4 c4 hc4] at hh
    have he : (V5++[10+c4,4,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hP5 : P5=V5++[10+c4] := by
    have hh : P5++[4,12,18,10,3,6,5,2]=(V5++[10+c4])++[4,12,18,10,3,6,5,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow5.symm.trans hX5
    exact List.append_cancel_right hh
  have hc5 : exitCarry V5 (C 5)≤1 := prefix_bound X C J hW 5 (by decide)
    V5 [10+c4,4,12,18,10,3,6,5,2] hX5
  have hbad : exitCarry P5 (C 5)=1 := by
    rw [hP5,exit_append]
    exact high_exit c4 (exitCarry V5 (C 5)) hc4 hc5
  exact (by decide : (0:Nat)≠1) (hcP5.symm.trans hbad)

#print axioms nine_zero_opening_inner
#print axioms phase3_nine_zero_one_fifth_zero_impossible
end NeutralNineCap.EightBulkNineZeroOpeningInner
