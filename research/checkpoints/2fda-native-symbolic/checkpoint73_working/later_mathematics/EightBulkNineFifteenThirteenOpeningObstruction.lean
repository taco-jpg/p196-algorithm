import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge

/-! Exact same-prefix opening obstructions for the nine predecessor of
(15,13). The high inlet1 of the nine-pad window is retained throughout. -/
namespace NeutralNineCap.EightBulkNineFifteenThirteenOpeningObstruction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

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

private theorem nine_window_reverse (A : List Nat) :
    bounded A.reverse → exitCarry A.reverse 1=0 →
    bounded (window A.reverse 1 1 [9] [9] []) →
    exitCarry (window A.reverse 1 1 [9] [9] []) 0=1 := by
  induction A with
  | nil =>
    intro _hA _hzero _hW
    rfl
  | cons a A ih =>
    intro hP hzero hW
    simp only [List.reverse_cons] at hP hzero hW ⊢
    have hA : bounded A.reverse := fun x hx => hP x (List.mem_append_left [a] hx)
    have hcA : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide) hA
    have hz : (a+exitCarry A.reverse 1)/10=0 := by
      simpa only [exit_append,exitCarry] using hzero
    have ha9 : a≤9 := by omega
    have hcases : a≤8 ∨ a=9 := by omega
    rcases hcases with ha8|haeq
    · let V := window A.reverse 1 ((a+1)/10)
        [(a+exitCarry A.reverse 1)%10] [9] []
      have hw : window (A.reverse++[a]) 1 1 [9] [9] []=
          V++[9+(a+1)%10] := padded_window_append A.reverse a 1 9 9
      have hV : bounded V := fun x hx => hW x (by
        rw [hw]
        exact List.mem_append_left [9+(a+1)%10] hx)
      have hcV : exitCarry V 0≤1 := exit_bound V 0 (by decide) hV
      have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
      rw [hw,exit_append]
      change (9+(a+1)%10+exitCarry V 0)/10=1
      rw [hm]
      omega
    · have hca0 : exitCarry A.reverse 1=0 := by
        rw [haeq] at hz
        omega
      have hw : window (A.reverse++[a]) 1 1 [9] [9] []=
          window A.reverse 1 1 [9] [9] []++[9] := by
        simpa only [haeq,hca0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using
          padded_window_append A.reverse a 1 9 9
      have hV : bounded (window A.reverse 1 1 [9] [9] []) := fun x hx => hW x (by
        rw [hw]
        exact List.mem_append_left [9] hx)
      have hone := ih hA hca0 hV
      simp only [hw,exit_append,exitCarry,hone,Nat.reduceAdd,Nat.reduceDiv]

theorem zero_prefix_nine_window_exit_one (P : List Nat)
    (hP : bounded P) (hzero : exitCarry P 1=0)
    (hW : bounded (window P 1 1 [9] [9] [])) :
    exitCarry (window P 1 1 [9] [9] []) 0=1 := by
  have hh := nine_window_reverse P.reverse
    (by simpa only [List.reverse_reverse] using hP)
    (by simpa only [List.reverse_reverse] using hzero)
    (by simpa only [List.reverse_reverse] using hW)
  simpa only [List.reverse_reverse] using hh

private def fourth (a c : Nat) : Nat := (a+c)%10+a%10

private theorem image3 (a c : Nat) (hq : (a+c)/10=1) :
    oddTail [a,4,2,9,14,10,5,2,5,5] c 2=
      [fourth a c,9,5,9,9,1,11,4,10,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,fourth]

private theorem zero_div_bound (a c : Nat) (h : (a+c)/10=0) : a≤9 := by omega

private theorem image4 (a c : Nat) (ha : a≤9) (hq : (a+c)/10=0) :
    evenTail [a,9,5,9,9,1,11,4,10,10] c 0 4=
      [9+a,14,14,18,10,3,6,5,2,5] := by
  have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hm]

private theorem zero_nine_select (a c : Nat)
    (h : (9+a+c)/10=0) : a=0 ∧ c=0 := by omega

private theorem image5 :
    oddTail [9,14,14,18,10,3,6,5,2] 0 5=
      [9,9,10,18,1,7,12,10,4,10] := by rfl

private theorem nine_one_select (c : Nat) (hc : c≤1)
    (h : (9+c)/10=1) : c=1 := by omega

private theorem image6 :
    evenTail [9,9,10,18,1,7,12,10,4] 1 1 0=
      [0,1,10,10,8,10,4,5,5] := by rfl

private theorem zero_cell_exit (c : Nat) (hc : c≤1) : (0+c)/10=0 :=
  Nat.div_eq_of_lt (by omega)


theorem phase3_four_correlated_carries_impossible
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (T P4 P5 P6 P7 : List Nat) (l7 : Nat) (hC3 : C 3=0)
    (hl7 : l7≤1) (hb7 : bounded (X 7))
    (h3 : X 3=T++[4,2,9,14,10,5,2,5,5]) (hc3 : exitCarry T (C 3)=1)
    (h4 : X 4=P4++[9,5,9,9,1,11,4,10,10]) (hc4 : exitCarry P4 (C 4)=0)
    (h5 : X 5=P5++[14,14,18,10,3,6,5,2]) (hc5 : exitCarry P5 (C 5)=0)
    (h6 : X 6=P6++[9,10,18,1,7,12,10,4]) (hc6 : exitCarry P6 (C 6)=1)
    (h7 : X 7=P7++[1,10,10,8,10,4,5]) (hc7 : exitCarry P7 l7=1) : False := by
  have hne : T≠[] := by
    intro ht
    have hh := hc3
    rw [ht,hC3] at hh
    change (0:Nat)=1 at hh
    exact (by decide : (0:Nat)≠1) hh
  rcases List.eq_nil_or_concat T with ht0|⟨S3,A,ht⟩
  · exact False.elim (hne ht0)
  · rw [List.concat_eq_append] at ht
    have hX3 : X 3=S3++[A,4,2,9,14,10,5,2,5,5] := by
      simpa only [ht,List.append_assoc,List.cons_append,List.nil_append] using h3
    have hAq : (A+exitCarry S3 (C 3))/10=1 := by
      have hh := hc3
      rw [ht,exit_append] at hh
      exact hh
    let F := fourth A (exitCarry S3 (C 3))
    obtain ⟨S4,hw3⟩ := odd_window_split S3 [A,4,2,9,14,10,5,2,5,5] (C 3) 2
    have hX4 : X 4=S4++[F,9,5,9,9,1,11,4,10,10] := by
      have hw := hW.window3
      rw [hX3] at hw
      have hh := hw3.symm.trans hw
      rw [image3 A (exitCarry S3 (C 3)) hAq] at hh
      have he : (S4++[F,9,5,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
        simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hP4 : P4=S4++[F] := by
      have hh : P4++[9,5,9,9,1,11,4,10,10]=(S4++[F])++[9,5,9,9,1,11,4,10,10] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using h4.symm.trans hX4
      exact List.append_cancel_right hh
    have hFq : (F+exitCarry S4 (C 4))/10=0 := by
      have hh := hc4
      rw [hP4,exit_append] at hh
      exact hh
    have hF : F≤9 := zero_div_bound F (exitCarry S4 (C 4)) hFq
    obtain ⟨S5,hw4⟩ := even_window_split S4 [9,5,9,9,1,11,4,10,10] F (C 4) 0 4 (J 4)
    have hX5 : X 5=S5++[9+F,14,14,18,10,3,6,5,2] := by
      have hw := hW.window4
      rw [hX4] at hw
      have hh := hw4.symm.trans hw
      rw [image4 F (exitCarry S4 (C 4)) hF hFq] at hh
      have he : (S5++[9+F,14,14,18,10,3,6,5,2])++[5]=X 5++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hP5 : P5=S5++[9+F] := by
      have hh : P5++[14,14,18,10,3,6,5,2]=(S5++[9+F])++[14,14,18,10,3,6,5,2] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using h5.symm.trans hX5
      exact List.append_cancel_right hh
    have hGq : (9+F+exitCarry S5 (C 5))/10=0 := by
      have hh := hc5
      rw [hP5,exit_append] at hh
      exact hh
    obtain ⟨hF0,hS50⟩ := zero_nine_select F (exitCarry S5 (C 5)) hGq
    have hX5' : X 5=S5++[9,14,14,18,10,3,6,5,2] := by
      simpa only [hF0,Nat.add_zero] using hX5
    obtain ⟨S6,hw5⟩ := odd_window_split S5 [9,14,14,18,10,3,6,5,2] (C 5) 5
    have hX6 : X 6=S6++[9,9,10,18,1,7,12,10,4] := by
      have hw := hW.window5
      rw [hX5'] at hw
      have hh := hw5.symm.trans hw
      rw [hS50,image5] at hh
      have he : (S6++[9,9,10,18,1,7,12,10,4])++[10]=X 6++[10] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hP6 : P6=S6++[9] := by
      have hh : P6++[9,10,18,1,7,12,10,4]=(S6++[9])++[9,10,18,1,7,12,10,4] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using h6.symm.trans hX6
      exact List.append_cancel_right hh
    have hS6c := prefix_bound X C J hW 6 (by decide)
      S6 [9,9,10,18,1,7,12,10,4] hX6
    have hHq : (9+exitCarry S6 (C 6))/10=1 := by
      have hh := hc6
      rw [hP6,exit_append] at hh
      exact hh
    have hS61 := nine_one_select (exitCarry S6 (C 6)) hS6c hHq
    obtain ⟨S7,hw6⟩ := even_window_split S6 [9,10,18,1,7,12,10,4] 9 (C 6) 1 0 (J 6)
    have hX7 : X 7=S7++[0,1,10,10,8,10,4,5] := by
      have hw := hW.window6
      rw [hX6] at hw
      have hs : window (S6++[9,9,10,18,1,7,12,10,4]) (C 6) 1
          [exitCarry (S6++[9,9,10,18,1,7,12,10,4]) (C 6)] [J 6] []=
          S7++evenTail [9,9,10,18,1,7,12,10,4] (exitCarry S6 (C 6)) 1 0 := by
        simpa only [Nat.zero_add] using hw6
      have hh := hs.symm.trans hw
      rw [hS61,image6] at hh
      have he : (S7++[0,1,10,10,8,10,4,5])++[5]=X 7++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hP7 : P7=S7++[0] := by
      have hh : P7++[1,10,10,8,10,4,5]=(S7++[0])++[1,10,10,8,10,4,5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using h7.symm.trans hX7
      exact List.append_cancel_right hh
    have hS7b : bounded S7 := fun x hx => hb7 x (by
      rw [hX7]
      exact List.mem_append_left [0,1,10,10,8,10,4,5] hx)
    have hS7c := exit_bound S7 l7 hl7 hS7b
    have hP7zero : exitCarry P7 l7=0 := by
      rw [hP7,exit_append]
      exact zero_cell_exit (exitCarry S7 l7) hS7c
    exact (by decide : (0:Nat)≠1) (hP7zero.symm.trans hc7)

#print axioms zero_prefix_nine_window_exit_one
#print axioms phase3_four_correlated_carries_impossible
end NeutralNineCap.EightBulkNineFifteenThirteenOpeningObstruction
