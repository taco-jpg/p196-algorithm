import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge
import P196.UniformCapGluing.Core

/-! The exact window0 of a zero before(15,13) has a final prefix cell
at most10. Its carry1 continuation cannot give the same phase3 carry1. -/
namespace NeutralNineCap.EightBulkZeroFifteenThirteenOpeningObstruction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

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

private theorem full_zero_window (P : List Nat) (hc : exitCarry P 1≤1) :
    window (P++[0,15,13,6,11,10,5,5,5,1,4]) 1 1
      [exitCarry (P++[0,15,13,6,11,10,5,5,5,1,4]) 1] [9] [] =
      window P 1 0 [exitCarry P 1] [9] []++[6,10,10,8,3,6,10,10,6,5,5] := by
  have hx : exitCarry (P++[0,15,13,6,11,10,5,5,5,1,4]) 1=0 := by
    rcases bit (exitCarry P 1) hc with he|he <;> simp [exit_append,he,exitCarry]
  have hlo : digits (P++[0,15,13,6,11,10,5,5,5,1,4]) 1=
      digits P 1++[exitCarry P 1,5,4,7,1,1,6,5,5,1,4] := by
    rcases bit (exitCarry P 1) hc with he|he <;> simp [digits_append,he,digits]
  have hhi : (digits (P++[0,15,13,6,11,10,5,5,5,1,4]).reverse 1).reverse=
      (digits P.reverse 0).reverse++[1,6,3,7,2,0,5,5,5,1,5] := by
    simp [List.reverse_append,digits_append,exitCarry,digits]
  have hz := N76UniformCapGluing.zip_uniform_join
    (digits P 1++[exitCarry P 1]) ([9]++(digits P.reverse 0).reverse)
    [5,4,7,1,1,6,5,5,1,4,0] [1,6,3,7,2,0,5,5,5,1,5] 0 0
    (by simp [digits_length,Nat.add_comm])
  have hz' : List.zipWith (·+·)
      (digits P 1++[exitCarry P 1,5,4,7,1,1,6,5,5,1,4,0])
      ([9]++((digits P.reverse 0).reverse++[1,6,3,7,2,0,5,5,5,1,5])) =
      window P 1 0 [exitCarry P 1] [9] []++[6,10,10,8,3,6,10,10,6,5,5] := by
    simpa [window,List.append_assoc] using hz
  simpa only [window,hx,hlo,hhi,List.append_nil,
    List.append_assoc,List.cons_append,List.nil_append] using hz'

private theorem window_last (P : List Nat) (d : Nat) (hd : d≤1) :
    ∃ S : List Nat, ∃ a : Nat,
      window P 1 0 [d] [9] []=S++[a] ∧ a≤10 := by
  rcases List.eq_nil_or_concat P with hp|⟨Q,q,hP⟩
  · rw [hp]
    exact ⟨[],d+9,rfl,by omega⟩
  · rw [List.concat_eq_append] at hP
    let S := window Q 1 (q/10) [(q+exitCarry Q 1)%10] [9] []
    refine ⟨S,d+q%10,?_,?_⟩
    · rw [hP]
      simpa only [S,Nat.add_zero] using padded_window_append Q q 0 d 9
    · have hm := Nat.mod_lt q (by decide : 0<10)
      omega

private theorem leading_options (a c : Nat) (ha : a≤10) (hc : c≤1)
    (h : (a+c)/10=1) : (a=9 ∧ c=1) ∨ a=10 := by omega

private def second_head (a c : Nat) : Nat := (a+c)%10+a%10
private def third_head (a c : Nat) : Nat := 4+(a+c)/10+(a+1)%10

private theorem image1 (a c : Nat) (hc : c≤1) (ha : (a=9 ∧ c=1) ∨ a=10) :
    oddTail [a,6,10,10,8,3,6,10,10,6,5] c 5=
      [second_head a c,14,1,1,17,6,13,1,1,13,10,10] := by
  rcases ha with ⟨rfl,rfl⟩|rfl
  · rfl
  · rcases bit c hc with rfl|rfl <;> rfl

private theorem second_options (a c : Nat) (hc : c≤1)
    (ha : (a=9 ∧ c=1) ∨ a=10) :
    second_head a c=0 ∨ second_head a c=1 ∨ second_head a c=9 := by
  rcases ha with ⟨rfl,rfl⟩|rfl
  · decide
  · rcases bit c hc with rfl|rfl <;> decide

private theorem image2 (a c : Nat) (ha : a=0 ∨ a=1 ∨ a=9) (hc : c≤1) :
    evenTail [a,14,1,1,17,6,13,1,1,13,10] c 1 0=
      [third_head a c,6,2,9,14,10,5,2,5,5,2] := by
  rcases ha with rfl|rfl|rfl <;> rcases bit c hc with rfl|rfl <;> rfl

private theorem third_bound (a c : Nat) (ha : a=0 ∨ a=1 ∨ a=9) (hc : c≤1) :
    third_head a c≤6 := by
  rcases ha with rfl|rfl|rfl <;> rcases bit c hc with rfl|rfl <;> decide

private theorem small_exit_zero (a c : Nat) (ha : a≤6) (hc : c≤1) :
    (a+c)/10=0 := Nat.div_eq_of_lt (by omega)


theorem zero_fifteen_thirteen_opening_impossible
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (P U1 T : List Nat) (hC0 : C 0=1) (hJ0 : J 0=9)
    (hroot : X 0=P++[0,15,13,6,11,10,5,5,5,1,4])
    (hrow1 : X 1=U1++[6,10,10,8,3,6,10,10,6,5])
    (hcarry1 : exitCarry U1 (C 1)=1)
    (hrow3 : X 3=T++[6,2,9,14,10,5,2,5,5])
    (hcarry3 : exitCarry T (C 3)=1) : False := by
  have hd : exitCarry P 1≤1 := by
    simpa only [hC0] using
      prefix_bound X C J hW 0 (by decide) P [0,15,13,6,11,10,5,5,5,1,4] hroot
  let U := window P 1 0 [exitCarry P 1] [9] []
  have hrow1U : X 1=U++[6,10,10,8,3,6,10,10,6,5] := by
    have hw := hW.window0
    rw [hroot,hC0,hJ0,full_zero_window P hd] at hw
    have hh : (U++[6,10,10,8,3,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [U,List.append_assoc,List.cons_append,List.nil_append] using hw
    exact (List.append_cancel_right hh).symm
  have hU : U1=U := List.append_cancel_right (hrow1.symm.trans hrow1U)
  obtain ⟨S1,A,hUA,hA⟩ := window_last P (exitCarry P 1) hd
  have hU1 : U1=S1++[A] := hU.trans hUA
  have hX1 : X 1=S1++[A,6,10,10,8,3,6,10,10,6,5] := by
    simpa only [hU1,List.append_assoc,List.cons_append,List.nil_append] using hrow1
  have hc1 := prefix_bound X C J hW 1 (by decide)
    S1 [A,6,10,10,8,3,6,10,10,6,5] hX1
  have hAcarry : (A+exitCarry S1 (C 1))/10=1 := by
    have hh := hcarry1
    rw [hU1,exit_append] at hh
    exact hh
  have hoptions := leading_options A (exitCarry S1 (C 1)) hA hc1 hAcarry
  let B := second_head A (exitCarry S1 (C 1))
  obtain ⟨S2,hw1⟩ := odd_window_split S1 [A,6,10,10,8,3,6,10,10,6,5] (C 1) 5
  have hX2 : X 2=S2++[B,14,1,1,17,6,13,1,1,13,10] := by
    have hw := hW.window1
    rw [hX1] at hw
    have hh := hw1.symm.trans hw
    rw [image1 A (exitCarry S1 (C 1)) hc1 hoptions] at hh
    have hc : (S2++[B,14,1,1,17,6,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hc).symm
  have hB : B=0 ∨ B=1 ∨ B=9 :=
    second_options A (exitCarry S1 (C 1)) hc1 hoptions
  have hc2 := prefix_bound X C J hW 2 (by decide)
    S2 [B,14,1,1,17,6,13,1,1,13,10] hX2
  let E := third_head B (exitCarry S2 (C 2))
  obtain ⟨S3,hw2⟩ := even_window_split S2 [14,1,1,17,6,13,1,1,13,10] B (C 2) 1 0 (J 2)
  have hX3 : X 3=S3++[E,6,2,9,14,10,5,2,5,5] := by
    have hw := hW.window2
    rw [hX2] at hw
    have hs : window (S2++[B,14,1,1,17,6,13,1,1,13,10]) (C 2) 1
        [exitCarry (S2++[B,14,1,1,17,6,13,1,1,13,10]) (C 2)] [J 2] []=
        S3++evenTail [B,14,1,1,17,6,13,1,1,13,10] (exitCarry S2 (C 2)) 1 0 := by
      simpa only [Nat.zero_add] using hw2
    have hh := hs.symm.trans hw
    rw [image2 B (exitCarry S2 (C 2)) hB hc2] at hh
    have hc : (S3++[E,6,2,9,14,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hc).symm
  have hE : E≤6 := third_bound B (exitCarry S2 (C 2)) hB hc2
  have hT : T=S3++[E] := by
    have hh : T++[6,2,9,14,10,5,2,5,5]=(S3++[E])++[6,2,9,14,10,5,2,5,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow3.symm.trans hX3
    exact List.append_cancel_right hh
  have hc3 := prefix_bound X C J hW 3 (by decide)
    S3 [E,6,2,9,14,10,5,2,5,5] hX3
  have hzero : exitCarry T (C 3)=0 := by
    rw [hT,exit_append]
    exact small_exit_zero E (exitCarry S3 (C 3)) hE hc3
  exact (by decide : (0:Nat)≠1) (hzero.symm.trans hcarry3)

#print axioms zero_fifteen_thirteen_opening_impossible
end NeutralNineCap.EightBulkZeroFifteenThirteenOpeningObstruction
