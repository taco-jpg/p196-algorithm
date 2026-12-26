import P196.N228RootSuffixCarry.Root114Windows

/-! A carry-one actual fourth prefix forces a zero seventh prefix through
the same fifth and sixth rows. The true reverse inlets are retained. -/
namespace NeutralNineCap.EightBulkFourthOneSeventhZero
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

private theorem odd_window_prefix (P S : List Nat) (l k : Nat) :
    window (P++S) l 0 [k+exitCarry (P++S) l] [] [k] =
      aligned P l (exitCarry S.reverse 0)++oddTail S (exitCarry P l) k := by
  rw [odd_window,aligned_append,exit_append]
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left]
  simp only [oddTail,List.append_assoc,Nat.two_mul,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem even_window_prefix (P A : List Nat) (a l h k j : Nat) :
    window (P++a::A) l h [k+exitCarry (P++a::A) l] [j] [] =
      window P l (exitCarry (a::A).reverse h) [(a+exitCarry P l)%10] [j] []++
        evenTail (a::A) (exitCarry P l) h k := by
  unfold window evenTail
  rw [digits_append,List.reverse_append,digits_append,List.reverse_append,exit_append]
  simp only [digits,List.drop_succ_cons,List.drop_zero,List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits P l++[(a+exitCarry P l)%10])
    (l₂ := [j]++(digits P.reverse (exitCarry (a::A).reverse h)).reverse)
    (l₁' := digits A ((a+exitCarry P l)/10)++[k+exitCarry (a::A) (exitCarry P l)])
    (l₂' := (digits (a::A).reverse h).reverse) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hz

private theorem aligned_last (U : List Nat) (m : Nat) :
    aligned (U++[m]) 0 0=
      aligned U 0 (m/10)++[(m+exitCarry U 0)%10+m%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem fourth_one_scalar (p c d : Nat)
    (hp : p≤18) (hc : c≤1) (hd : d≤1)
    (hpc : (p+c)/10=1) (hpd : ((p+1)%10+d)/10=1) :
    p=18 ∧ d=1 := by omega

private theorem seventeen_mod (c : Nat) (hc : c≤1) :
    (17+c)%10=7+c := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem last_seven_exit (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (7+c+d)/10=0 :=
  Nat.div_eq_of_lt (by omega)

private theorem fifth_last_nine (P4 U5 : List Nat)
    (hP4 : bounded P4) (hU5 : bounded U5)
    (hP4one : exitCarry P4 1=1)
    (hwindow : U5=window P4 1 1 [0] [9] [])
    (hU5one : exitCarry U5 0=1) :
    ∃ F : List Nat, U5=F++[9] ∧ exitCarry F 0=1 := by
  rcases List.eq_nil_or_concat P4 with hn|⟨E,p,hP4split⟩
  · have hz : exitCarry U5 0=0 := by
      rw [hwindow,hn]
      rfl
    exact False.elim ((by decide : (0:Nat)≠1) (hz.symm.trans hU5one))
  · rw [List.concat_eq_append] at hP4split
    have hp : p≤18 := hP4 p (by
      rw [hP4split]
      exact List.mem_append_right E (by simp))
    have hE : bounded E := fun x hx => hP4 x (by
      rw [hP4split]
      exact List.mem_append_left [p] hx)
    have hc : exitCarry E 1≤1 := exit_bound E 1 (by decide) hE
    let F := window E 1 ((p+1)/10) [(p+exitCarry E 1)%10] [9] []
    have hU5split : U5=F++[(p+1)%10] := by
      rw [hwindow,hP4split]
      simpa only [F,Nat.zero_add] using padded_window_append E p 1 0 9
    have hF : bounded F := fun x hx => hU5 x (by
      rw [hU5split]
      exact List.mem_append_left [(p+1)%10] hx)
    have hd : exitCarry F 0≤1 := exit_bound F 0 (by decide) hF
    have hpc : (p+exitCarry E 1)/10=1 := by
      simpa only [hP4split,exit_append,exitCarry] using hP4one
    have hpd : ((p+1)%10+exitCarry F 0)/10=1 := by
      simpa only [hU5split,exit_append,exitCarry] using hU5one
    have hs := fourth_one_scalar p (exitCarry E 1) (exitCarry F 0) hp hc hd hpc hpd
    have hlast : (p+1)%10=9 := by
      rw [hs.1]
      rfl
    exact ⟨F,by simpa only [hlast] using hU5split,hs.2⟩

private theorem image5 :
    oddTail [8,9,4,6,12,18,10,3,6,5,2] 1 5=
      [17,18,8,13,5,18,1,7,12,10,4,10] := rfl

private theorem image6 (c : Nat) (hc : c≤1) :
    evenTail [17,18,8,13,5,18,1,7,12,10,4] c 1 0=
      [17,17,12,9,14,10,8,10,4,5,5] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem actual_six_prefix
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (U5 U6 : List Nat) (hC5 : C 5=0)
    (h5 : X 5=U5++[8,9,4,6,12,18,10,3,6,5,2])
    (hU5one : exitCarry U5 0=1)
    (h6 : X 6=U6++[17,18,8,13,5,18,1,7,12,10,4]) :
    U6=aligned U5 0 0 := by
  have hs := odd_window_prefix U5 [8,9,4,6,12,18,10,3,6,5,2] (C 5) 5
  have hw := hW.window5
  rw [h5] at hw
  have hh := hs.symm.trans hw
  have hr : exitCarry [8,9,4,6,12,18,10,3,6,5,2].reverse 0=0 := rfl
  rw [hC5,hr,hU5one,image5] at hh
  have he :
      (aligned U5 0 0++[17,18,8,13,5,18,1,7,12,10,4])++[10]=
        (U6++[17,18,8,13,5,18,1,7,12,10,4])++[10] := by
    simpa only [h6,List.append_assoc,List.cons_append,List.nil_append] using hh
  exact (List.append_cancel_right (List.append_cancel_right he)).symm

private theorem actual_seven_prefix
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (U6 U7 : List Nat) (hC6 : C 6=1)
    (h6 : X 6=U6++[17,18,8,13,5,18,1,7,12,10,4])
    (h7 : X 7=U7++[17,17,12,9,14,10,8,10,4,5]) :
    U7=window U6 1 1 [(17+exitCarry U6 1)%10] [J 6] [] := by
  have hU6 : bounded U6 := fun x hx => hW.source_bounded 6 (by decide) x (by
    rw [h6]
    exact List.mem_append_left _ hx)
  have hc6 : exitCarry U6 1≤1 := exit_bound U6 1 (by decide) hU6
  have hs := even_window_prefix U6 [18,8,13,5,18,1,7,12,10,4] 17 (C 6) 1 0 (J 6)
  simp only [Nat.zero_add] at hs
  have hw := hW.window6
  rw [h6] at hw
  have hh := hs.symm.trans hw
  have hr : exitCarry [17,18,8,13,5,18,1,7,12,10,4].reverse 1=1 := rfl
  rw [hC6,hr,image6 (exitCarry U6 1) hc6] at hh
  have he :
      (window U6 1 1 [(17+exitCarry U6 1)%10] [J 6] []++
        [17,17,12,9,14,10,8,10,4,5])++[5]=
      (U7++[17,17,12,9,14,10,8,10,4,5])++[5] := by
    simpa only [h7,List.append_assoc,List.cons_append,List.nil_append] using hh
  exact (List.append_cancel_right (List.append_cancel_right he)).symm

theorem fourth_one_forces_seventh_zero
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (P4 U5 U6 U7 : List Nat) (hP4 : bounded P4)
    (hP4one : exitCarry P4 1=1)
    (hU5window : U5=window P4 1 1 [0] [9] [])
    (hU5one : exitCarry U5 0=1) (hC5 : C 5=0) (hC6 : C 6=1)
    (h5 : X 5=U5++[8,9,4,6,12,18,10,3,6,5,2])
    (h6 : X 6=U6++[17,18,8,13,5,18,1,7,12,10,4])
    (h7 : X 7=U7++[17,17,12,9,14,10,8,10,4,5])
    (hU7 : bounded U7) :
    exitCarry U7 0=0 := by
  have hU5 : bounded U5 := fun x hx => hW.source_bounded 5 (by decide) x (by
    rw [h5]
    exact List.mem_append_left _ hx)
  have hU6 : bounded U6 := fun x hx => hW.source_bounded 6 (by decide) x (by
    rw [h6]
    exact List.mem_append_left _ hx)
  obtain ⟨F,hU5split,hFone⟩ := fifth_last_nine P4 U5 hP4 hU5 hP4one hU5window hU5one
  have hU6row := actual_six_prefix X C J hW U5 U6 hC5 h5 hU5one h6
  let K := aligned F 0 0
  have hU6split : U6=K++[9] := by
    rw [hU6row,hU5split,aligned_last]
    simp only [K,hFone,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,Nat.zero_add]
  have hU7row := actual_seven_prefix X C J hW U6 U7 hC6 h6 h7
  let c6 := exitCarry U6 1
  have hc6 : c6≤1 := exit_bound U6 1 (by decide) hU6
  have hmod := seventeen_mod c6 hc6
  let G := window K 1 1 [(9+exitCarry K 1)%10] [J 6] []
  have hU7split : U7=G++[7+c6] := by
    have hh : U7=window U6 1 1 [(17+c6)%10] [J 6] [] := hU7row
    rw [hU6split,padded_window_append] at hh
    simpa only [G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hmod] using hh
  have hG : bounded G := fun x hx => hU7 x (by
    rw [hU7split]
    exact List.mem_append_left [7+c6] hx)
  have hcG : exitCarry G 0≤1 := exit_bound G 0 (by decide) hG
  calc
    exitCarry U7 0=(7+c6+exitCarry G 0)/10 := by
      rw [hU7split,exit_append]
      rfl
    _=0 := last_seven_exit c6 (exitCarry G 0) hc6 hcG

#print axioms fourth_one_forces_seventh_zero
end NeutralNineCap.EightBulkFourthOneSeventhZero
