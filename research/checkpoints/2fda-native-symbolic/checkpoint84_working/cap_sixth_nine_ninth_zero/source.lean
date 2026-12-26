import P196.N228RootSuffixCarry.Root114Windows

/-! Preserve the genuine crop7 reverse inlet1 while transporting an actual
last-nine phase6 prefix to the same phase9 prefix. The result records the
forced ninth carry0; it assumes no independent choice of prefix carries. -/
namespace NeutralNineCap.EightBulkSixthNineNinthZero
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

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem aligned_last_one (U : List Nat) (m : Nat) :
    aligned (U++[m]) 0 1=
      aligned U 0 ((m+1)/10)++[(m+exitCarry U 0)%10+(m+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem strip_zero_last (A X : List Nat) (d : Nat) (hd : 0<d)
    (h : A++[d]=[0]++X) :
    ∃ T : List Nat, X=T++[d] ∧ A=[0]++T := by
  have hne : X≠[] := by
    intro hn
    have he : A++[d]=[]++[0] := by
      simpa only [hn,List.append_nil,List.nil_append] using h
    exact (Nat.ne_of_gt hd) (last_cell_eq A [] d 0 he)
  rcases List.eq_nil_or_concat X with hn|⟨T,z,hX⟩
  · exact False.elim (hne hn)
  rw [List.concat_eq_append] at hX
  have hz : z=d := by
    have he : A++[d]=([0]++T)++[z] := by
      simpa only [hX,List.append_assoc] using h
    exact (last_cell_eq A ([0]++T) d z he).symm
  have hX' : X=T++[d] := by
    simpa only [hz] using hX
  have hA : A=[0]++T := by
    have he : A++[d]=([0]++T)++[d] := by
      simpa only [hX',List.append_assoc] using h
    exact List.append_cancel_right he
  exact ⟨T,hX',hA⟩

private theorem fifteen_mod (c : Nat) (hc : c≤1) :
    (15+c)%10=5+c := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem small_last_exit (c q : Nat) (hc : c≤1) (hq : q≤1) :
    (5+c+q)/10=0 := by
  apply Nat.div_eq_of_lt
  omega

private theorem crop_last_scalar (c q : Nat) (hc : c≤1) (hq : q≤1) :
    (5+c+1)/10=0 ∧
    (5+c+q)%10+(5+c+1)%10=11+2*c+q ∧
    11≤11+2*c+q ∧ 11+2*c+q≤14 := by
  rcases bit c hc with rfl|rfl <;>
    rcases bit q hq with rfl|rfl <;> decide

private theorem eleven_to_fourteen_carry (d q : Nat)
    (hlo : 11≤d) (hhi : d≤14) (hq : q≤1) : (d+q)/10=1 := by
  have hd : d=11 ∨ d=12 ∨ d=13 ∨ d=14 := by omega
  rcases hd with rfl|rfl|rfl|rfl <;>
    rcases bit q hq with rfl|rfl <;> rfl

private theorem ninth_last_scalar (d : Nat) (hlo : 11≤d) (hhi : d≤14) :
    (d+1)/10=1 ∧ 2+(d+1)%10=d-7 := by
  have hd : d=11 ∨ d=12 ∨ d=13 ∨ d=14 := by omega
  rcases hd with rfl|rfl|rfl|rfl <;> decide

private theorem ninth_last_exit (d q : Nat)
    (hhi : d≤14) (hq : q≤1) : (d-7+q)/10=0 := by
  apply Nat.div_eq_of_lt
  omega

private theorem image6 (c : Nat) (hc : c≤1) :
    evenTail [15,18,8,13,5,18,1,7,12,10,4] c 1 0=
      [15,17,12,9,14,10,8,10,4,5,5] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem image8 (c : Nat) (hc : c≤1) :
    evenTail [11,16,6,0,10,1,18,0,9,10,10] c 0 4=
      [9,13,6,1,2,10,9,10,0,2,5] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem actual_seven_prefix
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (U6 U7 : List Nat) (hC6 : C 6=1)
    (h6 : X 6=U6++[15,18,8,13,5,18,1,7,12,10,4])
    (h7 : X 7=U7++[15,17,12,9,14,10,8,10,4,5]) :
    U7=window U6 1 1 [(15+exitCarry U6 1)%10] [J 6] [] := by
  have hU6 : bounded U6 := fun x hx => hW.source_bounded 6 (by decide) x (by
    rw [h6]
    exact List.mem_append_left _ hx)
  have hc6 : exitCarry U6 1≤1 := exit_bound U6 1 (by decide) hU6
  have hs := even_window_prefix U6 [18,8,13,5,18,1,7,12,10,4] 15 (C 6) 1 0 (J 6)
  simp only [Nat.zero_add] at hs
  have hw := hW.window6
  rw [h6] at hw
  have hh := hs.symm.trans hw
  have hr : exitCarry [15,18,8,13,5,18,1,7,12,10,4].reverse 1=1 := rfl
  rw [hC6,hr,image6 (exitCarry U6 1) hc6] at hh
  have he :
      (window U6 1 1 [(15+exitCarry U6 1)%10] [J 6] []++
        [15,17,12,9,14,10,8,10,4,5])++[5]=
      (U7++[15,17,12,9,14,10,8,10,4,5])++[5] := by
    simpa only [h7,List.append_assoc,List.cons_append,List.nil_append] using hh
  exact (List.append_cancel_right (List.append_cancel_right he)).symm

private theorem actual_nine_prefix
    (X : Nat → List Nat) (U8 V9 : List Nat) (j8 : Nat)
    (hU8 : bounded U8)
    (h8 : X 8=U8++[11,16,6,0,10,1,18,0,9,10,10])
    (h9 : X 9=V9++[9,13,6,1,2,10,9,10,0,2])
    (hw8 : window (X 8) 1 0 [4+exitCarry (X 8) 1] [j8] []=X 9++[5]) :
    V9=window U8 1 1 [(11+exitCarry U8 1)%10] [j8] [] := by
  have hc8 : exitCarry U8 1≤1 := exit_bound U8 1 (by decide) hU8
  have hs := even_window_prefix U8 [16,6,0,10,1,18,0,9,10,10] 11 1 0 4 j8
  have hw := hw8
  rw [h8] at hw
  have hh := hs.symm.trans hw
  have hr : exitCarry [11,16,6,0,10,1,18,0,9,10,10].reverse 0=1 := rfl
  rw [hr,image8 (exitCarry U8 1) hc8] at hh
  have he :
      (window U8 1 1 [(11+exitCarry U8 1)%10] [j8] []++
        [9,13,6,1,2,10,9,10,0,2])++[5]=
      (V9++[9,13,6,1,2,10,9,10,0,2])++[5] := by
    simpa only [h9,List.append_assoc,List.cons_append,List.nil_append] using hh
  exact (List.append_cancel_right (List.append_cancel_right he)).symm

theorem sixth_nine_forces_ninth_zero
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (K U6 U7 U8 V9 : List Nat) (j8 B a : Nat)
    (hC6 : C 6=1) (hU6split : U6=K++[9])
    (h6 : X 6=U6++[15,18,8,13,5,18,1,7,12,10,4])
    (h7 : X 7=U7++[15,17,12,9,14,10,8,10,4,5])
    (hU7 : bounded U7) (hU8 : bounded U8) (hV9 : bounded V9)
    (hcrop : aligned U7 0 1=[0]++U8)
    (hB : B=30+exitCarry U7 0-19) (ha : a=B-2)
    (h8 : X 8=U8++[B,16,6,0,10,1,18,0,9,10,10])
    (h9 : X 9=V9++[a,13,6,1,2,10,9,10,0,2])
    (hw8 : window (X 8) 1 0 [4+exitCarry (X 8) 1] [j8] []=X 9++[5]) :
    exitCarry U7 0=0 ∧ B=11 ∧ a=9 ∧ exitCarry V9 0=0 := by
  have hU6 : bounded U6 := fun x hx => hW.source_bounded 6 (by decide) x (by
    rw [h6]
    exact List.mem_append_left _ hx)
  have hU7row := actual_seven_prefix X C J hW U6 U7 hC6 h6 h7
  let c6 := exitCarry U6 1
  have hc6 : c6≤1 := exit_bound U6 1 (by decide) hU6
  have hmod := fifteen_mod c6 hc6
  let G := window K 1 1 [(9+exitCarry K 1)%10] [J 6] []
  have hU7split : U7=G++[5+c6] := by
    have hh : U7=window U6 1 1 [(15+c6)%10] [J 6] [] := hU7row
    rw [hU6split,padded_window_append] at hh
    simpa only [G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hmod] using hh
  have hG : bounded G := fun x hx => hU7 x (by
    rw [hU7split]
    exact List.mem_append_left [5+c6] hx)
  have hcG : exitCarry G 0≤1 := exit_bound G 0 (by decide) hG
  have hzero7 : exitCarry U7 0=0 := by
    calc
      exitCarry U7 0=(5+c6+exitCarry G 0)/10 := by
        rw [hU7split,exit_append]
        rfl
      _=0 := small_last_exit c6 (exitCarry G 0) hc6 hcG
  have hB11 : B=11 := by
    simpa only [hzero7,Nat.add_zero,Nat.reduceSub] using hB
  have ha9 : a=9 := by
    simpa only [hB11,Nat.reduceSub] using ha
  have hscalar := crop_last_scalar c6 (exitCarry G 0) hc6 hcG
  let d := 11+2*c6+exitCarry G 0
  have hdlo : 11≤d := hscalar.2.2.1
  have hdhi : d≤14 := hscalar.2.2.2
  have hcroplast : aligned G 0 0++[d]=[0]++U8 := by
    have hh := hcrop
    rw [hU7split,aligned_last_one] at hh
    simpa only [hscalar.1,hscalar.2.1] using hh
  obtain ⟨T,hU8split,_hGcrop⟩ := strip_zero_last
    (aligned G 0 0) U8 d (Nat.lt_of_lt_of_le (by decide : 0<11) hdlo) hcroplast
  have hT : bounded T := fun x hx => hU8 x (by
    rw [hU8split]
    exact List.mem_append_left [d] hx)
  have hcT : exitCarry T 1≤1 := exit_bound T 1 (by decide) hT
  have hU8one : exitCarry U8 1=1 := by
    calc
      exitCarry U8 1=(d+exitCarry T 1)/10 := by
        rw [hU8split,exit_append]
        rfl
      _=1 := eleven_to_fourteen_carry d (exitCarry T 1) hdlo hdhi hcT
  have hrow8 : X 8=U8++[11,16,6,0,10,1,18,0,9,10,10] := by
    simpa only [hB11] using h8
  have hrow9 : X 9=V9++[9,13,6,1,2,10,9,10,0,2] := by
    simpa only [ha9] using h9
  have hV9row := actual_nine_prefix X U8 V9 j8 hU8 hrow8 hrow9 hw8
  have htail := ninth_last_scalar d hdlo hdhi
  let M := window T 1 1 [(d+exitCarry T 1)%10] [j8] []
  have hV9split : V9=M++[d-7] := by
    have hh : V9=window U8 1 1 [2] [j8] [] := by
      simpa only [hU8one,Nat.reduceAdd,Nat.reduceMod] using hV9row
    rw [hU8split,padded_window_append] at hh
    simpa only [M,htail.1,htail.2] using hh
  have hM : bounded M := fun x hx => hV9 x (by
    rw [hV9split]
    exact List.mem_append_left [d-7] hx)
  have hcM : exitCarry M 0≤1 := exit_bound M 0 (by decide) hM
  have hzero9 : exitCarry V9 0=0 := by
    calc
      exitCarry V9 0=(d-7+exitCarry M 0)/10 := by
        rw [hV9split,exit_append]
        rfl
      _=0 := ninth_last_exit d (exitCarry M 0) hdhi hcM
  exact ⟨hzero7,hB11,ha9,hzero9⟩

#print axioms sixth_nine_forces_ninth_zero
end NeutralNineCap.EightBulkSixthNineNinthZero
