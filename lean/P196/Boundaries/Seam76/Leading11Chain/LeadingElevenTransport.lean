import P196.Boundaries.Seam76.Leading11Chain.LeadingElevenPrefix

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

theorem phase10_prefix_5171216 (n : Nat) (F : List Nat)
    (hn0 : 14≤n) (hn1 : n≤17) (hF : ∀ x ∈ F, x≤18) :
    ∃ G m, 12≤m ∧ m≤15 ∧
      nextSeam 10 ([5,17,12,16,n] ++ F)=[11,13,11,10,m] ++ G := by
  let e := (norm 10 F.reverse 1).2
  let c := (norm 10 F 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) F.reverse 1
    (fun x hx => hF x (List.mem_reverse.mp hx)) (by decide)
  have nd : (n+1)/10=1 := by omega
  have nm : (n+1)%10=n-9 := by omega
  have ed : (n+e)/10=1 := by omega
  have hf := frames_checked ⟨10,by decide⟩
  have hl : lowInlet 10=0 := congrArg Frame.lowIn hf
  have hi : highInlet 10 0=1 := congrArg Frame.highIn hf
  have hm : seamMove 10=0 := congrArg Frame.move hf
  have hp : highLeft 10 0=[6] := congrArg Frame.highLeft0 hf
  have hlo : seamLow 10 ([5,17,12,16,n] ++ F)=
      ([5,7,3,7,n-9] ++ (norm 10 F 1).1,c) := by
    simp [seamLow,hl,norm,nd,nm,c]
  have hhi : seamHigh 10 ([5,17,12,16,n] ++ F)=
      ((norm 10 F.reverse 1).1 ++ [(n+e)%10,7,3,8,6],0) := by
    simp only [seamHigh,hi,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 F.reverse 1).1 ++ (norm 10 [n,16,12,17,5] e).1,
      (norm 10 [n,16,12,17,5] e).2)=_
    simp [norm,ed]
  let R := List.zipWith (· + ·) ((norm 10 F 1).1 ++ lowHead 10 c)
    ((n+e)%10 :: ((norm 10 F.reverse 1).1.reverse ++ highRight 10 c))
  have hw : middleWindow 10 ([5,17,12,16,n] ++ F)=[11,13,11,10,n-2] ++ R := by
    unfold middleWindow middleOut
    rw [hlo,hhi]
    simp only [Prod.fst,Prod.snd,hp,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.cons_append,List.nil_append,List.zipWith_cons_cons]
    change [11,13,11,10,n-9+7] ++ R=[11,13,11,10,n-2] ++ R
    rw [show n-9+7=n-2 by omega]
  refine ⟨R.take F.length,n-2,by omega,by omega,?_⟩
  unfold nextSeam
  rw [hm,hw]
  simp only [List.drop_zero,List.cons_append,List.nil_append,List.length_cons,List.take_succ_cons]

theorem phase11_prefix_11131110 (m : Nat) (G : List Nat)
    (hm0 : 12≤m) (hm1 : m≤15) (hG : ∀ x ∈ G, x≤18) :
    ∃ H, oddNineOut ([11,13,11,10,m] ++ G)=[4,8,4,2] ++ H := by
  let e := (norm 10 G.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) G.reverse 0
    (fun x hx => hG x (List.mem_reverse.mp hx)) (by decide)
  have md : (m+1)/10=1 := by omega
  have ed : (m+e)/10=1 := by omega
  have hlo : norm 10 ([11,13,11,10,m] ++ G) 1=
      ([2,4,2,1,(m+1)%10] ++ (norm 10 G 1).1,(norm 10 G 1).2) := by
    simp [norm,md]
  have hhi : norm 10 ([11,13,11,10,m] ++ G).reverse 0=
      ((norm 10 G.reverse 0).1 ++ [(m+e)%10,1,2,4,2],1) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 G.reverse 0).1 ++ (norm 10 [m,10,11,13,11] e).1,
      (norm 10 [m,10,11,13,11] e).2)=_
    simp [norm,ed]
  refine ⟨((m+1)%10+(m+e)%10) :: List.zipWith (· + ·)
    (norm 10 G 1).1 (norm 10 G.reverse 0).1.reverse,?_⟩
  unfold oddNineOut
  rw [hlo,hhi]
  simp [List.reverse_append]

theorem phase12_prefix_4842 (H : List Nat) (hH : ∀ x ∈ H, x≤18) :
    ∃ I, nextSeam 12 ([4,8,4,2] ++ H)=[6,12,12,6] ++ I := by
  let e := (norm 10 H.reverse 1).2
  let c := (norm 10 H 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) H.reverse 1
    (fun x hx => hH x (List.mem_reverse.mp hx)) (by decide)
  have ed : (2+e)/10=0 := by omega
  have em : (2+e)%10=2+e := by omega
  have hf := frames_checked ⟨12,by decide⟩
  have hl : lowInlet 12=0 := congrArg Frame.lowIn hf
  have hi : highInlet 12 0=1 := congrArg Frame.highIn hf
  have hm : seamMove 12=0 := congrArg Frame.move hf
  have hp : highLeft 12 0=[2] := congrArg Frame.highLeft0 hf
  have hlo : seamLow 12 ([4,8,4,2] ++ H)=
      ([4,8,4,2] ++ (norm 10 H 0).1,c) := by
    simp [seamLow,hl,norm,c]
  have hhi : seamHigh 12 ([4,8,4,2] ++ H)=
      ((norm 10 H.reverse 1).1 ++ [2+e,4,8,4],0) := by
    simp only [seamHigh,hi,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 H.reverse 1).1 ++ (norm 10 [2,4,8,4] e).1,
      (norm 10 [2,4,8,4] e).2)=_
    simp [norm,ed,em]
  let R := List.zipWith (· + ·) ((norm 10 H 0).1 ++ lowHead 12 c)
    ((2+e) :: ((norm 10 H.reverse 1).1.reverse ++ highRight 12 c))
  have hw : middleWindow 12 ([4,8,4,2] ++ H)=[6,12,12,6] ++ R := by
    unfold middleWindow middleOut
    rw [hlo,hhi]
    simp [hp,R,List.reverse_append]
  refine ⟨R.take H.length,?_⟩
  unfold nextSeam
  rw [hm,hw]
  simp only [List.drop_zero,List.cons_append,List.nil_append,List.length_cons,List.take_succ_cons]

theorem phase13_prefix_612126 (I : List Nat) (hI : ∀ x ∈ I, x≤18) :
    ∃ J, oddThirteenOut ([6,12,12,6] ++ I)=[13,5,5] ++ J := by
  let e := (norm 10 I.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) I.reverse 0
    (fun x hx => hI x (List.mem_reverse.mp hx)) (by decide)
  have ed : (6+e)/10=0 := by omega
  have em : (6+e)%10=6+e := by omega
  have hlo : norm 10 ([6,12,12,6] ++ I) 0=
      ([6,2,3,7] ++ (norm 10 I 0).1,(norm 10 I 0).2) := rfl
  have hhi : norm 10 ([6,12,12,6] ++ I).reverse 0=
      ((norm 10 I.reverse 0).1 ++ [6+e,2,3,7],0) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 I.reverse 0).1 ++ (norm 10 [6,12,12,6] e).1,
      (norm 10 [6,12,12,6] e).2)=_
    simp [norm,ed,em]
  refine ⟨(7+(6+e)) :: List.zipWith (· + ·)
    (norm 10 I 0).1 (norm 10 I.reverse 0).1.reverse,?_⟩
  unfold oddThirteenOut
  rw [hlo,hhi]
  simp [List.reverse_append]

theorem phase14_prefix_1355 (J : List Nat) (hJ : ∀ x ∈ J, x≤18) :
    ∃ A, (∀ x ∈ A, x≤18) ∧ nextSeam 14 ([13,5,5] ++ J)=[11,9,10] ++ A := by
  let e := (norm 10 J.reverse 0).2
  let c := (norm 10 J 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) J.reverse 0
    (fun x hx => hJ x (List.mem_reverse.mp hx)) (by decide)
  have hc : c≤1 := norm_carry_le_one 10 (by decide) J 0 hJ (by decide)
  have ed : (5+e)/10=0 := by omega
  have em : (5+e)%10=5+e := by omega
  have hf := frames_checked ⟨14,by decide⟩
  have hl : lowInlet 14=0 := congrArg Frame.lowIn hf
  have hi : highInlet 14 0=0 := congrArg Frame.highIn hf
  have hm : seamMove 14=0 := congrArg Frame.move hf
  have hp : highLeft 14 1=[8] := congrArg Frame.highLeft1 hf
  have hlo : seamLow 14 ([13,5,5] ++ J)=
      ([3,6,5] ++ (norm 10 J 0).1,c) := by
    simp [seamLow,hl,norm,c]
  have hhi : seamHigh 14 ([13,5,5] ++ J)=
      ((norm 10 J.reverse 0).1 ++ [5+e,5,3],1) := by
    simp only [seamHigh,hi,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 J.reverse 0).1 ++ (norm 10 [5,5,13] e).1,
      (norm 10 [5,5,13] e).2)=_
    simp [norm,ed,em]
  have c01 : c=0 ∨ c=1 := by omega
  have lh : lowHead 14 c=[4+c] := by
    rcases c01 with h0 | h1
    · simpa only [h0] using congrArg Frame.lowHead0 hf
    · simpa only [h1] using congrArg Frame.lowHead1 hf
  have rh : highRight 14 c=[] := by
    rcases c01 with h0 | h1
    · simpa only [h0] using congrArg Frame.highRight0 hf
    · simpa only [h1] using congrArg Frame.highRight1 hf
  let L := (norm 10 J 0).1 ++ [4+c]
  let H := (5+e) :: (norm 10 J.reverse 0).1.reverse
  let R := List.zipWith (· + ·) L H
  have hL : ∀ x ∈ L, x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) J 0 x hx
    · have := List.mem_singleton.mp hx
      omega
  have hH : ∀ x ∈ H, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) J.reverse 0 x (List.mem_reverse.mp hx)
  have hR : ∀ x ∈ R, x≤18 := by
    intro x hx
    change x ∈ List.zipWith (· + ·) L H at hx
    rw [← List.map_uncurry_zip_eq_zipWith] at hx
    obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
    obtain ⟨ha,hb⟩ := List.of_mem_zip hab
    have ha' := hL a ha
    have hb' := hH b hb
    change a+b=x at hx
    omega
  have hw : middleWindow 14 ([13,5,5] ++ J)=[11,9,10] ++ R := by
    unfold middleWindow middleOut
    rw [hlo,hhi]
    simp [hp,lh,rh,R,L,H,List.reverse_append]
  refine ⟨R.take J.length,(fun x hx => hR x (List.mem_of_mem_take hx)),?_⟩
  unfold nextSeam
  rw [hm,hw]
  simp only [List.drop_zero,List.cons_append,List.nil_append,List.length_cons,List.take_succ_cons]

#print axioms phase10_prefix_5171216
#print axioms phase11_prefix_11131110
#print axioms phase12_prefix_4842
#print axioms phase13_prefix_612126
#print axioms phase14_prefix_1355

end N76FlexibleCaps
