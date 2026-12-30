import P196.Boundaries.Seam76.ForwardSeventeen.CompatibleElevenPrefix

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-! Exact prefix propagation for the changed11,11,17 family. The complete
window and cropping method is reused from LeadingElevenTransport; the
coefficient ranges and resulting physical inward reset are new. -/

theorem phase10_prefix_51717 (F : List Nat) (hF : ∀ x ∈ F, x≤18) :
    ∃ G, nextSeam 10 ([5,17,17] ++ F)=[11,13,16] ++ G := by
  let e := (norm 10 F.reverse 1).2
  let c := (norm 10 F 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) F.reverse 1
    (fun x hx => hF x (List.mem_reverse.mp hx)) (by decide)
  have ed : (17+e)/10=1 := by omega
  have em : (17+e)%10=7+e := by omega
  have hf := frames_checked ⟨10,by decide⟩
  have hl : lowInlet 10=0 := congrArg Frame.lowIn hf
  have hi : highInlet 10 0=1 := congrArg Frame.highIn hf
  have hm : seamMove 10=0 := congrArg Frame.move hf
  have hp : highLeft 10 0=[6] := congrArg Frame.highLeft0 hf
  have hlo : seamLow 10 ([5,17,17] ++ F)=
      ([5,7,8] ++ (norm 10 F 1).1,c) := by
    simp [seamLow,hl,norm,c]
  have hhi : seamHigh 10 ([5,17,17] ++ F)=
      ((norm 10 F.reverse 1).1 ++ [7+e,8,6],0) := by
    simp only [seamHigh,hi,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 F.reverse 1).1 ++ (norm 10 [17,17,5] e).1,
      (norm 10 [17,17,5] e).2)=_
    simp [norm,ed,em]
  let R := List.zipWith (· + ·) ((norm 10 F 1).1 ++ lowHead 10 c)
    ((7+e) :: ((norm 10 F.reverse 1).1.reverse ++ highRight 10 c))
  have hw : middleWindow 10 ([5,17,17] ++ F)=[11,13,16] ++ R := by
    unfold middleWindow middleOut
    rw [hlo,hhi]
    simp [hp,R,List.reverse_append]
  refine ⟨R.take F.length,?_⟩
  unfold nextSeam
  rw [hm,hw]
  simp only [List.drop_zero,List.cons_append,List.nil_append,List.length_cons,List.take_succ_cons]

theorem phase11_prefix_111316 (G : List Nat) (hG : ∀ x ∈ G, x≤18) :
    ∃ H x, 13≤x ∧ x≤14 ∧ oddNineOut ([11,13,16] ++ G)=[4,8,x] ++ H := by
  let e := (norm 10 G.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) G.reverse 0
    (fun x hx => hG x (List.mem_reverse.mp hx)) (by decide)
  have ed : (16+e)/10=1 := by omega
  have em : (16+e)%10=6+e := by omega
  have hlo : norm 10 ([11,13,16] ++ G) 1=
      ([2,4,7] ++ (norm 10 G 1).1,(norm 10 G 1).2) := rfl
  have hhi : norm 10 ([11,13,16] ++ G).reverse 0=
      ((norm 10 G.reverse 0).1 ++ [6+e,4,2],1) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 G.reverse 0).1 ++ (norm 10 [16,13,11] e).1,
      (norm 10 [16,13,11] e).2)=_
    simp [norm,ed,em]
  refine ⟨List.zipWith (· + ·) (norm 10 G 1).1 (norm 10 G.reverse 0).1.reverse,
    13+e,by omega,by omega,?_⟩
  unfold oddNineOut
  rw [hlo,hhi]
  simp [List.reverse_append] <;> omega

theorem phase12_prefix_48high (x : Nat) (H : List Nat)
    (hx0 : 13≤x) (hx1 : x≤14) (hH : ∀ a ∈ H, a≤18) :
    ∃ I y, 12≤y ∧ y≤13 ∧ nextSeam 12 ([4,8,x] ++ H)=[6,12,y] ++ I := by
  let e := (norm 10 H.reverse 1).2
  let c := (norm 10 H 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) H.reverse 1
    (fun a ha => hH a (List.mem_reverse.mp ha)) (by decide)
  have xd : x/10=1 := by omega
  have xm : x%10=x-10 := by omega
  have ed : (x+e)/10=1 := by omega
  have em : (x+e)%10=x+e-10 := by omega
  have hf := frames_checked ⟨12,by decide⟩
  have hl : lowInlet 12=0 := congrArg Frame.lowIn hf
  have hi : highInlet 12 0=1 := congrArg Frame.highIn hf
  have hm : seamMove 12=0 := congrArg Frame.move hf
  have hp : highLeft 12 0=[2] := congrArg Frame.highLeft0 hf
  have hlo : seamLow 12 ([4,8,x] ++ H)=
      ([4,8,x-10] ++ (norm 10 H 1).1,c) := by
    simp [seamLow,hl,norm,xd,xm,c]
  have hhi : seamHigh 12 ([4,8,x] ++ H)=
      ((norm 10 H.reverse 1).1 ++ [x+e-10,9,4],0) := by
    simp only [seamHigh,hi,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 H.reverse 1).1 ++ (norm 10 [x,8,4] e).1,
      (norm 10 [x,8,4] e).2)=_
    simp [norm,ed,em]
  let R := List.zipWith (· + ·) ((norm 10 H 1).1 ++ lowHead 12 c)
    ((x+e-10) :: ((norm 10 H.reverse 1).1.reverse ++ highRight 12 c))
  have hw : middleWindow 12 ([4,8,x] ++ H)=[6,12,x-1] ++ R := by
    unfold middleWindow middleOut
    rw [hlo,hhi]
    simp only [Prod.fst,Prod.snd,hp,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.cons_append,List.nil_append,List.zipWith_cons_cons]
    change [6,12,x-10+9] ++ R=[6,12,x-1] ++ R
    rw [show x-10+9=x-1 by omega]
  refine ⟨R.take H.length,x-1,by omega,by omega,?_⟩
  unfold nextSeam
  rw [hm,hw]
  simp only [List.drop_zero,List.cons_append,List.nil_append,List.length_cons,List.take_succ_cons]

theorem phase13_prefix_612high (y : Nat) (I : List Nat)
    (hy0 : 12≤y) (hy1 : y≤13) (hI : ∀ a ∈ I, a≤18) :
    ∃ J z, 5≤z ∧ z≤8 ∧ oddThirteenOut ([6,12,y] ++ I)=[13,5,z] ++ J := by
  let e := (norm 10 I.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) I.reverse 0
    (fun a ha => hI a (List.mem_reverse.mp ha)) (by decide)
  have yd : (y+1)/10=1 := by omega
  have ym : (y+1)%10=y-9 := by omega
  have ed : (y+e)/10=1 := by omega
  have em : (y+e)%10=y+e-10 := by omega
  have hlo : norm 10 ([6,12,y] ++ I) 0=
      ([6,2,y-9] ++ (norm 10 I 1).1,(norm 10 I 1).2) := by
    simp [norm,yd,ym]
  have hhi : norm 10 ([6,12,y] ++ I).reverse 0=
      ((norm 10 I.reverse 0).1 ++ [y+e-10,3,7],0) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 I.reverse 0).1 ++ (norm 10 [y,12,6] e).1,
      (norm 10 [y,12,6] e).2)=_
    simp [norm,ed,em]
  refine ⟨List.zipWith (· + ·) (norm 10 I 1).1 (norm 10 I.reverse 0).1.reverse,
    y-9+(y+e-10),by omega,by omega,?_⟩
  unfold oddThirteenOut
  rw [hlo,hhi]
  simp [List.reverse_append]

theorem phase14_prefix_135to8 (z : Nat) (J : List Nat)
    (hz0 : 5≤z) (hz1 : z≤8) (hJ : ∀ x ∈ J, x≤18) :
    ∃ A q, 10≤q ∧ q≤13 ∧ (∀ x ∈ A, x≤18) ∧
      nextSeam 14 ([13,5,z] ++ J)=[11,9,q] ++ A := by
  let e := (norm 10 J.reverse 0).2
  let c := (norm 10 J 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) J.reverse 0
    (fun x hx => hJ x (List.mem_reverse.mp hx)) (by decide)
  have hc : c≤1 := norm_carry_le_one 10 (by decide) J 0 hJ (by decide)
  have zd : z/10=0 := by omega
  have zm : z%10=z := by omega
  have ed : (z+e)/10=0 := by omega
  have em : (z+e)%10=z+e := by omega
  have hf := frames_checked ⟨14,by decide⟩
  have hl : lowInlet 14=0 := congrArg Frame.lowIn hf
  have hi : highInlet 14 0=0 := congrArg Frame.highIn hf
  have hm : seamMove 14=0 := congrArg Frame.move hf
  have hp : highLeft 14 1=[8] := congrArg Frame.highLeft1 hf
  have hlo : seamLow 14 ([13,5,z] ++ J)=
      ([3,6,z] ++ (norm 10 J 0).1,c) := by
    simp [seamLow,hl,norm,zd,zm,c]
  have hhi : seamHigh 14 ([13,5,z] ++ J)=
      ((norm 10 J.reverse 0).1 ++ [z+e,5,3],1) := by
    simp only [seamHigh,hi,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append]
    change ((norm 10 J.reverse 0).1 ++ (norm 10 [z,5,13] e).1,
      (norm 10 [z,5,13] e).2)=_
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
  let H := (z+e) :: (norm 10 J.reverse 0).1.reverse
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
  have hw : middleWindow 14 ([13,5,z] ++ J)=[11,9,z+5] ++ R := by
    unfold middleWindow middleOut
    rw [hlo,hhi]
    simp [hp,lh,rh,R,L,H,List.reverse_append]
  refine ⟨R.take J.length,z+5,by omega,by omega,
    (fun x hx => hR x (List.mem_of_mem_take hx)),?_⟩
  unfold nextSeam
  rw [hm,hw]
  simp only [List.drop_zero,List.cons_append,List.nil_append,List.length_cons,List.take_succ_cons]

#print axioms phase10_prefix_51717
#print axioms phase11_prefix_111316
#print axioms phase12_prefix_48high
#print axioms phase13_prefix_612high
#print axioms phase14_prefix_135to8

end N76FlexibleCaps
