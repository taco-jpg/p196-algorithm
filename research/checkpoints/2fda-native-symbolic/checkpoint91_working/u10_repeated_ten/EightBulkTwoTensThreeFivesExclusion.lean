import P196.NeutralNineCap.EightBulkFirstCropTwoFiveBound
import P196.NeutralNineCap.EightBulkSevenTail
import P196.NeutralNineCap.EightBulkCorridorMiddle

/-! The repeated-ten subcase of the surviving original u10 branch.
All seven opening windows and all actual crop edges belong to the
original full304*k return. This does not exclude the entire u10 branch. -/
namespace NeutralNineCap.EightBulkTwoTensThreeFivesExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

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

private theorem image0 (c : Nat) (hc : c≤1) :
    evenTail [10,10,5,5,5,1,4] c 1 0=[2,6,10,10,6,5,5] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image1 (c : Nat) (hc : c≤1) :
    oddTail [2,6,10,10,6,5] c 5=[4+c,13,1,1,13,10,10] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image2 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [4+c,13,1,1,13,10] d 1 0=[8+c,5,2,5,5,2] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem image3 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    oddTail [8+c,5,2,5,5] d 2=
      [(8+c+d)%10+(8+c)%10,10+(8+c+d)/10,4,10,10,4] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem third_quotient_bound (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (8+c+d)/10≤1 := by omega

private theorem image4 (a q c : Nat) (ha : a≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [a,10+q,4,10,10] c 0 4=
      [q+(a+c)/10+(a+1)%10,5+q,5,2,5] := by
  have hcarry : (a+c)/10≤1 := by omega
  have hd : (10+q+(a+c)/10)/10=1 := by omega
  have hm : (10+q+(a+c)/10)%10=q+(a+c)/10 := by omega
  have hr : (10+q)/10=1 := by omega
  have hmr : (10+q)%10=q := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hr,hmr]

private theorem image5 (a q c : Nat) (ha : a≤18) (hq : q≤1) (hc : c≤1) :
    oddTail [a,5+q,5,2] c 5=
      [(a+c)%10+a%10,10+2*q+(a+c)/10,10,4,10] := by
  have hcarry : (a+c)/10≤1 := by omega
  have hd : (5+q+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+q+(a+c)/10)%10=5+q+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hr : (5+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmr : (5+q)%10=5+q := Nat.mod_eq_of_lt (by omega)
  have he : (5+q+(a+c)/10)+(5+q)=10+2*q+(a+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hr,hmr,he]

private theorem quotient_bound (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem mixed_bound (q r : Nat) (hq : q≤1) (hr : r≤1) : 2*q+r≤3 := by omega

private theorem image6 (a m c : Nat) (ha : a≤18) (hm : m≤3) (hc : c≤1) :
    evenTail [a,10+m,10,4] c 1 0=
      [m+(a+c)/10+(a+1)%10,2+m,5,5] := by
  have hcarry : (a+c)/10≤1 := by omega
  have hd : (10+m+(a+c)/10)/10=1 := by omega
  have hmd : (10+m+(a+c)/10)%10=m+(a+c)/10 := by omega
  have hr : (10+m+1)/10=1 := by omega
  have hmr : (10+m+1)%10=1+m := by omega
  have he : 1+(1+m)=2+m := by omega
  simp [evenTail,digits,exitCarry,hd,hmd,hr,hmr,he]

private theorem crop_forces_reset (q r n : Nat) (hq : q≤1) (hr : r≤1)
    (h : (2+(2*q+r)=2 ∧ n=0) ∨
      (2+(2*q+r)=4 ∧ n=1) ∨ (2+(2*q+r)=6 ∧ n=1)) :
    r=0 ∧ ((q=0 ∧ n=0) ∨ (q=1 ∧ n=1)) := by
  rcases bit_options q hq with rfl|rfl <;>
    rcases bit_options r hr with rfl|rfl <;>
    rcases h with h2|h4|h6 <;> omega

private theorem reset_value (a c : Nat) (h : (a+c)/10=0) :
    (a+c)%10+a%10=2*a+c := by
  have hac : a+c<10 := by omega
  have ha : a<10 := by omega
  rw [Nat.mod_eq_of_lt hac,Nat.mod_eq_of_lt ha]
  omega

private theorem eighteen_fifth (c : Nat) (hc : c≤1) :
    (18+c)/10+(18+1)%10=10 := by
  have hq : (18+c)/10=1 := by omega
  rw [hq]

private theorem ten_reset_impossible (c : Nat) (h : (10+c)/10=0) : False := by omega

private theorem ninth_fifth_bound (c : Nat) (hc : c≤1) :
    1+(9+c)/10+(9+1)%10≤2 := by omega

private theorem double_upper (a c : Nat) (ha : a≤2) (hc : c≤1) :
    2*a+c≤5 := by omega

private theorem small_sixth_bound (a c : Nat) (ha : a≤5) (hc : c≤1) :
    2+(a+c)/10+(a+1)%10≤8 := by
  have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
  rw [hd,hm]
  omega

private theorem high_crop_carry (q n : Nat) (hq : q=1)
    (h : (q=0 ∧ n=0) ∨ (q=1 ∧ n=1)) : n=1 := by
  rcases h with h0|h1 <;> omega

private theorem small_carry_impossible (a c : Nat) (ha : a≤8) (hc : c≤1)
    (h : (a+c)/10=1) : False := by omega

private theorem low_third (c : Nat) (hc : c≤1) :
    (8+c)/10=0 ∧ (8+c)%10+8%10=16+c := by
  have hd : (8+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (8+c)%10=8+c := Nat.mod_eq_of_lt (by omega)
  refine ⟨hd,?_⟩
  rw [hm]
  omega

private theorem low_fifth (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (16+c+d)/10+(16+c+1)%10=8+c := by
  have hq : (16+c+d)/10=1 := by omega
  have hm : (16+c+1)%10=7+c := by omega
  rw [hq,hm]
  omega

private theorem double_lower (c d : Nat) : 16≤2*(8+c)+d := by omega

private theorem large_sixth_bound (a c : Nat) (ha : 16≤a) (hb : a≤18) (hc : c≤1) :
    8≤(a+c)/10+(a+1)%10 := by
  have hd : (a+c)/10=1 := by omega
  have hm : (a+1)%10=a-9 := by omega
  rw [hd,hm]
  omega

private theorem incompatible_bounds (a : Nat) (h : 8≤a) (h' : a<8) : False := by omega

/-- The full original root cannot contain two consecutive tens before
the three-fives suffix. No new cap period or independently chosen inlet
is introduced. The other u10 predecessor cases remain open here. -/
theorem returning_full_two_tens_three_fives_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[10,10,5,5,5,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[10,10,5,5,5,1,4] at hroot
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C _ hW 0 (by decide) P _ hroot
  obtain ⟨P1,hw0⟩ := even_window_split P [10,5,5,5,1,4] 10 (C 0) 1 0 9
  have h1 : X 1=P1++[2,6,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [10,10,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [image0 c0 hc0] at he
    have hh : (P1++[2,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) P1 _ h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [2,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[4+c1,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [2,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [image1 c1 hc1] at he
    have hh : (P2++[4+c1,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [13,1,1,13,10] (4+c1) (C 2) 1 0 9
  have h3 : X 3=P3++[8+c1,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [4+c1,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [image2 c1 c2 hc1 hc2] at he
    have hh : (P3++[8+c1,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  let q := (8+c1+c3)/10
  have hq : q≤1 := third_quotient_bound c1 c3 hc1 hc3
  let K := (8+c1+c3)%10+(8+c1)%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [8+c1,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[K,10+q,4,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [8+c1,5,2,5,5] c3 2=X 4++[4] at he
    rw [image3 c1 c3 hc1 hc3] at he
    have hh : (P4++[K,10+q,4,10,10])++[4]=X 4++[4] := by
      simpa only [K,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hK : K≤18 := hW.source_bounded 4 (by decide) K (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C _ hW 4 (by decide) P4 _ h4
  let E := q+(K+c4)/10+(K+1)%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [10+q,4,10,10] K (C 4) 0 4 9
  have h5 : X 5=P5++[E,5+q,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [K,10+q,4,10,10] c4 0 4=X 5++[5] at he
    rw [image4 K q c4 hK hq hc4] at he
    have hh : (P5++[E,5+q,5,2])++[5]=X 5++[5] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hE : E≤18 := hW.source_bounded 5 (by decide) E (by rw [h5]; simp)
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C _ hW 5 (by decide) P5 _ h5
  let r := (E+c5)/10
  have hr : r≤1 := quotient_bound E c5 hE hc5
  let F := (E+c5)%10+E%10
  let m := 2*q+r
  have hm : m≤3 := mixed_bound q r hq hr
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [E,5+q,5,2] (C 5) 5
  have h6 : X 6=P6++[F,10+m,10,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [E,5+q,5,2] c5 5=X 6++[10] at he
    rw [image5 E q c5 hE hq hc5] at he
    have hh : (P6++[F,10+m,10,4])++[10]=X 6++[10] := by
      simpa only [F,m,r,Nat.add_assoc,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hF : F≤18 := hW.source_bounded 6 (by decide) F (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C _ hW 6 (by decide) P6 _ h6
  let G := m+(F+c6)/10+(F+1)%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [10+m,10,4] F (C 6) 1 0 9
  have h7 : X 7=P7++[G,2+m,5] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [F,10+m,10,4] c6 1 0=X 7++[5] at he
    rw [image6 F m c6 hF hm hc6] at he
    have hh : (P7++[G,2+m,5])++[5]=X 7++[5] := by
      simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsteps (t : Nat) (ht : t<19) :
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using existingCorridorMiddleEdge k R hk h t ht
  have h7cut : wordAt 0 7++R 7=P7++[G,2+m,5] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h7
  have hshort : wordAt 0 7++R 7=(P7++[G,2+m])++[5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h7cut
  obtain ⟨Q7,a7,_,_,_,_,_,hs,ho,_,_,_,_⟩ :=
    EightBulkFirstCropFive.first_crop_five_extension 0
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      (P7++[G,2+m]) hshort
      (hsteps 7 (by decide)) (hsteps 8 (by decide)) (hsteps 9 (by decide))
      (hsteps 10 (by decide)) (hsteps 11 (by decide)) (hsteps 12 (by decide))
  have hlast : (P7++[G])++[2+m]=Q7++[a7] := by
    have hh : ((P7++[G])++[2+m])++[5]=(Q7++[a7])++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        h7cut.symm.trans hs
    exact List.append_cancel_right hh
  have ha7 : 2+m=a7 := last_cell_eq (P7++[G]) Q7 (2+m) a7 hlast
  have hQ7 : Q7=P7++[G] := by
    rw [←ha7] at hlast
    exact (List.append_cancel_right hlast).symm
  let n := exitCarry (P7++[G]) (lowInAt 0 7)
  have hopt : (2+(2*q+r)=2 ∧ n=0) ∨
      (2+(2*q+r)=4 ∧ n=1) ∨ (2+(2*q+r)=6 ∧ n=1) := by
    simpa only [←ha7,hQ7,m,n] using ho
  have hreset := crop_forces_reset q r n hq hr hopt
  have hr0 : r=0 := hreset.1
  have hFlinear : F=2*E+c5 := reset_value E c5 hr0
  let c7 := exitCarry P7 (lowInAt 0 7)
  have hc7 : c7≤1 := exit_bound P7 (lowInAt 0 7) (lowInAt_le 0 7) (by
    intro x hx
    apply (hsteps 7 (by decide)).1 x
    rw [h7cut]
    exact List.mem_append_left [G,2+m,5] hx)
  rcases bit_options c1 hc1 with hc10|hc11
  · have hthird := low_third c3 hc3
    have hq0 : q=0 := by
      simpa only [q,hc10,Nat.add_zero] using hthird.1
    have hKlow : K=16+c3 := by
      simpa only [K,hc10,Nat.add_zero] using hthird.2
    have hElow : E=8+c3 := by
      change q+(K+c4)/10+(K+1)%10=8+c3
      rw [hq0,hKlow,Nat.zero_add]
      exact low_fifth c3 c4 hc3 hc4
    have hFlow : 16≤F := by
      rw [hFlinear,hElow]
      exact double_lower c3 c5
    have hm0 : m=0 := by
      simp only [m,hq0,hr0,Nat.mul_zero,Nat.zero_add]
    have hG8 : 8≤G := by
      change 8≤m+(F+c6)/10+(F+1)%10
      rw [hm0,Nat.zero_add]
      exact large_sixth_bound F c6 hFlow hF hc6
    have h7two : wordAt 0 7++R 7=P7++[G,2,5] := by
      simpa only [hm0,Nat.add_zero] using h7cut
    have hGlt := EightBulkFirstCropTwoFiveBound.phase7_two_five_predecessor_lt_eight 0
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) P7 G h7two
      (hsteps 7 (by decide)) (hsteps 8 (by decide)) (hsteps 9 (by decide))
      (hsteps 10 (by decide)) (hsteps 11 (by decide)) (hsteps 12 (by decide))
    exact incompatible_bounds G hG8 hGlt
  · rcases bit_options c3 hc3 with hc30|hc31
    · have hq0 : q=0 := by
        simp only [q,hc11,hc30,Nat.reduceAdd,Nat.reduceDiv]
      have hK18 : K=18 := by
        simp only [K,hc11,hc30,Nat.reduceAdd,Nat.reduceMod]
      have hE10 : E=10 := by
        change q+(K+c4)/10+(K+1)%10=10
        rw [hq0,hK18,Nat.zero_add]
        exact eighteen_fifth c4 hc4
      have hbad : (10+c5)/10=0 := by
        have hh : (E+c5)/10=0 := hr0
        rw [hE10] at hh
        exact hh
      exact ten_reset_impossible c5 hbad
    · have hq1 : q=1 := by
        simp only [q,hc11,hc31,Nat.reduceAdd,Nat.reduceDiv]
      have hK9 : K=9 := by
        simp only [K,hc11,hc31,Nat.reduceAdd,Nat.reduceMod]
      have hEsmall : E≤2 := by
        change q+(K+c4)/10+(K+1)%10≤2
        rw [hq1,hK9]
        exact ninth_fifth_bound c4 hc4
      have hFsmall : F≤5 := by
        rw [hFlinear]
        exact double_upper E c5 hEsmall hc5
      have hm2 : m=2 := by
        simp only [m,hq1,hr0,Nat.mul_one,Nat.add_zero]
      have hGsmall : G≤8 := by
        change m+(F+c6)/10+(F+1)%10≤8
        rw [hm2]
        exact small_sixth_bound F c6 hFsmall hc6
      have hn1 : n=1 := high_crop_carry q n hq1 hreset.2
      have hcarry : (G+c7)/10=1 := by
        change exitCarry (P7++[G]) (lowInAt 0 7)=1 at hn1
        rw [exit_append] at hn1
        change (G+c7)/10=1 at hn1
        exact hn1
      exact small_carry_impossible G c7 hGsmall hc7 hcarry

/-- The cap-only suffix statement retains the original eight-cell bulk
in the full prefix used by the preceding theorem. -/
theorem returning_cap_two_tens_three_fives_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[10,10,5,5,5,1,4]) : False := by
  have hfull : word 0++R 0=(word 0++P)++[10,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[10,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[10,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [10,10,5,5,5,1,4]).symm
  exact returning_full_two_tens_three_fives_impossible k R hk h (word 0++P) hfull

#print axioms returning_full_two_tens_three_fives_impossible
#print axioms returning_cap_two_tens_three_fives_impossible
end NeutralNineCap.EightBulkTwoTensThreeFivesExclusion
