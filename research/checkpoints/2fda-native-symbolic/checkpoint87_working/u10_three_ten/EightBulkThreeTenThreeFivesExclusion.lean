import P196.NeutralNineCap.EightBulkThreeTenThreeFivesArithmetic
import P196.NeutralNineCap.EightBulkSevenTail
import P196.NeutralNineCap.EightBulkCorridorMiddle

/-! Exclude the original three-before-ten case by comparing the same
actual opening prefixes. A genuine preceding cell forces the phase5
prefix carry1, while the actual phase7 alphabet forces that carry0. -/
namespace NeutralNineCap.EightBulkThreeTenThreeFivesExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFirstCropFivePrefixAlphabet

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

private theorem image0 (c : Nat) (hc : c≤1) :
    evenTail [3,10,5,5,5,1,4] c 1 0=[4,6,10,10,6,5,5] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image1 (c : Nat) (hc : c≤1) :
    oddTail [4,6,10,10,6,5] c 5=[8+c,13,1,1,13,10,10] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image2 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [8+c,13,1,1,13,10] d 1 0=
      [3+(8+c+d)/10+(9+c)%10,5,2,5,5,2] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem image3 (a c : Nat) (ha : a≤18) (hc : c≤1) :
    oddTail [a,5,2,5,5] c 2=
      [(a+c)%10+a%10,10+(a+c)/10,4,10,10,4] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (5+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+(a+c)/10)%10=5+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  have he : (5+(a+c)/10)+5=10+(a+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,he]

private theorem third_one (c : Nat) (hc : c≤1) :
    3+(8+1+c)/10+(9+1)%10=3+c := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem small_third_quotient (c : Nat) (hc : c≤1) :
    (3+c+c)/10=0 := by omega

private theorem prefix_length_impossible (n : Nat) (h : 8+n=7) : False := by omega

private theorem extended_image0 (v c : Nat) (hv : v≤18) (hc : c≤1) :
    evenTail [v,3,10,5,5,5,1,4] c 1 0=
      [3+(v+c)/10+v%10,4,6,10,10,6,5,5] := by
  have hq : (v+c)/10≤1 := by omega
  have hd : (3+(v+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (3+(v+c)/10)%10=3+(v+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem first_upper (v c : Nat) (hv : v≤18) (hc : c≤1) :
    3+(v+c)/10+v%10≤13 := by omega

private theorem extended_image1 (a c : Nat) (hq : (a+c)/10=1) :
    oddTail [a,4,6,10,10,6,5] c 5=
      [(a+c)%10+a%10,9,13,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem double_upper (a c : Nat) (ha : a≤13) (hc : c≤1)
    (hq : (a+c)/10=1) : (a+c)%10+a%10≤9 := by
  by_cases ha10 : a<10
  · have ha9 : a=9 := by omega
    have hc1 : c=1 := by omega
    simpa only [ha9,hc1] using (show ((9+1)%10+9%10 : Nat)≤9 from by decide)
  · have hm : a%10=a-10 := by omega
    have hm' : (a+c)%10=a+c-10 := by omega
    rw [hm,hm']
    omega

private theorem extended_image2 (a c : Nat) (ha : a≤9) (hc : c≤1) :
    evenTail [a,9,13,1,1,13,10] c 1 0=
      [(9+(a+c)/10)%10+(a+1)%10,3+(a+c)/10,5,2,5,5,2] := by
  have hq : (a+c)/10≤1 := by omega
  rcases bit_options ((a+c)/10) hq with h0|h1
  · simp [evenTail,digits,exitCarry,h0]
  · simp [evenTail,digits,exitCarry,h1]

private theorem second_selection (a c d : Nat) (ha : a≤9) (hc : c≤1) (hd : d≤1)
    (h : (((9+(a+c)/10)%10+(a+1)%10)+d)/10=(a+c)/10) :
    a=9 ∧ c=0 ∧ d=0 := by
  by_cases ha9 : a=9
  · rcases bit_options c hc with hc0|hc1
    · have hh : (9+d)/10=0 := by
        simpa only [ha9,hc0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h
      exact ⟨ha9,hc0,by omega⟩
    · have hh : d/10=1 := by
        simpa only [ha9,hc1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add] using h
      omega
  · have ha8 : a≤8 := by omega
    have hq0 : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq0,hm] at h
    simp only [Nat.reduceAdd,Nat.reduceMod] at h
    omega

private theorem extended_image3 :
    oddTail [9,3,5,2,5,5] 0 2=[18,6,10,4,10,10,4] := by rfl

private theorem extended_image4 (c : Nat) (hc : c≤1) :
    evenTail [18,6,10,4,10,10] c 0 4=[15,7,5,5,2,5] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem fifteen_reset_impossible (c : Nat) (h : (15+c)/10=0) : False := by omega

private theorem short_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[3,10,5,5,5,1,4]) :
    ∃ Q1 Q2 Q3 Q5 : List Nat, ∃ c e : Nat,
      word 1++R 1=Q1++[4,6,10,10,6,5] ∧ exitCarry Q1 0=1 ∧
      word 2++R 2=Q2++[9,13,1,1,13,10] ∧ exitCarry Q2 1=c ∧
      word 3++R 3=Q3++[3+c,5,2,5,5] ∧ exitCarry Q3 0=c ∧
      word 5++R 5=Q5++[e,5,5,2] ∧ exitCarry Q5 0=0 ∧
      (c=0 → e=7) := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[3,10,5,5,5,1,4] at hroot
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C _ hW 0 (by decide) P _ hroot
  obtain ⟨P1,hw0⟩ := even_window_split P [10,5,5,5,1,4] 3 (C 0) 1 0 9
  have h1 : X 1=P1++[4,6,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [3,10,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [image0 c0 hc0] at he
    have hh : (P1++[4,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) P1 _ h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [4,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[8+c1,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [4,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [image1 c1 hc1] at he
    have hh : (P2++[8+c1,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  let S := 3+(8+c1+c2)/10+(9+c1)%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [13,1,1,13,10] (8+c1) (C 2) 1 0 9
  have h3 : X 3=P3++[S,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [8+c1,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [image2 c1 c2 hc1 hc2] at he
    have hh : (P3++[S,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [S,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hS : S≤18 := hW.source_bounded 3 (by decide) S (by rw [h3]; simp)
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  let q := (S+c3)/10
  have hq : q≤1 := quotient_bound S c3 hS hc3
  let K := (S+c3)%10+S%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [S,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[K,10+q,4,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [S,5,2,5,5] c3 2=X 4++[4] at he
    rw [image3 S c3 hS hc3] at he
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
  let c7 := exitCarry P7 (lowInAt 0 7)
  have hopts : TwoCellOptions (2+m) G c7 :=
    phase7_five_prefix_options 0
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
      P7 G (2+m) h7cut
      (hsteps 7 (by decide)) (hsteps 8 (by decide)) (hsteps 9 (by decide))
      (hsteps 10 (by decide)) (hsteps 11 (by decide)) (hsteps 12 (by decide))
      (hsteps 13 (by decide)) (hsteps 14 (by decide))
  obtain ⟨h11,h32,h50,hE7⟩ :=
    EightBulkThreeTenThreeFivesArithmetic.short_selection
      c1 c2 c3 c4 c5 c6 c7 S q K E r F G
      hc1 hc2 hc3 hc4 hc5 hc6 rfl rfl rfl rfl rfl rfl rfl
      (by simpa only [m] using hopts)
  have hS3 : S=3+c2 := by
    change 3+(8+c1+c2)/10+(9+c1)%10=3+c2
    rw [h11]
    exact third_one c2 hc2
  have hq0 : q=0 := by
    change (S+c3)/10=0
    rw [hS3,h32]
    exact small_third_quotient c2 hc2
  refine ⟨P1,P2,P3,P5,c2,E,?_,h11,?_,rfl,?_,h32,?_,h50,hE7⟩
  · exact h1
  · simpa only [h11,Nat.reduceAdd] using h2
  · simpa only [hS3] using h3
  · simpa only [hq0,Nat.add_zero] using h5

/-- The original full root cannot have3 immediately before the u10
three-fives branch. The genuine preceding coefficient is extracted from
the unchanged eight-cell bulk; every comparison uses the same actual row. -/
theorem returning_full_three_ten_three_fives_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[3,10,5,5,5,1,4]) : False := by
  obtain ⟨Q1,Q2,Q3,Q5,c,E,hQ1,hc1Q,hQ2,hc2Q,hQ3,hc3Q,hQ5,hc5Q,hE⟩ :=
    short_profile k R hk h P hroot
  have hPne : P≠[] := by
    intro hp
    have hl := congrArg List.length hroot
    have hbulk : (word 0).length=8 := by rfl
    have hn : 8+(R 0).length=7 := by
      simpa only [hp,List.length_append,List.length_cons,List.length_nil,
        hbulk,Nat.zero_add,Nat.reduceAdd] using hl
    exact prefix_length_impossible (R 0).length hn
  obtain ⟨P0,v,hP⟩ : ∃ P0 : List Nat, ∃ v : Nat, P=P0++[v] := by
    rcases List.eq_nil_or_concat P with hz|⟨P0,v,hp⟩
    · exact False.elim (hPne hz)
    · rw [List.concat_eq_append] at hp
      exact ⟨P0,v,hp⟩
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hs0 : X 0=P0++[v,3,10,5,5,5,1,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  have hv : v≤18 := hW.source_bounded 0 (by decide) v (by rw [hs0]; simp)
  let c0 := exitCarry P0 (C 0)
  have hc0 : c0≤1 := prefix_bound X C _ hW 0 (by decide) P0 _ hs0
  let H := 3+(v+c0)/10+v%10
  have hH : H≤13 := first_upper v c0 hv hc0
  obtain ⟨P1,hw0⟩ := even_window_split P0 [3,10,5,5,5,1,4] v (C 0) 1 0 9
  have h1 : X 1=P1++[H,4,6,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hs0,Nat.zero_add] using hW.window0)
    change P1++evenTail [v,3,10,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [extended_image0 v c0 hv hc0] at he
    have hh : (P1++[H,4,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame1 : Q1=P1++[H] := by
    have hh : Q1++[4,6,10,10,6,5]=(P1++[H])++[4,6,10,10,6,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) P1 _ h1
  have hHcarry : (H+c1)/10=1 := by
    have hh := hc1Q
    rw [hsame1,exit_append] at hh
    change (H+c1)/10=1 at hh
    exact hh
  let I := (H+c1)%10+H%10
  have hI : I≤9 := double_upper H c1 hH hc1 hHcarry
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [H,4,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[I,9,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [H,4,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [extended_image1 H c1 hHcarry] at he
    have hh : (P2++[I,9,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame2 : Q2=P2++[I] := by
    have hh : Q2++[9,13,1,1,13,10]=(P2++[I])++[9,13,1,1,13,10] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ2.symm.trans h2
    exact List.append_cancel_right hh
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  let q := (I+c2)/10
  have hqc : q=c := by
    have hh := hc2Q
    rw [hsame2,exit_append] at hh
    change (I+c2)/10=c at hh
    exact hh
  let J := (9+q)%10+(I+1)%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [9,13,1,1,13,10] I (C 2) 1 0 9
  have h3 : X 3=P3++[J,3+q,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [I,9,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [extended_image2 I c2 hI hc2] at he
    have hh : (P3++[J,3+q,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [J,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame3 : Q3=P3++[J] := by
    have hh : Q3++[3+c,5,2,5,5]=(P3++[J])++[3+c,5,2,5,5] := by
      simpa only [hqc,List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  have hJcarry : (J+c3)/10=q := by
    have hh := hc3Q
    rw [hsame3,exit_append] at hh
    change (J+c3)/10=c at hh
    exact hh.trans hqc.symm
  obtain ⟨hI9,hc20,hc30⟩ :=
    second_selection I c2 c3 hI hc2 hc3 hJcarry
  have hq0 : q=0 := by
    simp only [q,hI9,hc20,Nat.reduceAdd,Nat.reduceDiv]
  have hc0short : c=0 := hqc.symm.trans hq0
  have hJ9 : J=9 := by
    simp only [J,hq0,hI9,Nat.reduceAdd,Nat.reduceMod]
  have h3' : X 3=P3++[9,3,5,2,5,5] := by
    simpa only [hJ9,hq0,Nat.add_zero] using h3
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [9,3,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[18,6,10,4,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3'] using hW.window3)
    change P4++oddTail [9,3,5,2,5,5] c3 2=X 4++[4] at he
    rw [hc30,extended_image3] at he
    have hh : (P4++[18,6,10,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C _ hW 4 (by decide) P4 _ h4
  obtain ⟨P5,hw4⟩ := even_window_split P4 [6,10,4,10,10] 18 (C 4) 0 4 9
  have h5 : X 5=P5++[15,7,5,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [18,6,10,4,10,10] c4 0 4=X 5++[5] at he
    rw [extended_image4 c4 hc4] at he
    have hh : (P5++[15,7,5,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hE7 : E=7 := hE hc0short
  have hsame5 : Q5=P5++[15] := by
    have hh : Q5++[7,5,5,2]=(P5++[15])++[7,5,5,2] := by
      simpa only [hE7,List.append_assoc,List.singleton_append] using hQ5.symm.trans h5
    exact List.append_cancel_right hh
  have hbad : (15+exitCarry P5 0)/10=0 := by
    have hh := hc5Q
    rw [hsame5,exit_append] at hh
    change (15+exitCarry P5 0)/10=0 at hh
    exact hh
  exact fifteen_reset_impossible (exitCarry P5 0) hbad

theorem returning_cap_three_ten_three_fives_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[3,10,5,5,5,1,4]) : False := by
  have hfull : word 0++R 0=(word 0++P)++[3,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[3,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[3,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [3,10,5,5,5,1,4]).symm
  exact returning_full_three_ten_three_fives_impossible k R hk h (word 0++P) hfull

#print axioms returning_full_three_ten_three_fives_impossible
#print axioms returning_cap_three_ten_three_fives_impossible
end NeutralNineCap.EightBulkThreeTenThreeFivesExclusion
