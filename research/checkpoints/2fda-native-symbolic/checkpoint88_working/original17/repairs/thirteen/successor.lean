import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThirteenTenClosingRestriction
import P196.NeutralNineCap.EightBulkClosingPrefix

/-! Source-only restriction of the actual [13,12,13,10,1,4] branch.
The closing and opening windows use the same original returned rows.
No shorter cap family or independently selected prefix carry is introduced. -/
namespace NeutralNineCap.EightBulkThirteenTenThirteenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "thirteenThirteenPhaseFiveOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenThreePredecessors
    `NeutralNineCap.EightBulkThirteenTenThreePredecessors.phase5_previous_options))

macro "thirteenThirteenAfterEightWindow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkOuterTail
    `NeutralNineCap.EightBulkOuterTail.after8_window))

macro "thirteenThirteenClosingEvenSix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenClosingRestriction
    `NeutralNineCap.EightBulkThirteenTenClosingRestriction.even_six_image))

macro "thirteenThirteenClosingOddFive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenClosingRestriction
    `NeutralNineCap.EightBulkThirteenTenClosingRestriction.odd_five_image))

macro "thirteenThirteenMiddleInverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenClosingRestriction
    `NeutralNineCap.EightBulkThirteenTenClosingRestriction.middle_inverse))

private theorem five_image (I c : Nat) (hI : I≤18) (hc : c≤1) :
    oddTail [I,5,5,2] c 5=
      [(I+c)%10+I%10,10+(I+c)/10,10,4,10] := by
  have hq : (I+c)/10≤1 := by omega
  have hd : (5+(I+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+(I+c)/10)%10=5+(I+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem six_image (J m c : Nat)
    (hJ : J≤18) (hm : m≤1) (hc : c≤1) :
    evenTail [J,10+m,10,4] c 1 0=
      [m+(J+c)/10+(J+1)%10,2+m,5,5] := by
  have hq : (J+c)/10≤1 := by omega
  have hd : (10+m+(J+c)/10)/10=1 := by omega
  have hr : (10+m+(J+c)/10)%10=m+(J+c)/10 := by omega
  have hdr : (10+m+1)/10=1 := by omega
  have hrr : (10+m+1)%10=1+m := by omega
  simp [evenTail,digits,exitCarry,hd,hr,hdr,hrr] <;> omega

private theorem eight_image (B c : Nat) (hB : B≤18) (hc : c≤1) :
    evenTail [B,4,10,10] c 0 4=[4+(B+c)/10+B%10,5,2,5] := by
  have hq : (B+c)/10≤1 := by omega
  have hd : (4+(B+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+(B+c)/10)%10=4+(B+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem small_five_crop_selection (I c e J K : Nat)
    (hI : I=1 ∨ I=8 ∨ I=9) (hc : c≤1) (he : e≤1)
    (hq : (I+c)/10=0) (hJ : J=(I+c)%10+I%10)
    (hK : K=(J+e)/10+(J+1)%10) (hK9 : K≤9) :
    K=3 ∨ K=4 ∨ K=8 ∨ K=9 := by
  rcases hI with h1|h8|h9
  · have hm : (I+c)%10=1+c := by omega
    have hm' : I%10=1 := by omega
    have hJv : J=2+c := by omega
    have hd : (J+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hr : (J+1)%10=J+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · have hm : (I+c)%10=8+c := by omega
    have hm' : I%10=8 := by omega
    have hJv : J=16+c := by omega
    have hd : (J+e)/10=1 := by omega
    have hr : (J+1)%10=J-9 := by omega
    omega
  · have hc0 : c=0 := by omega
    have hm : (I+c)%10=9 := by omega
    have hm' : I%10=9 := by omega
    have hJv : J=18 := by omega
    have hd : (J+e)/10=1 := by omega
    have hr : (J+1)%10=9 := by omega
    omega

private theorem large_eight_output (B c : Nat) (hc : c≤1)
    (hB : (6≤B ∧ B≤9) ∨ (16≤B ∧ B≤18)) :
    10≤4+(B+c)/10+B%10 := by
  rcases hB with hlo|hhi
  · have hm : B%10=B := Nat.mod_eq_of_lt (by omega)
    omega
  · have hd : (B+c)/10=1 := by omega
    have hm : B%10=B-10 := by omega
    omega

private theorem phase5_one_eight_nine_impossible
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (I : Nat)
    (hI : I=1 ∨ I=8 ∨ I=9)
    (hsource : wordAt r 5++R 5=P++[I,5,5,2])
    (hsteps : ∀ t, 5≤t → t≤12 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  have e5 := hsteps 5 (by decide) (by decide)
  have e6 := hsteps 6 (by decide) (by decide)
  have e7 := hsteps 7 (by decide) (by decide)
  have e8 := hsteps 8 (by decide) (by decide)
  have e9 := hsteps 9 (by decide) (by decide)
  have e10 := hsteps 10 (by decide) (by decide)
  have e11 := hsteps 11 (by decide) (by decide)
  have e12 := hsteps 12 (by decide) (by decide)
  have hIb : I≤18 := by rcases hI with hI|hI|hI <;> omega
  let c5 := exitCarry P (lowInAt r 5)
  have hc5 : c5≤1 := exit_bound P (lowInAt r 5) (lowInAt_le r 5) (by
    intro z hz
    apply e5.1 z
    rw [hsource]
    exact List.mem_append_left _ hz)
  let m := (I+c5)/10
  let J := (I+c5)%10+I%10
  have hm : m≤1 := by dsimp only [m]; omega
  obtain ⟨P6,hw5⟩ := odd_window_split P [I,5,5,2] (lowInAt r 5) 5
  have h6 : wordAt r 6++R 6=P6++[J,10+m,10,4] := by
    have he := hw5.symm.trans (by
      simpa only [hsource] using existingCorridorRefinementWindow5 r _ _ e5)
    change P6++oddTail [I,5,5,2] c5 5=(wordAt r 6++R 6)++[10] at he
    rw [five_image I c5 hIb hc5] at he
    have hh : (P6++[J,10+m,10,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [J,m,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hJ : J≤18 := e6.1 J (by rw [h6]; simp)
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro z hz
    apply e6.1 z
    rw [h6]
    exact List.mem_append_left _ hz)
  let K := m+(J+c6)/10+(J+1)%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [10+m,10,4] J
    (lowInAt r 6) 1 0 (highAAt r 6)
  have h7 : wordAt r 7++R 7=P7++[K,2+m,5] := by
    have he := hw6.symm.trans (by
      simpa only [h6,Nat.zero_add] using existingCorridorRefinementWindow6 r _ _ e6)
    change P7++evenTail [J,10+m,10,4] c6 1 0=(wordAt r 7++R 7)++[5] at he
    rw [six_image J m c6 hJ hm hc6] at he
    have hh : (P7++[K,2+m,5])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hs7 : wordAt r 7++R 7=(P7++[K,2+m])++[5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h7
  obtain ⟨Q,a,_Q8,Q9,_Q10,z,_u,hQ,hopt,_hQ8,hQ9,_hQ10,hroute⟩ :=
    EightBulkFirstCropFive.first_crop_five_extension r
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (P7++[K,2+m])
      hs7 e7 e8 e9 e10 e11 e12
  have hpair : Q++[a]=(P7++[K])++[2+m] := by
    have hh : (Q++[a])++[5]=((P7++[K])++[2+m])++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ.symm.trans h7
    exact List.append_cancel_right hh
  have ha : a=2+m := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hpair
  have hm0 : m=0 := by rcases hopt with h2|h4|h6 <;> omega
  have ha2 : a=2 := by omega
  have hQ0 : exitCarry Q (lowInAt r 7)=0 := by
    rcases hopt with h2|h4|h6 <;> omega
  have hQpref : Q=P7++[K] := by
    rw [ha2,hm0,Nat.add_zero] at hpair
    exact List.append_cancel_right hpair
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := exit_bound P7 (lowInAt r 7) (lowInAt_le r 7) (by
    intro v hv
    apply e7.1 v
    rw [h7]
    exact List.mem_append_left _ hv)
  have hKq : (K+c7)/10=0 := by
    simpa only [hQpref,exit_append,exitCarry] using hQ0
  have hK9 : K≤9 := by omega
  have hKopts : K=3 ∨ K=4 ∨ K=8 ∨ K=9 :=
    small_five_crop_selection I c5 c6 J K hI hc5 hc6 hm0 rfl
      (by simp only [K,hm0,Nat.zero_add]) hK9
  have hz5 : z=5 := by rcases hroute with h4|h26 <;> omega
  have hQ90 : exitCarry Q9 (lowInAt r 9)=0 := by
    rcases hroute with h4|h26 <;> omega
  have h9known : wordAt r 9++R 9=Q9++[5,2] := by
    simpa only [hz5] using hQ9
  have h7' : wordAt r 7++R 7=P7++[K,2,5] := by
    simpa only [hm0,Nat.add_zero] using h7
  let B := 2*K+c7
  have hBopts : (6≤B ∧ B≤9) ∨ (16≤B ∧ B≤18) := by
    dsimp only [B]
    rcases hKopts with h3|h4|h8|h9 <;> omega
  have hB : B≤18 := by rcases hBopts with hB|hB <;> omega
  have hKd : K/10=0 := Nat.div_eq_of_lt (by omega)
  have hKm : K%10=K := Nat.mod_eq_of_lt (by omega)
  have hKcm : (K+c7)%10=K+c7 := Nat.mod_eq_of_lt (by omega)
  have hcrop := (EightBulkOuterTail.first_crop_outer_tail r (R 7) (R 8) (R 9) e7 e8).2.2.2
  rw [h7',aligned_append] at hcrop
  change (NeutralRunInverse.aligned P7 (lowInAt r 7) (K/10)++
    [(K+c7)%10+K%10,(2+(K+c7)/10)%10+2,
      (5+(2+(K+c7)/10)/10)%10+5])++[10]=
      [vPrevAt r 7]++(wordAt r 8++R 8) at hcrop
  rw [hKd,hKq,hKm,hKcm] at hcrop
  have hBsum : K+c7+K=B := by dsimp only [B]; omega
  simp only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd,hBsum] at hcrop
  cases hw : NeutralRunInverse.aligned P7 (lowInAt r 7) 0 with
  | nil =>
      rw [hw] at hcrop
      have hl := congrArg List.length hcrop
      simp only [List.length_append,List.length_cons,List.length_nil,
        EightBulkWidth.wordAt_length] at hl
      omega
  | cons v P8 =>
      rw [hw] at hcrop
      have h8 : wordAt r 8++R 8=P8++[B,4,10,10] := by
        have hh := congrArg List.tail hcrop
        simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append] using hh.symm
      let c8 := exitCarry P8 (lowInAt r 8)
      have hc8 : c8≤1 := exit_bound P8 (lowInAt r 8) (lowInAt_le r 8) (by
        intro v hv
        apply e8.1 v
        rw [h8]
        exact List.mem_append_left _ hv)
      let D := 4+(B+c8)/10+B%10
      have hD : 10≤D := large_eight_output B c8 hc8 hBopts
      obtain ⟨P9,hw8⟩ := even_window_split P8 [4,10,10] B
        (lowInAt r 8) 0 4 (highAAt r 8)
      have h9 : wordAt r 9++R 9=P9++[D,5,2] := by
        have he := hw8.symm.trans (by
          simpa only [h8] using thirteenThirteenAfterEightWindow r _ _ e8)
        change P9++evenTail [B,4,10,10] c8 0 4=(wordAt r 9++R 9)++[5] at he
        rw [eight_image B c8 hB hc8] at he
        have hh : (P9++[D,5,2])++[5]=(wordAt r 9++R 9)++[5] := by
          simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      have hQ9pref : Q9=P9++[D] := by
        have hh : Q9++[5,2]=(P9++[D])++[5,2] := by
          simpa only [List.append_assoc,List.singleton_append] using h9known.symm.trans h9
        exact List.append_cancel_right hh
      rw [hQ9pref,exit_append] at hQ90
      simp only [exitCarry] at hQ90
      omega

private theorem one_image (d c : Nat) (hd : d≤8) (hc : c≤1) :
    oddTail [d,7,7,5,2,5] c 5=[2*d+c,14,14,10,4,10,10] := by
  have hq : (d+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (d+c)%10=d+c := Nat.mod_eq_of_lt (by omega)
  have hm' : d%10=d := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hm'] <;> omega

private theorem two_image (A c : Nat) (hA : A≤18) (hc : c≤1) :
    evenTail [A,14,14,10,4,10] c 1 0=
      [4+(A+c)/10+(A+1)%10,10,6,5,5,2] := by
  have hq : (A+c)/10≤1 := by omega
  have hd : (14+(A+c)/10)/10=1 := by omega
  have hm : (14+(A+c)/10)%10=4+(A+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem three_image (G c : Nat) (hG : G≤18) (hc : c≤1) :
    oddTail [G,10,6,5,5] c 2=
      [(G+c)%10+(G+1)%10,(G+c)/10,13,10,10,4] := by
  have hq : (G+c)/10≤1 := by omega
  have hd : (10+(G+c)/10)/10=1 := by omega
  have hm : (10+(G+c)/10)%10=(G+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm]

private theorem four_image (H q c : Nat)
    (hH : H≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [H,q,13,10,10] c 0 4=
      [q+(H+c)/10+H%10,4+q,5,2,5] := by
  have hp : (H+c)/10≤1 := by omega
  have hd : (q+(H+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (q+(H+c)/10)%10=q+(H+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hdr : (q+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmr : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm,hdr,hmr] <;> omega

private theorem small_first_selection (d c1 c2 c3 c4 A G H I : Nat)
    (hd : d=4 ∨ d=5 ∨ d=6)
    (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1) (hc4 : c4≤1)
    (hA : A=2*d+c1) (hG : G=4+(A+c2)/10+(A+1)%10)
    (hGq : (G+c3)/10=1)
    (hH : H=(G+c3)%10+(G+1)%10)
    (hI : I=1+(H+c4)/10+H%10) : I=1 ∨ I=8 ∨ I=9 := by
  rcases hd with h4|h5|h6
  · have hAv : A=8+c1 := by omega
    by_cases hc10 : c1=0
    · have hA8 : A=8 := by omega
      have hq : (A+c2)/10=0 := Nat.div_eq_of_lt (by omega)
      have hr : (A+1)%10=9 := by omega
      have hG13 : G=13 := by omega
      have hm : (G+c3)%10=3+c3 := by omega
      have hm' : (G+1)%10=4 := by omega
      have hHv : H=7+c3 := by omega
      have hqd : (H+c4)/10=0 := Nat.div_eq_of_lt (by omega)
      have hmr : H%10=H := Nat.mod_eq_of_lt (by omega)
      omega
    · have hc11 : c1=1 := by omega
      have hA9 : A=9 := by omega
      have hq : (A+c2)/10=c2 := by omega
      have hr : (A+1)%10=0 := by omega
      omega
  · have hAv : A=10+c1 := by omega
    have hq : (A+c2)/10=1 := by omega
    have hr : (A+1)%10=1+c1 := by omega
    omega
  · have hAv : A=12+c1 := by omega
    have hq : (A+c2)/10=1 := by omega
    have hr : (A+1)%10=3+c1 := by omega
    have hGv : G=8+c1 := by omega
    have hc11 : c1=1 := by omega
    have hc31 : c3=1 := by omega
    have hG9 : G=9 := by omega
    have hm : (G+c3)%10=0 := by omega
    have hm' : (G+1)%10=0 := by omega
    have hH0 : H=0 := by omega
    have hqd : (H+c4)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmr : H%10=0 := by omega
    exact Or.inl (by omega)

private theorem phase1_four_five_six_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (d : Nat) (hd : d=4 ∨ d=5 ∨ d=6)
    (hsource : word 1++R 1=P1++[d,7,7,5,2,5]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have bound (t : Nat) (ht : t<7) (Q S : List Nat)
      (hX : X t=Q++S) : exitCarry Q (C t)≤1 :=
    exit_bound Q (C t) (hW.low_binary t ht) (by
      intro z hz
      apply hW.source_bounded t ht z
      rw [hX]
      exact List.mem_append_left _ hz)
  have h1 : X 1=P1++[d,7,7,5,2,5] := hsource
  have hd8 : d≤8 := by rcases hd with hd|hd|hd <;> omega
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := bound 1 (by decide) P1 _ h1
  let A := 2*d+c1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [d,7,7,5,2,5] (C 1) 5
  have h2 : X 2=P2++[A,14,14,10,4,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [d,7,7,5,2,5] c1 5=X 2++[10] at he
    rw [one_image d c1 hd8 hc1] at he
    have hh : (P2++[A,14,14,10,4,10])++[10]=X 2++[10] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hA : A≤18 := hW.source_bounded 2 (by decide) A (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := bound 2 (by decide) P2 _ h2
  let G := 4+(A+c2)/10+(A+1)%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [14,14,10,4,10] A (C 2) 1 0 9
  have h3 : X 3=P3++[G,10,6,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [A,14,14,10,4,10] c2 1 0=X 3++[2] at he
    rw [two_image A c2 hA hc2] at he
    have hh : (P3++[G,10,6,5,5])++[2]=X 3++[2] := by
      simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hG : G≤18 := hW.source_bounded 3 (by decide) G (by rw [h3]; simp)
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := bound 3 (by decide) P3 _ h3
  let q := (G+c3)/10
  let H := (G+c3)%10+(G+1)%10
  have hq : q≤1 := by dsimp only [q]; omega
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [G,10,6,5,5] (C 3) 2
  have h4 : X 4=P4++[H,q,13,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [G,10,6,5,5] c3 2=X 4++[4] at he
    rw [three_image G c3 hG hc3] at he
    have hh : (P4++[H,q,13,10,10])++[4]=X 4++[4] := by
      simpa only [H,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hH : H≤18 := hW.source_bounded 4 (by decide) H (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := bound 4 (by decide) P4 _ h4
  let I := q+(H+c4)/10+H%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [q,13,10,10] H (C 4) 0 4 9
  have h5 : X 5=P5++[I,4+q,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [H,q,13,10,10] c4 0 4=X 5++[5] at he
    rw [four_image H q c4 hH hq hc4] at he
    have hh : (P5++[I,4+q,5,2])++[5]=X 5++[5] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hs5 : wordAt 0 5++R 5=(P5++[I])++[4+q,5+0,2] := by
    change X 5=(P5++[I])++[4+q,5+0,2]
    simpa only [Nat.add_zero,List.append_assoc,List.singleton_append] using h5
  have hb5 : exitCarry (P5++[I]) (lowInAt 0 5)≤1 :=
    exit_bound (P5++[I]) (lowInAt 0 5) (lowInAt_le 0 5) (by
      intro z hz
      apply hW.source_bounded 5 (by decide) z
      change z∈X 5
      have hx : X 5=(P5++[I])++[4+q,5,2] := by
        simpa only [List.append_assoc,List.singleton_append] using h5
      rw [hx]
      exact List.mem_append_left _ hz)
  have hreset5 : exitCarry ((P5++[I])++[4+q]) (lowInAt 0 5)=0 := by
    rw [exit_append]
    simp only [exitCarry]
    omega
  have hsteps : ∀ t, 5≤t → t≤12 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t _htlo hthi
    simpa only [wordAt_time,right_frame_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t (by omega))
  have hopt := thirteenThirteenPhaseFiveOptions 0 R (P5++[I]) (4+q) 0
    (by decide) hs5 hreset5 hsteps
  have hq1 : q=1 := by rcases hopt with h0|h1 <;> omega
  have hIopt : I=1 ∨ I=8 ∨ I=9 :=
    small_first_selection d c1 c2 c3 c4 A G H I hd hc1 hc2 hc3 hc4
      rfl rfl hq1 rfl (by simp only [I,hq1])
  have hs5' : wordAt 0 5++R 5=P5++[I,5,5,2] := by
    change X 5=P5++[I,5,5,2]
    simpa only [hq1,Nat.reduceAdd] using h5
  exact phase5_one_eight_nine_impossible 0 R P5 I hIopt hs5' hsteps

private theorem thirteen_twelve_middle (E D n : Nat)
    (hE : E≤18) (hn : n≤1)
    (hfirst : (E+n)%10+E%10=13)
    (hsecond : 2*D+(E+n)/10=12) : E=6 ∧ D=6 ∧ n=1 := by
  have hq : (E+n)/10≤1 := by omega
  have hD6 : D=6 := by omega
  have hq0 : (E+n)/10=0 := by omega
  have hm : (E+n)%10=E+n := Nat.mod_eq_of_lt (by omega)
  have hm' : E%10=E := Nat.mod_eq_of_lt (by omega)
  rw [hm,hm'] at hfirst
  exact ⟨by omega,hD6,by omega⟩

private theorem preceding_source_one_ten (u v r c : Nat)
    (hu : u≤18) (hc : c≤1) (hv : v=5 ∨ v=14) (hr : r=1 ∨ r=10)
    (hE : (v+(u+c)/10)%10+(u+(v+r/10)/10)%10=6) :
    u=1 ∨ u=10 := by
  have hq : (u+c)/10≤1 := by omega
  have he : 5+(u+c)/10+u%10=6 ∨
      4+(u+c)/10+(u+1)%10=6 := by
    rcases hv with h5|h14
    · have hm : (5+(u+c)/10)%10=5+(u+c)/10 := Nat.mod_eq_of_lt (by omega)
      left
      rcases hr with hr|hr <;>
        simpa only [h5,hr,Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero,hm] using hE
    · have hm : (14+(u+c)/10)%10=4+(u+c)/10 := by omega
      right
      rcases hr with hr|hr <;>
        simpa only [h14,hr,Nat.reduceDiv,Nat.reduceAdd,hm] using hE
  by_cases hlo : u≤8
  · have hd : (u+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : u%10=u := Nat.mod_eq_of_lt (by omega)
    have hm' : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    exact Or.inl (by rcases he with he|he <;> omega)
  · by_cases h9 : u=9
    · have hm : u%10=9 := by omega
      have hm' : (u+1)%10=0 := by omega
      rcases he with he|he <;> omega
    · have hd : (u+c)/10=1 := by omega
      have hm : u%10=u-10 := by omega
      have hm' : (u+1)%10=u-9 := by omega
      exact Or.inr (by rcases he with he|he <;> omega)

/- The explicit prefix is the same zip split used by Bridge.even_window_split.
Keeping that prefix visible is necessary for the later zero-pad carry use. -/
private theorem even_window_exact_prefix (P A : List Nat) (a l h k j : Nat) :
    window (P++a::A) l h [k+exitCarry (P++a::A) l] [j] []=
      window P l (exitCarry (a::A).reverse h)
        [(a+exitCarry P l)%10] [j] []++
      evenTail (a::A) (exitCarry P l) h k := by
  let W := List.zipWith (·+·)
    (digits P l++[(a+exitCarry P l)%10])
    ([j]++(digits P.reverse (exitCarry (a::A).reverse h)).reverse)
  have hs : window (P++a::A) l h [k+exitCarry (P++a::A) l] [j] []=
      W++evenTail (a::A) (exitCarry P l) h k := by
    unfold window evenTail
    rw [digits_append,List.reverse_append,digits_append,List.reverse_append,exit_append]
    simp only [digits,List.drop_succ_cons,List.drop_zero,List.append_nil]
    have hz := List.zipWith_append (f := fun x y : Nat => x+y)
      (l₁ := digits P l++[(a+exitCarry P l)%10])
      (l₂ := [j]++(digits P.reverse (exitCarry (a::A).reverse h)).reverse)
      (l₁' := digits A ((a+exitCarry P l)/10)++[k+exitCarry (a::A) (exitCarry P l)])
      (l₂' := (digits (a::A).reverse h).reverse) (by simp [digits_length])
    simpa only [W,List.append_assoc,List.cons_append,List.nil_append] using hz
  have hW : W=window P l (exitCarry (a::A).reverse h)
      [(a+exitCarry P l)%10] [j] [] := by
    simp only [W,window,List.append_nil]
  simpa only [hW] using hs


private theorem actual_six_six_closing_witness
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[13,12,13,10,1,4]) :
    ∃ H V u v r,
      word (304*k-2)++R (304*k-2)=H++[u,v,r,5,9,10] ∧
      word (304*k-1)++R (304*k-1)=V++[6,6,6,15,0] ∧
      exitCarry V 0=1 ∧ (u=1 ∨ u=10) ∧ (v=5 ∨ v=14) ∧
      (r=1 ∨ r=10) ∧
      evenTail [u,v,r,5,9,10] (exitCarry H 1) 1 0=[6,6,6,15,0,2] := by
  let z : Nat := 13
  let a : Nat := 12
  obtain ⟨hXb,hYb,_,he,ho⟩ := tenProfileClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨P,W,r,hX,hY,hr,hW0⟩ :=
    EightBulkTenClosingProfile.returning_full_nonexceptional_closing_profile
      k R hk h (P0++[z,a]) 0 (by decide) (by
        simpa only [Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] using hroot)
  change X=P++[r,5,9,10] at hX
  change Y=W++[6,15,0] at hY
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hm : (304*k-2)%304=302 := by omega
    simp only [word,shift,phase,hm] <;> rfl
  have hlen : 8≤X.length := by
    dsimp only [X]
    rw [hw]
    simp
  have hPlen : 4≤P.length := by
    have hl := congrArg List.length hX
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨Q,v,hP⟩ : ∃ Q v, P=Q++[v] := by
    rcases List.eq_nil_or_concat P with hp|⟨Q,v,hp⟩
    · simp only [hp,List.length_nil] at hPlen
      omega
    · exact ⟨Q,v,by simpa only [List.concat_eq_append] using hp⟩
  have hQlen : 3≤Q.length := by
    rw [hP,List.length_append] at hPlen
    change 4≤Q.length+1 at hPlen
    omega
  obtain ⟨H,u,hQ⟩ : ∃ H u, Q=H++[u] := by
    rcases List.eq_nil_or_concat Q with hq|⟨H,u,hq⟩
    · simp only [hq,List.length_nil] at hQlen
      omega
    · exact ⟨H,u,by simpa only [List.concat_eq_append] using hq⟩
  have hX6 : X=H++[u,v,r,5,9,10] := by
    simpa only [hP,hQ,List.append_assoc,List.singleton_append] using hX
  have hu : u≤18 := hXb u (by change u∈X; rw [hX6]; simp)
  have hv : v≤18 := hXb v (by change v∈X; rw [hX6]; simp)
  let c := exitCarry H 1
  have hc : c≤1 := exit_bound H 1 (by decide) (by
    intro t ht
    apply hXb t
    change t∈X
    rw [hX6]
    exact List.mem_append_left _ ht)
  let q := (u+c)/10
  let E := (v+q)%10+(u+(v+r/10)/10)%10
  let D := (r+(v+q)/10)%10+(v+r/10)%10
  obtain ⟨V,hwE⟩ := even_window_split H [v,r,5,9,10] u 1 1 0 (highA 302)
  have hY5 : Y=V++[E,D,6,15,0] := by
    have hh := hwE.symm.trans (by simpa only [hX6,Nat.zero_add] using he)
    change V++evenTail [u,v,r,5,9,10] c 1 0=Y++[2] at hh
    rw [thirteenThirteenClosingEvenSix u v r c hu hv hc hr] at hh
    have hh' : (V++[E,D,6,15,0])++[2]=Y++[2] := by
      simpa only [E,D,q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[E,D] := by
    have hh : W++[6,15,0]=(V++[E,D])++[6,15,0] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hY.symm.trans hY5
    exact List.append_cancel_right hh
  have hEb : E≤18 := hYb E (by change E∈Y; rw [hY5]; simp)
  let n := exitCarry V 0
  have hn : n≤1 := exit_bound V 0 (by decide) (by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY5]
    exact List.mem_append_left _ ht)
  have hreset : D+(E+n)/10<10 := by
    rw [hWV,exit_append] at hW0
    change (D+(E+n)/10)/10=0 at hW0
    omega
  obtain ⟨U,hwO⟩ := odd_window_split V [E,D,6,15,0] 0 2
  have hraw : U++[(E+n)%10+E%10,2*D+(E+n)/10,13,10,1,4]=
      [9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY5] using ho)
    change U++oddTail [E,D,6,15,0] n 2=[9]++(word 0++R 0) at hh
    rw [thirteenThirteenClosingOddFive E D n hreset] at hh
    exact hh
  have hpair : (U++[(E+n)%10+E%10])++[2*D+(E+n)/10]=
      (([9]++P0)++[z])++[a] := by
    have hh : ((U++[(E+n)%10+E%10])++[2*D+(E+n)/10])++[13,10,1,4]=
        ((([9]++P0)++[z])++[a])++[13,10,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    exact List.append_cancel_right hh
  have haeq : 2*D+(E+n)/10=a := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hpair
  rw [haeq] at hpair
  have hprefix := List.append_cancel_right hpair
  have hzeq : (E+n)%10+E%10=z := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hprefix
  obtain ⟨hE6,hD6,hn1⟩ := thirteen_twelve_middle E D n hEb hn hzeq haeq
  have hq : q≤1 := by dsimp only [q]; omega
  have hvopt : v=5 ∨ v=14 :=
    (thirteenThirteenMiddleInverse v r q D hv hr hq rfl).2 hD6
  have huopt : u=1 ∨ u=10 :=
    preceding_source_one_ten u v r c hu hc hvopt hr hE6
  have htail : evenTail [u,v,r,5,9,10] c 1 0=[6,6,6,15,0,2] := by
    rw [thirteenThirteenClosingEvenSix u v r c hu hv hc hr]
    change [E,D,6,15,0,2]=[6,6,6,15,0,2]
    simp only [hE6,hD6]
  exact ⟨H,V,u,v,r,hX6,by simpa only [hE6,hD6] using hY5,
    hn1,huopt,hvopt,hr,htail⟩

private theorem reverse_before_one_ten (u v r : Nat)
    (hu : u=1 ∨ u=10) (hv : v=5 ∨ v=14) (hr : r=1 ∨ r=10) :
    (u+(v+r/10)/10)/10=u/10 := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    rcases hr with rfl|rfl <;> rfl

private theorem even_seven_head (j u v r c : Nat) :
    evenTail [j,u,v,r,5,9,10] c 1 0=
      ((u+(j+c)/10)%10+(j+(u+(v+r/10)/10)/10)%10)::
      evenTail [u,v,r,5,9,10] ((j+c)/10) 1 0 := by
  rfl

private theorem odd_six_image (s l : Nat) (hq : (s+l)/10=1) :
    oddTail [s,6,6,6,15,0] l 2=
      [(s+l)%10+s%10,13,12,13,10,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem preceding_root_options (j u c l s x : Nat)
    (hj : j≤18) (hu : u=1 ∨ u=10) (hc : c≤1) (hl : l≤1)
    (hs : s=(u+(j+c)/10)%10+(j+u/10)%10)
    (hexit : (s+l)/10=1) (hx : x=(s+l)%10+s%10) :
    (x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=9) ∧
    (x=3 → u=1 ∧ j=9 ∧ c=1 ∧ s=11 ∧ l=1) := by
  let q := (j+c)/10
  have hq : q≤1 := by dsimp only [q]; omega
  change s=(u+q)%10+(j+u/10)%10 at hs
  have hs1 : u=1 → s=1+q+j%10 := by
    intro hu1
    have hm : (1+q)%10=1+q := Nat.mod_eq_of_lt (by omega)
    simpa only [hu1,Nat.reduceDiv,Nat.add_zero,hm] using hs
  have hs10 : u=10 → s=q+(j+1)%10 := by
    intro hu10
    have hm : (10+q)%10=q := by omega
    simpa only [hu10,Nat.reduceDiv,hm] using hs
  have hsb : s≤11 := by
    have hm : j%10≤9 := by omega
    have hm' : (j+1)%10≤9 := by omega
    rcases hu with hu1|hu10
    · have hh := hs1 hu1
      omega
    · have hh := hs10 hu10
      omega
  have hslow : 9≤s := by omega
  have hopts : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=9 := by
    by_cases h9 : s=9
    · have hl1 : l=1 := by omega
      have hm : (s+l)%10=0 := by omega
      have hm' : s%10=9 := by omega
      omega
    · have hm : (s+l)%10=s+l-10 := by omega
      have hm' : s%10=s-10 := by omega
      omega
  refine ⟨hopts,?_⟩
  intro hx3
  have hs11 : s=11 := by
    by_cases h9 : s=9
    · have hl1 : l=1 := by omega
      have hm : (s+l)%10=0 := by omega
      have hm' : s%10=9 := by omega
      omega
    · have hm : (s+l)%10=s+l-10 := by omega
      have hm' : s%10=s-10 := by omega
      omega
  have hl1 : l=1 := by
    have hm : (s+l)%10=1+l := by omega
    have hm' : s%10=1 := by omega
    omega
  have hu1 : u=1 := by
    rcases hu with hu1|hu10
    · exact hu1
    · have hh := hs10 hu10
      have hm : (j+1)%10≤9 := by omega
      omega
  have he := hs1 hu1
  have hj9 : j=9 := by
    have hm : j%10=9 := by omega
    have hdecomp := Nat.mod_add_div j 10
    omega
  have hc1 : c=1 := by dsimp only [q] at he; omega
  exact ⟨hu1,hj9,hc1,hs11,hl1⟩

private theorem actual_preceding_root_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (x : Nat)
    (hroot : word 0++R 0=P0++[x,13,12,13,10,1,4]) :
    x=0 ∨ x=1 ∨ x=2 ∨ x=9 := by
  obtain ⟨hXb,hYb,_,he,ho⟩ := tenProfileClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  have hs : word 0++R 0=(P0++[x])++[13,12,13,10,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨H,V,u,v,r,hX,hY,hV1,hu,hv,hr,htail⟩ :=
    actual_six_six_closing_witness k R hk h (P0++[x]) hs
  change X=H++[u,v,r,5,9,10] at hX
  change Y=V++[6,6,6,15,0] at hY
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hm : (304*k-2)%304=302 := by omega
    simp only [word,shift,phase,hm] <;> rfl
  have hlen : 8≤X.length := by
    dsimp only [X]
    rw [hw]
    simp
  have hHlen : 2≤H.length := by
    have hl := congrArg List.length hX
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨K,j,hH⟩ : ∃ K j, H=K++[j] := by
    rcases List.eq_nil_or_concat H with hn|⟨K,j,hj⟩
    · simp only [hn,List.length_nil] at hHlen
      omega
    · exact ⟨K,j,by simpa only [List.concat_eq_append] using hj⟩
  have hX7 : X=K++[j,u,v,r,5,9,10] := by
    simpa only [hH,List.append_assoc,List.singleton_append] using hX
  have hj : j≤18 := hXb j (by change j∈X; rw [hX7]; simp)
  let c := exitCarry K 1
  have hKb : bounded K := by
    intro t ht
    apply hXb t
    change t∈X
    rw [hX7]
    exact List.mem_append_left _ ht
  have hc : c≤1 := exit_bound K 1 (by decide) hKb
  have hHcarry : exitCarry H 1=(j+c)/10 := by
    simp only [hH,exit_append,exitCarry,c]
  rw [hHcarry] at htail
  let s := (u+(j+c)/10)%10+(j+u/10)%10
  let U := window K 1 (exitCarry [j,u,v,r,5,9,10].reverse 1)
    [(j+c)%10] [highA 302] []
  have hY6 : Y=U++[s,6,6,6,15,0] := by
    have hh := (even_window_exact_prefix K [u,v,r,5,9,10] j 1 1 0
      (highA 302)).symm.trans (by simpa only [hX7,Nat.zero_add] using he)
    change U++evenTail [j,u,v,r,5,9,10] c 1 0=Y++[2] at hh
    rw [even_seven_head,reverse_before_one_ten u v r hu hv hr,htail] at hh
    have hh' : (U++[s,6,6,6,15,0])++[2]=Y++[2] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hVU : V=U++[s] := by
    have hh : V++[6,6,6,15,0]=(U++[s])++[6,6,6,15,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY.symm.trans hY6
    exact List.append_cancel_right hh
  let l := exitCarry U 0
  have hUb : bounded U := by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY6]
    exact List.mem_append_left _ ht
  have hl : l≤1 := exit_bound U 0 (by decide) hUb
  have hsexit : (s+l)/10=1 := by
    simpa only [hVU,exit_append,exitCarry] using hV1
  obtain ⟨O,hwO⟩ := odd_window_split U [s,6,6,6,15,0] 0 2
  have hraw : O++[(s+l)%10+s%10,13,12,13,10,1,4]=
      [9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY6] using ho)
    change O++oddTail [s,6,6,6,15,0] l 2=[9]++(word 0++R 0) at hh
    rw [odd_six_image s l hsexit] at hh
    exact hh
  have hprefix : O++[(s+l)%10+s%10]=([9]++P0)++[x] := by
    have hh : (O++[(s+l)%10+s%10])++[13,12,13,10,1,4]=
        (([9]++P0)++[x])++[13,12,13,10,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    exact List.append_cancel_right hh
  have hxeq : (s+l)%10+s%10=x := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hprefix
  obtain ⟨hopts,hthree⟩ := preceding_root_options j u c l s x
    hj hu hc hl rfl hsexit hxeq.symm
  have hn3 : x≠3 := by
    intro hx3
    obtain ⟨hu1,hj9,hc1,_hs11,hl1⟩ := hthree hx3
    have hrev : exitCarry [j,u,v,r,5,9,10].reverse 1=0 := by
      rcases hv with hv|hv <;> rcases hr with hr|hr <;>
        simp only [hj9,hu1,hv,hr] <;> rfl
    have hpad : (j+c)%10=0 := by omega
    have hU : U=window K 1 0 [0] [highA 302] [] := by
      simp only [U,hrev,hpad]
    have hzero := EightBulkClosingPrefix.one_prefix_zero_window_exit_zero
      K (highA 302) hKb hc1 (by decide) (by simpa only [←hU] using hUb)
    have hl0 : l=0 := by
      simpa only [l,hU] using hzero
    omega
  rcases hopts with h0|h1|h2|h3|h9 <;> omega

private theorem opening_preceding_image (x c : Nat) (hx : x≤18) (hc : c≤1) :
    evenTail [x,13,12,13,10,1,4] c 1 0=
      [3+(x+c)/10+(x+1)%10,7,7,5,2,5,5] := by
  have hq : (x+c)/10≤1 := by omega
  have hd : (13+(x+c)/10)/10=1 := by omega
  have hm : (13+(x+c)/10)%10=3+(x+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

/-- The branch with actual root suffix[13,12,13,10,1,4] has the
preceding coefficient9 and the same root-prefix exit0. The final-pair
inverse and the true first crop constrain one original returned family. -/
theorem returning_full_thirteen_twelve_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat)
    (hroot : word 0++R 0=P++[x,13,12,13,10,1,4]) :
    x=9 ∧ exitCarry P 1=0 := by
  have hopts := actual_preceding_root_options k R hk h P x hroot
  have hxb : x≤18 := by rcases hopts with h0|h1|h2|h9 <;> omega
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h0 : X 0=P++[x,13,12,13,10,1,4] := hroot
  let c := exitCarry P 1
  have hc : c≤1 := exit_bound P 1 (by decide) (by
    intro z hz
    apply hW.source_bounded 0 (by decide) z
    rw [h0]
    exact List.mem_append_left _ hz)
  let d := 3+(x+c)/10+(x+1)%10
  obtain ⟨P1,hw0⟩ := even_window_split P [13,12,13,10,1,4] x 1 1 0 9
  have h1 : word 1++R 1=P1++[d,7,7,5,2,5] := by
    have hh := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change P1++evenTail [x,13,12,13,10,1,4] c 1 0=X 1++[5] at hh
    rw [opening_preceding_image x c hxb hc] at hh
    have hh' : (P1++[d,7,7,5,2,5])++[5]=X 1++[5] := by
      simpa only [d,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hx9 : x=9 := by
    apply Classical.byContradiction
    intro hn
    have hx2 : x≤2 := by rcases hopts with h0|h1|h2|h9 <;> omega
    have hq : (x+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    have hd : d=4 ∨ d=5 ∨ d=6 := by dsimp only [d]; omega
    exact phase1_four_five_six_impossible k R hk h P1 d hd h1
  have hc0 : c=0 := by
    apply Classical.byContradiction
    intro hn
    have hc1 : c=1 := by omega
    have hd4 : d=4 := by simp only [d,hx9,hc1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    exact phase1_four_five_six_impossible k R hk h P1 d (Or.inl hd4) h1
  exact ⟨hx9,hc0⟩

theorem returning_cap_thirteen_twelve_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat)
    (hroot : R 0=P++[x,13,12,13,10,1,4]) :
    x=9 ∧ exitCarry P 1=0 := by
  have hs : word 0++R 0=(word 0++P)++[x,13,12,13,10,1,4] := by
    simp only [hroot,List.append_assoc]
  obtain ⟨hx,hc⟩ := returning_full_thirteen_twelve_predecessor k R hk h (word 0++P) x hs
  have hw : exitCarry (word 0) 1=1 := by rfl
  exact ⟨hx,by simpa only [exit_append,hw] using hc⟩

#print axioms returning_full_thirteen_twelve_predecessor
#print axioms returning_cap_thirteen_twelve_predecessor
end NeutralNineCap.EightBulkThirteenTenThirteenPredecessors
