import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThirteenTenThirteenPredecessors
import P196.NeutralNineCap.EightBulkFirstCropFiveMiddle
import P196.NeutralNineCap.EightBulkNineThirteenTail

/-! A necessary next predecessor restriction in the original fourth13
branch. Every row and prefix below belongs to the same returned family. -/
namespace NeutralNineCap.EightBulkThirteenTenNinePrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "thirteenNinePrefixFiveImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenTenThirteenPredecessors.five_image))
macro "thirteenNinePrefixSixImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenTenThirteenPredecessors.six_image))
macro "thirteenNinePrefixEightImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenTenThirteenPredecessors.eight_image))
macro "thirteenNinePrefixExactEven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenTenThirteenPredecessors.even_window_exact_prefix))
macro "thirteenNinePrefixOpeningImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenThirteenPredecessors
    `NeutralNineCap.EightBulkThirteenTenThirteenPredecessors.opening_preceding_image))

private theorem crop_head_value (I c e J K : Nat)
    (hI : I=6 ∨ I=7) (hc : c≤1) (he : e≤1)
    (hJ : J=(I+c)%10+I%10)
    (hK : K=(J+e)/10+(J+1)%10) : K=2*I+c-8 := by
  have hi : 6≤I ∧ I≤7 := by rcases hI with h6|h7 <;> omega
  have hm : (I+c)%10=I+c := Nat.mod_eq_of_lt (by omega)
  have hm' : I%10=I := Nat.mod_eq_of_lt (by omega)
  have hj : J=2*I+c := by omega
  have hd : (J+e)/10=1 := by omega
  have hr : (J+1)%10=J-9 := by omega
  omega

private theorem crop_head_selection (K c7 c8 : Nat)
    (hK : 4≤K ∧ K≤7) (hc7 : c7≤1) (hc8 : c8≤1)
    (hsmall : 4+(2*K+c7+c8)/10+(2*K+c7)%10≤7) :
    K=5 ∨ (K=6 ∧ c7=0) := by
  by_cases h4 : K=4
  · have hm : (2*K+c7)%10=2*K+c7 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h7 : K=7
    · have hd : (2*K+c7+c8)/10=1 := by omega
      have hm : (2*K+c7)%10=2*K+c7-10 := by omega
      omega
    · have h56 : K=5 ∨ K=6 := by omega
      rcases h56 with h5|h6
      · exact Or.inl h5
      · have hd : (2*K+c7+c8)/10=1 := by omega
        have hm : (2*K+c7)%10=2+c7 := by omega
        exact Or.inr ⟨h6,by omega⟩

private theorem ninth_image (D c : Nat) (hreset : (D+c)/10=0) :
    oddTail [D,5,2] c 5=[2*D+c,10,4,10] := by
  have hm : (D+c)%10=D+c := Nat.mod_eq_of_lt (by omega)
  have hm' : D%10=D := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hreset,hm,hm'] <;> omega

private theorem phase5_six_seven_route
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (I : Nat)
    (hI : I=6 ∨ I=7)
    (hsource : wordAt r 5++R 5=P++[I,5,5,2])
    (hsteps : ∀ t, 5≤t → t≤14 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    (I=6 ∧ exitCarry P (lowInAt r 5)=1) ∨
    (I=7 ∧ exitCarry P (lowInAt r 5)=0 ∧
      ∃ P7, wordAt r 7++R 7=P7++[6,2,5] ∧
        exitCarry P7 (lowInAt r 7)=0) := by
  have e5 := hsteps 5 (by decide) (by decide)
  have e6 := hsteps 6 (by decide) (by decide)
  have e7 := hsteps 7 (by decide) (by decide)
  have e8 := hsteps 8 (by decide) (by decide)
  have e9 := hsteps 9 (by decide) (by decide)
  have e10 := hsteps 10 (by decide) (by decide)
  have e11 := hsteps 11 (by decide) (by decide)
  have e12 := hsteps 12 (by decide) (by decide)
  have e13 := hsteps 13 (by decide) (by decide)
  have e14 := hsteps 14 (by decide) (by decide)
  have hIb : I≤18 := by rcases hI with h6|h7 <;> omega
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
    rw [thirteenNinePrefixFiveImage I c5 hIb hc5] at he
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
    rw [thirteenNinePrefixSixImage J m c6 hJ hm hc6] at he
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
  have hKvalue : K=2*I+c5-8 :=
    crop_head_value I c5 c6 J K hI hc5 hc6 rfl
      (by simp only [K,hm0,Nat.zero_add])
  have hKrange : 4≤K ∧ K≤7 := by
    rcases hI with h6|h7 <;> omega
  have hz5 : z=5 := by rcases hroute with h4|h26 <;> omega
  have hQ90 : exitCarry Q9 (lowInAt r 9)=0 := by
    rcases hroute with h4|h26 <;> omega
  have h9known : wordAt r 9++R 9=Q9++[5,2] := by
    simpa only [hz5] using hQ9
  have h7' : wordAt r 7++R 7=P7++[K,2,5] := by
    simpa only [hm0,Nat.add_zero] using h7
  let B := 2*K+c7
  have hB : B≤18 := by dsimp only [B]; omega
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
      obtain ⟨P9,hw8⟩ := even_window_split P8 [4,10,10] B
        (lowInAt r 8) 0 4 (highAAt r 8)
      have h9 : wordAt r 9++R 9=P9++[D,5,2] := by
        have he := hw8.symm.trans (by
          simpa only [h8] using thirteenThirteenAfterEightWindow r _ _ e8)
        change P9++evenTail [B,4,10,10] c8 0 4=(wordAt r 9++R 9)++[5] at he
        rw [thirteenNinePrefixEightImage B c8 hB hc8] at he
        have hh : (P9++[D,5,2])++[5]=(wordAt r 9++R 9)++[5] := by
          simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      have hQ9pref : Q9=P9++[D] := by
        have hh : Q9++[5,2]=(P9++[D])++[5,2] := by
          simpa only [List.append_assoc,List.singleton_append] using h9known.symm.trans h9
        exact List.append_cancel_right hh
      rw [hQ9pref,exit_append] at hQ90
      simp only [exitCarry] at hQ90
      let c9 := exitCarry P9 (lowInAt r 9)
      have hDq : (D+c9)/10=0 := hQ90
      let E := 2*D+c9
      obtain ⟨P10,hw9⟩ := odd_window_split P9 [D,5,2] (lowInAt r 9) 5
      have h10 : wordAt r 10++R 10=P10++[E,10,4] := by
        have he := hw9.symm.trans (by
          simpa only [h9] using existingFirstCropFiveWindowNine r _ _ e9)
        change P10++oddTail [D,5,2] c9 5=(wordAt r 10++R 10)++[10] at he
        rw [ninth_image D c9 hDq] at he
        have hh : (P10++[E,10,4])++[10]=(wordAt r 10++R 10)++[10] := by
          simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      have halpha := (EightBulkFirstCropFiveMiddle.phase10_one_or_ten_four
        r P10 E 10 (Or.inr rfl)
        (wordAt r 11++R 11) (wordAt r 12++R 12) (wordAt r 13++R 13)
        (wordAt r 14++R 14) (wordAt r 15++R 15)
        (by rw [←h10]; exact e10) e11 e12 e13 e14).1
      have hD7 : D≤7 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at halpha
        dsimp only [E] at halpha
        omega
      have hselect := crop_head_selection K c7 c8 hKrange hc7 hc8
        (by simpa only [B,D] using hD7)
      rcases hselect with hK5|⟨hK6,hc70⟩
      · have hI6 : I=6 := by rcases hI with h6|h7 <;> omega
        have hc51 : c5=1 := by omega
        exact Or.inl ⟨hI6,hc51⟩
      · have hI7 : I=7 := by rcases hI with h6|h7 <;> omega
        have hc50 : c5=0 := by omega
        refine Or.inr ⟨hI7,hc50,P7,?_,hc70⟩
        simpa only [hK6,hm0,Nat.add_zero] using h7

private theorem zero_image (z c : Nat) (hq : (z+c)/10=0) :
    evenTail [z,9,13,12,13,10,1,4] c 1 0=
      [9+(z+1)%10,3,7,7,5,2,5,5] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem first_image (S c : Nat) (hq : (S+c)/10=1) :
    oddTail [S,3,7,7,5,2,5] c 5=
      [(S+c)%10+S%10,7,14,14,10,4,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem second_image (W c : Nat) (hW : W≤18) (hc : c≤1) :
    evenTail [W,7,14,14,10,4,10] c 1 0=
      [7+(W+c)/10+W%10,12,10,6,5,5,2] := by
  have hq : (W+c)/10≤1 := by omega
  have hd : (7+(W+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (7+(W+c)/10)%10=7+(W+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem third_image (V c : Nat) (hV : V≤18) (hc : c≤1) :
    oddTail [V,12,10,6,5,5] c 2=
      [(V+c)%10+(V+1)%10,5+(V+c)/10,1,13,10,10,4] := by
  have hq : (V+c)/10≤1 := by omega
  have hd : (12+(V+c)/10)/10=1 := by omega
  have hm : (12+(V+c)/10)%10=2+(V+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem fourth_image (M H c : Nat)
    (hM : M≤18) (hH : H=5 ∨ H=6) (hc : c≤1) :
    evenTail [M,H,1,13,10,10] c 0 4=
      [H+(M+c)/10+M%10,H+1,5,5,2,5] := by
  have hq : (M+c)/10≤1 := by omega
  have hb : 5≤H ∧ H≤6 := by rcases hH with h5|h6 <;> omega
  have hd : (H+(M+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (H+(M+c)/10)%10=H+(M+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hHd : H/10=0 := Nat.div_eq_of_lt (by omega)
  have hHm : H%10=H := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm,hHd,hHm] <;> omega

private theorem fifth_seven_image (N c : Nat) (hq : (N+c)/10=0) :
    oddTail [N,7,5,5,2] c 5=[2*N+c,14,10,10,4,10] := by
  have hm : (N+c)%10=N+c := Nat.mod_eq_of_lt (by omega)
  have hm' : N%10=N := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hm'] <;> omega

private theorem sixth_seven_image (T c : Nat) (hT : T≤18) (hc : c≤1) :
    evenTail [T,14,10,10,4] c 1 0=
      [4+(T+c)/10+(T+1)%10,6,2,5,5] := by
  have hq : (T+c)/10≤1 := by omega
  have hd : (14+(T+c)/10)/10=1 := by omega
  have hm : (14+(T+c)/10)%10=4+(T+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem phase5_seven_predecessor_eq_six
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (N : Nat)
    (hN : 6≤N)
    (hsource : wordAt r 5++R 5=P++[N,7,5,5,2])
    (hreset : (N+exitCarry P (lowInAt r 5))/10=0)
    (Q7 : List Nat) (h7known : wordAt r 7++R 7=Q7++[6,2,5])
    (hQ7 : exitCarry Q7 (lowInAt r 7)=0)
    (e5 : Accept (rightFrameAtCut r 5) (wordAt r 5++R 5)
      (wordAt r 6++R 6))
    (e6 : Accept (rightFrameAtCut r 6) (wordAt r 6++R 6)
      (wordAt r 7++R 7)) : N=6 := by
  let c5 := exitCarry P (lowInAt r 5)
  let T := 2*N+c5
  obtain ⟨P6,hw5⟩ := odd_window_split P [N,7,5,5,2] (lowInAt r 5) 5
  have h6 : wordAt r 6++R 6=P6++[T,14,10,10,4] := by
    have he := hw5.symm.trans (by
      simpa only [hsource] using existingCorridorRefinementWindow5 r _ _ e5)
    change P6++oddTail [N,7,5,5,2] c5 5=(wordAt r 6++R 6)++[10] at he
    rw [fifth_seven_image N c5 hreset] at he
    have hh : (P6++[T,14,10,10,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hT : T≤18 := e6.1 T (by rw [h6]; simp)
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro v hv
    apply e6.1 v
    rw [h6]
    exact List.mem_append_left _ hv)
  let A := 4+(T+c6)/10+(T+1)%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [14,10,10,4] T
    (lowInAt r 6) 1 0 (highAAt r 6)
  have h7 : wordAt r 7++R 7=P7++[A,6,2,5] := by
    have he := hw6.symm.trans (by
      simpa only [h6,Nat.zero_add] using existingCorridorRefinementWindow6 r _ _ e6)
    change P7++evenTail [T,14,10,10,4] c6 1 0=(wordAt r 7++R 7)++[5] at he
    rw [sixth_seven_image T c6 hT hc6] at he
    have hh : (P7++[A,6,2,5])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hprefix : Q7=P7++[A] := by
    have hh : Q7++[6,2,5]=(P7++[A])++[6,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using h7known.symm.trans h7
    exact List.append_cancel_right hh
  rw [hprefix,exit_append] at hQ7
  simp only [exitCarry] at hQ7
  have hA9 : A≤9 := by omega
  have hT12 : 12≤T := by dsimp only [T]; omega
  have hd : (T+c6)/10=1 := by omega
  have hm : (T+1)%10=T-9 := by omega
  have hT13 : T≤13 := by dsimp only [A] at hA9; omega
  dsimp only [T] at hT13
  omega

private theorem phase_three_from_six (V c3 c4 M N : Nat)
    (hV : V≤18) (hc3 : c3≤1)
    (hq : (V+c3)/10=1)
    (hM : M=(V+c3)%10+(V+1)%10)
    (hN : N=6+(M+c4)/10+M%10) (hN6 : N=6) : V=9 := by
  have hMd : (M+c4)/10=0 := by omega
  have hMm : M%10=0 := by omega
  have hMb : M<10 := by omega
  have hmod : M%10=M := Nat.mod_eq_of_lt hMb
  have hM0 : M=0 := by omega
  have hVr : (V+1)%10=0 := by omega
  have hV9 : 9≤V := by omega
  omega

private theorem small_phase_three_predecessor (z c1 c2 S W V : Nat)
    (hz : z≤9) (hc1 : c1≤1) (hc2 : c2≤1)
    (hS : S=9+(z+1)%10)
    (hq : (S+c1)/10=1)
    (hW : W=(S+c1)%10+S%10)
    (hV : V=7+(W+c2)/10+W%10) (hV9 : V≤9) :
    z=0 ∨ z=1 ∨ z=5 := by
  by_cases hz9 : z=9
  · have hS9 : S=9 := by simpa only [hz9,Nat.reduceAdd,Nat.reduceMod] using hS
    have hc11 : c1=1 := by omega
    have hW9 : W=9 := by
      simpa only [hS9,hc11,Nat.reduceAdd,Nat.reduceMod] using hW
    have hm : W%10=9 := by omega
    omega
  · have hzm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    have hSv : S=10+z := by omega
    have hSm : S%10=S-10 := by omega
    have hSc : (S+c1)%10=S+c1-10 := by omega
    have hWv : W=2*z+c1 := by omega
    have hW18 : W≤18 := by omega
    by_cases hlo : W<9
    · have hd : (W+c2)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : W%10=W := Nat.mod_eq_of_lt (by omega)
      omega
    · by_cases heq : W=9
      · have hm : W%10=9 := by omega
        omega
      · have hd : (W+c2)/10=1 := by omega
        have hm : W%10=W-10 := by omega
        omega

/-- The next coefficient before the surviving [9,13,12,13,10,1,4]
tail is constrained by the same actual first-crop and middle prefixes. -/
theorem returning_full_nine_thirteen_next_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z : Nat)
    (hroot : word 0++R 0=P++[z,9,13,12,13,10,1,4]) :
    z=0 ∨ z=1 ∨ z=5 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h0 : X 0=P++[z,9,13,12,13,10,1,4] := hroot
  have h0s : X 0=(P++[z])++[9,13,12,13,10,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using h0
  have hQ0 := (EightBulkThirteenTenThirteenPredecessors.returning_full_thirteen_twelve_predecessor
    k R hk h (P++[z]) 9 h0s).2
  let c0 := exitCarry P 1
  have hzq : (z+c0)/10=0 := by
    simpa only [exit_append,exitCarry] using hQ0
  have hz9 : z≤9 := by omega
  let W1 := window (P++[z]) 1 1 [9] [9] []
  have hr : exitCarry [9,13,12,13,10,1,4].reverse 1=1 := by decide
  have himage : evenTail [9,13,12,13,10,1,4] 0 1 0=
      [3,7,7,5,2,5,5] := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using
      thirteenNinePrefixOpeningImage 9 0 (by decide) (by decide)
  have hs := thirteenNinePrefixExactEven (P++[z]) [13,12,13,10,1,4] 9 1 1 0 9
  have h1short : X 1=W1++[3,7,7,5,2,5] := by
    have he := hs.symm.trans (by simpa only [h0s,Nat.zero_add] using hW.window0)
    simp only [hr,hQ0,Nat.reduceAdd,Nat.reduceMod] at he
    change W1++evenTail [9,13,12,13,10,1,4] 0 1 0=X 1++[5] at he
    rw [himage] at he
    have hh : (W1++[3,7,7,5,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hQb : bounded (P++[z]) := by
    intro a ha
    apply hW.source_bounded 0 (by decide) a
    rw [h0s]
    exact List.mem_append_left _ ha
  have hW1 : bounded W1 := by
    intro a ha
    apply hW.source_bounded 1 (by decide) a
    rw [h1short]
    exact List.mem_append_left _ ha
  have hneutral : exitCarry W1 0=1 :=
    EightBulkNineThirteenTail.neutral_prefix_window_exit_one (P++[z]) hQb hQ0 hW1
  let S := 9+(z+1)%10
  obtain ⟨P1,hw0⟩ := even_window_split P [9,13,12,13,10,1,4] z 1 1 0 9
  have h1 : X 1=P1++[S,3,7,7,5,2,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change P1++evenTail [z,9,13,12,13,10,1,4] c0 1 0=X 1++[5] at he
    rw [zero_image z c0 hzq] at he
    have hh : (P1++[S,3,7,7,5,2,5])++[5]=X 1++[5] := by
      simpa only [S,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hW1prefix : W1=P1++[S] := by
    have hh : W1++[3,7,7,5,2,5]=(P1++[S])++[3,7,7,5,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using h1short.symm.trans h1
    exact List.append_cancel_right hh
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (by decide) (by
    intro a ha
    apply hW.source_bounded 1 (by decide) a
    rw [h1]
    exact List.mem_append_left _ ha)
  have hS1 : (S+c1)/10=1 := by
    simpa only [hW1prefix,exit_append,exitCarry] using hneutral
  let W := (S+c1)%10+S%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [S,3,7,7,5,2,5] (C 1) 5
  have h2 : X 2=P2++[W,7,14,14,10,4,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [S,3,7,7,5,2,5] c1 5=X 2++[10] at he
    rw [first_image S c1 hS1] at he
    have hh : (P2++[W,7,14,14,10,4,10])++[10]=X 2++[10] := by
      simpa only [W,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hWb : W≤18 := hW.source_bounded 2 (by decide) W (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (by decide) (by
    intro a ha
    apply hW.source_bounded 2 (by decide) a
    rw [h2]
    exact List.mem_append_left _ ha)
  let V := 7+(W+c2)/10+W%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [7,14,14,10,4,10] W (C 2) 1 0 9
  have h3 : X 3=P3++[V,12,10,6,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [W,7,14,14,10,4,10] c2 1 0=X 3++[2] at he
    rw [second_image W c2 hWb hc2] at he
    have hh : (P3++[V,12,10,6,5,5])++[2]=X 3++[2] := by
      simpa only [V,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hVb : V≤18 := hW.source_bounded 3 (by decide) V (by rw [h3]; simp)
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (by decide) (by
    intro a ha
    apply hW.source_bounded 3 (by decide) a
    rw [h3]
    exact List.mem_append_left _ ha)
  let q3 := (V+c3)/10
  have hq3 : q3≤1 := by dsimp only [q3]; omega
  let M := (V+c3)%10+(V+1)%10
  let H := 5+q3
  have hH : H=5 ∨ H=6 := by dsimp only [H]; omega
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [V,12,10,6,5,5] (C 3) 2
  have h4 : X 4=P4++[M,H,1,13,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [V,12,10,6,5,5] c3 2=X 4++[4] at he
    rw [third_image V c3 hVb hc3] at he
    have hh : (P4++[M,H,1,13,10,10])++[4]=X 4++[4] := by
      simpa only [M,H,q3,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hMb : M≤18 := hW.source_bounded 4 (by decide) M (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (by decide) (by
    intro a ha
    apply hW.source_bounded 4 (by decide) a
    rw [h4]
    exact List.mem_append_left _ ha)
  let N := H+(M+c4)/10+M%10
  let I := H+1
  have hI : I=6 ∨ I=7 := by dsimp only [I]; rcases hH with h5|h6 <;> omega
  obtain ⟨P5,hw4⟩ := even_window_split P4 [H,1,13,10,10] M (C 4) 0 4 9
  have h5 : X 5=P5++[N,I,5,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [M,H,1,13,10,10] c4 0 4=X 5++[5] at he
    rw [fourth_image M H c4 hMb hH hc4] at he
    have hh : (P5++[N,I,5,5,2])++[5]=X 5++[5] := by
      simpa only [N,I,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hs5 : wordAt 0 5++R 5=(P5++[N])++[I,5,5,2] := by
    change X 5=(P5++[N])++[I,5,5,2]
    simpa only [List.append_assoc,List.singleton_append] using h5
  have hsteps : ∀ t, 5≤t → t≤14 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t _htlo hthi
    simpa only [wordAt_time,right_frame_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t (by omega))
  have hroute := phase5_six_seven_route 0 R (P5++[N]) I hI hs5 hsteps
  have hV9 : V≤9 := by
    rcases hroute with ⟨hI6,_⟩|⟨hI7,hreset,Q7,h7known,hQ7⟩
    · have hq0 : q3=0 := by dsimp only [I,H] at hI6; omega
      dsimp only [q3] at hq0
      omega
    · have hq1 : q3=1 := by dsimp only [I,H] at hI7; omega
      have hH6 : H=6 := by dsimp only [H]; omega
      have hN6 : 6≤N := by dsimp only [N]; omega
      have hs5' : wordAt 0 5++R 5=P5++[N,7,5,5,2] := by
        change X 5=P5++[N,7,5,5,2]
        simpa only [hI7] using h5
      have hNq : (N+exitCarry P5 (lowInAt 0 5))/10=0 := by
        simpa only [exit_append,exitCarry] using hreset
      have hNsix := phase5_seven_predecessor_eq_six 0 R P5 N hN6 hs5' hNq
        Q7 h7known hQ7 (hsteps 5 (by decide) (by decide))
        (hsteps 6 (by decide) (by decide))
      have hVeq := phase_three_from_six V c3 c4 M N hVb hc3 hq1 rfl
        (by simp only [N,hH6]) hNsix
      omega
  exact small_phase_three_predecessor z c1 c2 S W V hz9 hc1 hc2
    rfl hS1 rfl rfl hV9

theorem returning_cap_nine_thirteen_next_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z : Nat)
    (hroot : R 0=P++[z,9,13,12,13,10,1,4]) :
    z=0 ∨ z=1 ∨ z=5 := by
  apply returning_full_nine_thirteen_next_options k R hk h (word 0++P) z
  simp only [hroot,List.append_assoc]

#print axioms returning_full_nine_thirteen_next_options
#print axioms returning_cap_nine_thirteen_next_options
end NeutralNineCap.EightBulkThirteenTenNinePrefix
