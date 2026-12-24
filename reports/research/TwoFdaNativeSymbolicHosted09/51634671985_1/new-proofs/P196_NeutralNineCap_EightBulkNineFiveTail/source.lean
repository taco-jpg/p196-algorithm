import P196.NeutralNineCap.EightBulkFourteenFourTail
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! A physical phase5 obstruction retaining the extra actual
predecessor9 and its own incoming carry0. -/
namespace NeutralNineCap.EightBulkNineFiveTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem quotient_bit (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem odd_five :
    oddTail [9,5,11,11,11,6] 0 5=[18,11,3,4,3,13,10] := by rfl

private theorem even_six (c : Nat) (hc : c≤1) :
    evenTail [18,11,3,4,3,13] c 1 0=[11,5,7,7,7,5] := by
  have hq : (18+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hq]

private theorem aligned_seven (c : Nat) (hc : c≤1) :
    NeutralRunInverse.aligned [11,5,7,7,7] c 0=[2+c,11,14,14,14] := by
  have hq : (11+c)/10=1 := by omega
  have hm : (11+c)%10=1+c := by omega
  have hs : 1+c+1=2+c := by omega
  simp [NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hs]

private theorem seven_reverse_exit :
    exitCarry [11,5,7,7,7].reverse 0=1 := by rfl

private theorem even_eight (p c : Nat) (hp : p≤1) (hc : c≤1) :
    evenTail [2+p,11,14,14,14,10] c 0 4=[4+p,7,10,10,6,5] := by
  have hq : (2+p+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+p+1)%10=3+p := by omega
  have hs : 1+(3+p)=4+p := by omega
  simp [evenTail,digits,exitCarry,hq,hm,hs]

private theorem odd_nine (p c : Nat) (hp : p≤1) (hc : c≤1) :
    oddTail [4+p,7,10,10,6] c 5=[8+2*p+c,15,1,1,13,10] := by
  have hq : (4+p+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+p+c)%10=4+p+c := Nat.mod_eq_of_lt (by omega)
  have hm' : (4+p)%10=4+p := Nat.mod_eq_of_lt (by omega)
  have hs : 4+p+c+(4+p)=8+2*p+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hm',hs]

private theorem even_ten (T c : Nat) (hT : T≤18) (hc : c≤1) :
    evenTail [T,15,1,1,13] c 1 0=
      [5+(T+c)/10+(T+1)%10,7,2,5,5] := by
  have hq : (T+c)/10≤1 := quotient_bit T c hT hc
  have hm : (15+(T+c)/10)%10=5+(T+c)/10 := by omega
  have hd : (15+(T+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem odd_eleven (U c : Nat) (hU : U≤18) (hc : c≤1) :
    oddTail [U,7,2,5] c 5=
      [(U+c)%10+U%10,14+(U+c)/10,4,10,10] := by
  have hq : (U+c)/10≤1 := quotient_bit U c hU hc
  have hm : (7+(U+c)/10)%10=7+(U+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (7+(U+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hs : 7+(U+c)/10+7=14+(U+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hs]

private theorem last_options (q : Nat) (hq : q≤1) : 14+q=14 ∨ 14+q=15 := by omega

/-- Actual edges5 through18 exclude this full phase5 suffix at any cut.
The prefix carry0 is the exit of the same displayed source prefix. -/
theorem phase_five_nine_five_impossible
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hsource : wordAt r 5++R 5=P++[9,5,11,11,11,6])
    (hcarry : exitCarry P (lowInAt r 5)=0)
    (hsteps : ∀ t, 5≤t → t≤18 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  let X : Nat → List Nat := fun t => wordAt r t++R t
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have h9 := hsteps 9 (by decide) (by decide)
  have h10 := hsteps 10 (by decide) (by decide)
  have h11 := hsteps 11 (by decide) (by decide)
  have prefix_bound : ∀ t, 5≤t → t≤18 → ∀ Q T,
      X t=Q++T → exitCarry Q (lowInAt r t)≤1 := by
    intro t ht0 ht1 Q T hs
    exact exit_bound Q (lowInAt r t) (lowInAt_le r t) (by
      intro d hd
      apply (hsteps t ht0 ht1).1 d
      change d∈X t
      rw [hs]
      exact List.mem_append_left T hd)
  change X 5=P++[9,5,11,11,11,6] at hsource
  have hw5 := existingCorridorRefinementWindow5 r (X 5) (X 6) h5
  rw [hsource] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P [9,5,11,11,11,6] (lowInAt r 5) 5
  have hs6 : X 6=P6++[18,11,3,4,3,13] := by
    have he := hP6.symm.trans hw5
    rw [hcarry,odd_five] at he
    have hh : (P6++[18,11,3,4,3,13])++[10]=X 6++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := prefix_bound 6 (by decide) (by decide) P6 _ hs6
  have hw6 := existingCorridorRefinementWindow6 r (X 6) (X 7) h6
  rw [hs6] at hw6
  obtain ⟨P7,hP7⟩ := even_window_split P6 [11,3,4,3,13] 18
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : X 7=P7++[11,5,7,7,7] := by
    have he := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [18,11,3,4,3,13] c6 1 0=X 7++[5] at he
    rw [even_six c6 hc6] at he
    have hh : (P7++[11,5,7,7,7])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := prefix_bound 7 (by decide) (by decide) P7 _ hs7
  have hcrop := (EightBulkOuterTail.first_crop_outer_tail r (R 7) (R 8) (R 9) h7 h8).2.2.2
  change NeutralRunInverse.aligned (X 7) (lowInAt r 7) 0++[10]=
    [vPrevAt r 7]++X 8 at hcrop
  rw [hs7,aligned_append,seven_reverse_exit,aligned_seven c7 hc7] at hcrop
  obtain ⟨P8,hs8⟩ : ∃ P8, X 8=P8++[2+c7,11,14,14,14,10] := by
    cases hp : NeutralRunInverse.aligned P7 (lowInAt r 7) 1 with
    | nil =>
        rw [hp] at hcrop
        have hl := congrArg List.length hcrop
        simp only [X,List.length_append,List.length_cons,List.length_nil,wordAt_length] at hl
        omega
    | cons v P8 =>
        rw [hp] at hcrop
        refine ⟨P8,?_⟩
        have hh := congrArg List.tail hcrop
        simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append] using hh.symm
  let c8 := exitCarry P8 (lowInAt r 8)
  have hc8 : c8≤1 := prefix_bound 8 (by decide) (by decide) P8 _ hs8
  have hw8 := existingCorridorAdvanceWindow8 r (X 8) (X 9) h8
  rw [hs8] at hw8
  obtain ⟨P9,hP9⟩ := even_window_split P8 [11,14,14,14,10] (2+c7)
    (lowInAt r 8) 0 4 (highAAt r 8)
  have hs9 : X 9=P9++[4+c7,7,10,10,6] := by
    have he := hP9.symm.trans hw8
    change P9++evenTail [2+c7,11,14,14,14,10] c8 0 4=X 9++[5] at he
    rw [even_eight c7 c8 hc7 hc8] at he
    have hh : (P9++[4+c7,7,10,10,6])++[5]=X 9++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c9 := exitCarry P9 (lowInAt r 9)
  have hc9 : c9≤1 := prefix_bound 9 (by decide) (by decide) P9 _ hs9
  let T := 8+2*c7+c9
  have hw9 := existingCorridorAdvanceWindow9 r (X 9) (X 10) h9
  rw [hs9] at hw9
  obtain ⟨P10,hP10⟩ := odd_window_split P9 [4+c7,7,10,10,6] (lowInAt r 9) 5
  have hs10 : X 10=P10++[T,15,1,1,13] := by
    have he := hP10.symm.trans hw9
    change P10++oddTail [4+c7,7,10,10,6] c9 5=X 10++[10] at he
    rw [odd_nine c7 c9 hc7 hc9] at he
    have hh : (P10++[T,15,1,1,13])++[10]=X 10++[10] := by
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hT18 : T≤18 := h10.1 T (by change T∈X 10; rw [hs10]; simp)
  let c10 := exitCarry P10 (lowInAt r 10)
  have hc10 : c10≤1 := prefix_bound 10 (by decide) (by decide) P10 _ hs10
  let U := 5+(T+c10)/10+(T+1)%10
  have hw10 := existingCorridorMiddleWindow10 r (X 10) (X 11) h10
  rw [hs10] at hw10
  obtain ⟨P11,hP11⟩ := even_window_split P10 [15,1,1,13] T
    (lowInAt r 10) 1 0 (highAAt r 10)
  have hs11 : X 11=P11++[U,7,2,5] := by
    have he := hP11.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change P11++evenTail [T,15,1,1,13] c10 1 0=X 11++[5] at he
    rw [even_ten T c10 hT18 hc10] at he
    have hh : (P11++[U,7,2,5])++[5]=X 11++[5] := by
      simpa only [U,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hU18 : U≤18 := h11.1 U (by change U∈X 11; rw [hs11]; simp)
  let c11 := exitCarry P11 (lowInAt r 11)
  have hc11 : c11≤1 := prefix_bound 11 (by decide) (by decide) P11 _ hs11
  let V := (U+c11)%10+U%10
  let a := 14+(U+c11)/10
  have ha : a=14 ∨ a=15 := last_options ((U+c11)/10)
    (quotient_bit U c11 hU18 hc11)
  have hw11 := existingCorridorMiddleWindow11 r (X 11) (X 12) h11
  rw [hs11] at hw11
  obtain ⟨P12,hP12⟩ := odd_window_split P11 [U,7,2,5] (lowInAt r 11) 5
  have hs12 : X 12=P12++[V,a,4,10] := by
    have he := hP12.symm.trans hw11
    change P12++oddTail [U,7,2,5] c11 5=X 12++[10] at he
    rw [odd_eleven U c11 hU18 hc11] at he
    have hh : (P12++[V,a,4,10])++[10]=X 12++[10] := by
      simpa only [V,a,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hs12short : wordAt r 12++R 12=(P12++[V])++[a,4,10] := by
    change X 12=(P12++[V])++[a,4,10]
    simpa only [List.append_assoc,List.singleton_append] using hs12
  exact EightBulkFourteenFourTail.phase_twelve_fourteen_fifteen_impossible
    r R (P12++[V]) a ha hs12short
    (fun t htlo hthi => hsteps t (by omega) hthi)

#print axioms phase_five_nine_five_impossible
end NeutralNineCap.EightBulkNineFiveTail
