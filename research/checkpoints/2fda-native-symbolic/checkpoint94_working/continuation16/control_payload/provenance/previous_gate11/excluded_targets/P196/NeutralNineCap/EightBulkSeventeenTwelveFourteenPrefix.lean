import P196.NeutralNineCap.EightBulkFirstCropFivePredecessors
import P196.NeutralNineCap.EightBulkCorridorRefinement
import P196.NeutralNineCap.EightBulkSeventeenTwelveFifteenPrefix

/-! A longer actual predecessor in the surviving phase5 fourteen branch.
The source prefix is followed through the real crop7 and the accepted
phase9 predecessor classification. No clock or returned family changes. -/
namespace NeutralNineCap.EightBulkSeventeenTwelveFourteenPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkFirstCropFive
open NeutralNineCap.EightBulkFirstCropFivePredecessors
open NeutralNineCap.EightBulkSeventeenTwelveFifteenPrefix
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def PredecessorCases (d c : Nat) : Prop :=
  (d=9 ∧ c=1) ∨ (d=11 ∧ c=1) ∨ (d=12 ∧ c=0) ∨
  (d=14 ∧ c=0) ∨ (d=16 ∧ c=0) ∨ (d=16 ∧ c=1)

private theorem odd_five (d c : Nat) (hq : (d+c)/10=1) :
    oddTail [d,14,10,6] c 5=
      [(d+c)%10+(d+1)%10,10,1,13,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_six (u c : Nat) (hu : u≤18) (hc : c≤1) :
    evenTail [u,10,1,13] c 1 0=
      [(u+c)/10+(u+1)%10,2,5,5] := by
  have hq : (u+c)/10≤1 := by omega
  have hm : (10+(u+c)/10)%10=(u+c)/10 := by omega
  have hd : (10+(u+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem aligned_seven (e c : Nat) (hsmall : e+c<10) :
    NeutralRunInverse.aligned [e,2,5] c 0=[2*e+c,4,10] := by
  have he : e<10 := by omega
  have hm : (e+c)%10=e+c := Nat.mod_eq_of_lt hsmall
  have hd : (e+c)/10=0 := Nat.div_eq_of_lt hsmall
  have hme : e%10=e := Nat.mod_eq_of_lt he
  have hsum : e+c+e=2*e+c := by omega
  simp [NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hme,hsum]

private theorem even_eight (b c : Nat) (hb : b≤18) (hc : c≤1) :
    evenTail [b,4,10,10] c 0 4=
      [4+(b+c)/10+b%10,5,2,5] := by
  have hq : (b+c)/10≤1 := by omega
  have hm : (4+(b+c)/10)%10=4+(b+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hd : (4+(b+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hm,hd]



private theorem lower_four (b c : Nat) :
    4≤4+(b+c)/10+b%10 := by
  omega

private theorem small_reverse_exit (e c : Nat) (h : e+c<10) :
    e/10=0 := Nat.div_eq_of_lt (by omega)

private theorem bulk_three_impossible (r t : Nat) (R : List Nat)
    (a b c : Nat) (h : wordAt r t++R=[a,b,c]) : False := by
  have hl := congrArg List.length h
  simp only [List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
  omega

private theorem empty_crop_prefix_impossible (r : Nat) (R : List Nat) (b : Nat)
    (h : [b,4,10]++[10]=[vPrevAt r 7]++(wordAt r 8++R)) : False := by
  have hl := congrArg List.length h
  simp only [List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
  omega

private theorem crop_two_carry (c : Nat)
    (h : (2=2 ∧ c=0) ∨ (2=4 ∧ c=1) ∨ (2=6 ∧ c=1)) : c=0 := by
  rcases h with h2|h4|h6
  · exact h2.2
  · exact False.elim ((by decide : (2:Nat)≠4) h4.1)
  · exact False.elim ((by decide : (2:Nat)≠6) h6.1)

private theorem zero_tens (e c : Nat) (h : (e+c)/10=0) :
    e+c<10 := by
  omega

private theorem five_branch_large (a c : Nat) (ha : 4≤a)
    (h : PrefixOptions 1 a c) : (a=5 ∨ a=6 ∨ a=7) ∧ c=0 := by
  simp only [PrefixOptions,Nat.sub_self,Nat.mul_zero,Nat.zero_add] at h
  rcases h with ⟨hsmall,_⟩|⟨hlarge,hc⟩
  · rcases hsmall with h0|h1|h2 <;> omega
  · exact ⟨hlarge,hc⟩

private theorem eight_inverse (b c : Nat) (hb : b≤18) (hc : c≤1)
    (h : 4+(b+c)/10+b%10=5 ∨
      4+(b+c)/10+b%10=6 ∨ 4+(b+c)/10+b%10=7) :
    b=1 ∨ b=2 ∨ b=3 ∨ b=10 ∨ b=11 ∨ b=12 := by
  by_cases hlo : b≤8
  · have hq : (b+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : b%10=b := Nat.mod_eq_of_lt (by omega)
    rcases h with h5|h6|h7 <;> omega
  · by_cases h9 : b=9
    · have hq : (b+c)/10≤1 := by omega
      have hm : b%10=9 := by omega
      rcases h with h5|h6|h7 <;> omega
    · have hq : (b+c)/10=1 := by omega
      have hm : b%10=b-10 := by omega
      rcases h with h5|h6|h7 <;> omega

private theorem seven_inverse (e c : Nat) (hc : c≤1)
    (h : 2*e+c=1 ∨ 2*e+c=2 ∨ 2*e+c=3 ∨
      2*e+c=10 ∨ 2*e+c=11 ∨ 2*e+c=12) :
    e=0 ∨ e=1 ∨ e=5 ∨ e=6 := by
  rcases h with h1|h2|h3|h10|h11|h12 <;> omega

private theorem six_inverse (u c : Nat) (hu : u≤18) (hc : c≤1)
    (h : (u+c)/10+(u+1)%10=0 ∨
      (u+c)/10+(u+1)%10=1 ∨
      (u+c)/10+(u+1)%10=5 ∨
      (u+c)/10+(u+1)%10=6) :
    u=0 ∨ u=4 ∨ u=5 ∨ u=9 ∨ u=13 ∨ u=14 := by
  by_cases hlo : u≤8
  · have hq : (u+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    rcases h with h0|h1|h5|h6 <;> omega
  · by_cases h9 : u=9
    · exact Or.inr (Or.inr (Or.inr (Or.inl h9)))
    · have hq : (u+c)/10=1 := by omega
      have hm : (u+1)%10=u-9 := by omega
      rcases h with h0|h1|h5|h6 <;> omega

private theorem five_inverse (d c : Nat) (hd : d≤18) (hc : c≤1)
    (hq : (d+c)/10=1)
    (h : (d+c)%10+(d+1)%10=0 ∨
      (d+c)%10+(d+1)%10=4 ∨
      (d+c)%10+(d+1)%10=5 ∨
      (d+c)%10+(d+1)%10=9 ∨
      (d+c)%10+(d+1)%10=13 ∨
      (d+c)%10+(d+1)%10=14) :
    PredecessorCases d c := by
  by_cases h9 : d=9
  · have hc1 : c=1 := by omega
    exact Or.inl ⟨h9,hc1⟩
  · have hd10 : 10≤d := by omega
    have hm : (d+c)%10=d+c-10 := by omega
    have hm1 : (d+1)%10=d-9 := by omega
    unfold PredecessorCases
    rcases h with h0|h4|h5|h9|h13|h14 <;> omega

private theorem fourteen_carry (c a d : Nat)
    (h : FourCorridorCases 14 c a d) : c=1 := by
  unfold FourCorridorCases at h
  rcases h with h10|h11|h12|h14
  · exact False.elim ((by decide : (14:Nat)≠10) h10.1)
  · exact False.elim ((by decide : (14:Nat)≠11) h11.1)
  · exact False.elim ((by decide : (14:Nat)≠12) h12.1)
  · exact h14.2.1

/-- Ten actual edges5..14 restrict the predecessor before the H14 branch.
The phase9 coefficient and its prefix exit are retained as a correlated
actual row; they do not use a reset clock or an independent carry. -/
theorem phase5_fourteen_ten_six_predecessor (r : Nat)
    (R : Nat → List Nat) (P5 : List Nat)
    (hroot : wordAt r 5++R 5=P5++[14,10,6])
    (hcarry : exitCarry P5 (lowInAt r 5)=1)
    (hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    ∃ Q5 d Q9 a,
      P5=Q5++[d] ∧ PredecessorCases d (exitCarry Q5 (lowInAt r 5)) ∧
      wordAt r 9++R 9=Q9++[a,5,2] ∧
      (a=5 ∨ a=6 ∨ a=7) ∧ exitCarry Q9 (lowInAt r 9)=0 := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have h9 := hsteps 9 (by decide) (by decide)
  have hne : P5≠[] := by
    intro hz
    have hs : wordAt r 5++R 5=[14,10,6] := by
      simpa only [hz,List.nil_append] using hroot
    exact bulk_three_impossible r 5 (R 5) 14 10 6 hs
  rcases List.eq_nil_or_concat P5 with hz|⟨Q5,d,hP5⟩
  · exact False.elim (hne hz)
  · rw [List.concat_eq_append] at hP5
    have hs5 : wordAt r 5++R 5=Q5++[d,14,10,6] := by
      simpa only [hP5,List.append_assoc,List.singleton_append] using hroot
    have hd : d≤18 := h5.1 d (by rw [hs5]; simp)
    let c5 := exitCarry Q5 (lowInAt r 5)
    have hc5 : c5≤1 := exit_bound Q5 (lowInAt r 5) (lowInAt_le r 5) (by
      intro x hx
      apply h5.1 x
      rw [hs5]
      exact List.mem_append_left _ hx)
    have hq5 : (d+c5)/10=1 := by
      rw [hP5,exit_append] at hcarry
      exact hcarry
    let u := (d+c5)%10+(d+1)%10
    obtain ⟨Q6,hw5⟩ := odd_window_split Q5 [d,14,10,6] (lowInAt r 5) 5
    have hs6 : wordAt r 6++R 6=Q6++[u,10,1,13] := by
      have hh := hw5.symm.trans (by
        simpa only [hs5] using existingCorridorRefinementWindow5 r _ _ h5)
      change Q6++oddTail [d,14,10,6] c5 5=(wordAt r 6++R 6)++[10] at hh
      rw [odd_five d c5 hq5] at hh
      have hh' : (Q6++[u,10,1,13])++[10]=(wordAt r 6++R 6)++[10] := by
        simpa only [u,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right hh').symm
    have hu : u≤18 := h6.1 u (by rw [hs6]; simp)
    let c6 := exitCarry Q6 (lowInAt r 6)
    have hc6 : c6≤1 := exit_bound Q6 (lowInAt r 6) (lowInAt_le r 6) (by
      intro x hx
      apply h6.1 x
      rw [hs6]
      exact List.mem_append_left _ hx)
    let e := (u+c6)/10+(u+1)%10
    obtain ⟨Q7,hw6⟩ := even_window_split Q6 [10,1,13] u
      (lowInAt r 6) 1 0 (highAAt r 6)
    have hs7 : wordAt r 7++R 7=Q7++[e,2,5] := by
      have hh := hw6.symm.trans (by
        simpa only [hs6,Nat.zero_add] using existingCorridorRefinementWindow6 r _ _ h6)
      change Q7++evenTail [u,10,1,13] c6 1 0=(wordAt r 7++R 7)++[5] at hh
      rw [even_six u c6 hu hc6] at hh
      have hh' : (Q7++[e,2,5])++[5]=(wordAt r 7++R 7)++[5] := by
        simpa only [e,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right hh').symm
    let c7 := exitCarry Q7 (lowInAt r 7)
    have hc7 : c7≤1 := exit_bound Q7 (lowInAt r 7) (lowInAt_le r 7) (by
      intro x hx
      apply h7.1 x
      rw [hs7]
      exact List.mem_append_left _ hx)
    have hshort7 : wordAt r 7++R 7=(Q7++[e,2])++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs7
    obtain ⟨V7,a7,_,V9,_,z9,_,hV7,hcrop7,_,hV9,_,hroute⟩ :=
      first_crop_five_extension r (R 7) (R 8) (R 9) (R 10) (R 11)
        (R 12) (R 13) (Q7++[e,2]) hshort7 h7 h8 h9
        (hsteps 10 (by decide) (by decide))
        (hsteps 11 (by decide) (by decide))
        (hsteps 12 (by decide) (by decide))
    have hp7 : V7++[a7]=(Q7++[e])++[2] := by
      have hh : (V7++[a7])++[5]=((Q7++[e])++[2])++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hV7.symm.trans hs7
      exact List.append_cancel_right hh
    have ha7 : a7=2 := by
      have hh := congrArg (fun L : List Nat => L.getLastD 0) hp7
      simpa only [List.getLastD_concat] using hh
    have hV7eq : V7=Q7++[e] := by
      rw [ha7] at hp7
      exact List.append_cancel_right hp7
    have hreset : exitCarry (Q7++[e]) (lowInAt r 7)=0 := by
      apply crop_two_carry
      simpa only [ha7,hV7eq] using hcrop7
    have hq7 : (e+c7)/10=0 := by
      rw [exit_append] at hreset
      exact hreset
    have hsmall := zero_tens e c7 hq7
    have hediv : e/10=0 := small_reverse_exit e c7 hsmall
    obtain ⟨hz9,hcarryV9⟩ : z9=5 ∧ exitCarry V9 (lowInAt r 9)=0 := by
      rcases hroute with h4|h26
      · have hh : (2:Nat)=4 := ha7.symm.trans h4.1
        exact False.elim ((by decide : (2:Nat)≠4) hh)
      · exact ⟨h26.2.1,h26.2.2.1⟩
    have hshort9 : wordAt r 9++R 9=V9++[5,2] := by
      simpa only [hz9] using hV9
    have hcrop := (EightBulkOuterTail.first_crop_outer_tail r
      (R 7) (R 8) (R 9) h7 h8).2.2.2
    rw [hs7,aligned_append] at hcrop
    change (NeutralRunInverse.aligned Q7 (lowInAt r 7) (e/10)++
      NeutralRunInverse.aligned [e,2,5] c7 0)++[10]=
      [vPrevAt r 7]++(wordAt r 8++R 8) at hcrop
    rw [hediv,aligned_seven e c7 hsmall] at hcrop
    let b := 2*e+c7
    cases hw : NeutralRunInverse.aligned Q7 (lowInAt r 7) 0 with
    | nil =>
        rw [hw] at hcrop
        exact False.elim (empty_crop_prefix_impossible r (R 8) (2*e+c7) hcrop)
    | cons v Q8 =>
        rw [hw] at hcrop
        have hs8 : wordAt r 8++R 8=Q8++[b,4,10,10] := by
          have hh := congrArg List.tail hcrop
          simpa only [b,List.cons_append,List.tail_cons,List.append_assoc,List.nil_append] using hh.symm
        have hb : b≤18 := h8.1 b (by rw [hs8]; simp)
        let c8 := exitCarry Q8 (lowInAt r 8)
        have hc8 : c8≤1 := exit_bound Q8 (lowInAt r 8) (lowInAt_le r 8) (by
          intro x hx
          apply h8.1 x
          rw [hs8]
          exact List.mem_append_left _ hx)
        let a := 4+(b+c8)/10+b%10
        have ha4 : 4≤a := lower_four b c8
        obtain ⟨Q9,hw8⟩ := even_window_split Q8 [4,10,10] b
          (lowInAt r 8) 0 4 (highAAt r 8)
        have hs9 : wordAt r 9++R 9=Q9++[a,5,2] := by
          have hh := hw8.symm.trans (by
            simpa only [hs8] using existingCorridorAdvanceWindow8 r _ _ h8)
          change Q9++evenTail [b,4,10,10] c8 0 4=(wordAt r 9++R 9)++[5] at hh
          rw [even_eight b c8 hb hc8] at hh
          have hh' : (Q9++[a,5,2])++[5]=(wordAt r 9++R 9)++[5] := by
            simpa only [a,List.append_assoc,List.cons_append,List.nil_append] using hh
          exact (List.append_cancel_right hh').symm
        obtain ⟨W9,x,_,_,hW9,hxopts,_,_⟩ :=
          phase9_zero_or_five_two_predecessor r (R 9) (R 10) (R 11) (R 12)
            (R 13) (R 14) (R 15) V9 1 (by decide)
            (by simpa only [Nat.mul_one] using hshort9)
            (by simpa only [Nat.sub_self] using hcarryV9)
            h9 (hsteps 10 (by decide) (by decide))
            (hsteps 11 (by decide) (by decide))
            (hsteps 12 (by decide) (by decide))
            (hsteps 13 (by decide) (by decide))
            (hsteps 14 (by decide) (by decide))
        have hp9 : W9++[x]=Q9++[a] := by
          have hh : (W9++[x])++[5,2]=(Q9++[a])++[5,2] := by
            simpa only [Nat.mul_one,List.append_assoc,List.cons_append,List.nil_append] using hW9.symm.trans hs9
          exact List.append_cancel_right hh
        have hxa : x=a := by
          have hh := congrArg (fun L : List Nat => L.getLastD 0) hp9
          simpa only [List.getLastD_concat] using hh
        have hW9eq : W9=Q9 := by
          rw [hxa] at hp9
          exact List.append_cancel_right hp9
        have hap : PrefixOptions 1 a (exitCarry Q9 (lowInAt r 9)) := by
          simpa only [hxa,hW9eq] using hxopts
        have haopts := five_branch_large a (exitCarry Q9 (lowInAt r 9)) ha4 hap
        have hbopts := eight_inverse b c8 hb hc8 haopts.1
        have heopts := seven_inverse e c7 hc7 hbopts
        have huopts := six_inverse u c6 hu hc6 heopts
        exact ⟨Q5,d,Q9,a,hP5,five_inverse d c5 hd hc5 hq5 huopts,
          hs9,haopts.1,haopts.2⟩

/-- The H14 alternative on the original root now retains its actual
preceding coefficient and the correlated phase9 row. The other three
first-crop alternatives are unchanged. -/
theorem returning_full_seventeen_twelve_fourteen_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat)
    (hroot : word 0++R 0=P0++[v,10,17,12,1,4]) :
    ∃ P5 H P6 P7 a,
      word 5++R 5=P5++[H,10,6] ∧ exitCarry (P5++[H]) 0=1 ∧
      word 6++R 6=P6++[(H+exitCarry P5 0)%10+(H+1)%10,1,13] ∧
      word 7++R 7=P7++[a,5] ∧
      FourCorridorCases H (exitCarry P5 0) a (exitCarry P7 0) ∧
      (H=14 → ∃ Q5 d Q9 z,
        P5=Q5++[d] ∧ PredecessorCases d (exitCarry Q5 0) ∧
        word 9++R 9=Q9++[z,5,2] ∧
        (z=5 ∨ z=6 ∨ z=7) ∧ exitCarry Q9 0=0) := by
  obtain ⟨P5,H,P6,P7,a,h5,hcarry,h6,h7,hcases⟩ :=
    returning_full_seventeen_twelve_four_crop_cases k R hk h P0 v hroot
  refine ⟨P5,H,P6,P7,a,h5,hcarry,h6,h7,hcases,?_⟩
  intro hH
  have hcases14 : FourCorridorCases 14 (exitCarry P5 0) a (exitCarry P7 0) := by
    simpa only [hH] using hcases
  have hc5 : exitCarry P5 0=1 := fourteen_carry _ _ _ hcases14
  have hs5 : word 5++R 5=P5++[14,10,6] := by
    simpa only [hH] using h5
  have hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ ht
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t (Nat.lt_trans ht (by decide : 15<19)))
  have h5low : lowInAt 0 5=0 := by rfl
  have h9low : lowInAt 0 9=0 := by rfl
  obtain ⟨Q5,d,Q9,z,hP5,hd,h9,hz,hc9⟩ :=
    phase5_fourteen_ten_six_predecessor 0 R P5
      (by simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hs5)
      (by simpa only [h5low] using hc5) hsteps
  refine ⟨Q5,d,Q9,z,hP5,?_,?_,hz,?_⟩
  · simpa only [h5low] using hd
  · simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h9
  · simpa only [h9low] using hc9

theorem returning_cap_seventeen_twelve_fourteen_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat)
    (hroot : R 0=P0++[v,10,17,12,1,4]) :
    ∃ P5 H P6 P7 a,
      word 5++R 5=P5++[H,10,6] ∧ exitCarry (P5++[H]) 0=1 ∧
      word 6++R 6=P6++[(H+exitCarry P5 0)%10+(H+1)%10,1,13] ∧
      word 7++R 7=P7++[a,5] ∧
      FourCorridorCases H (exitCarry P5 0) a (exitCarry P7 0) ∧
      (H=14 → ∃ Q5 d Q9 z,
        P5=Q5++[d] ∧ PredecessorCases d (exitCarry Q5 0) ∧
        word 9++R 9=Q9++[z,5,2] ∧
        (z=5 ∨ z=6 ∨ z=7) ∧ exitCarry Q9 0=0) := by
  apply returning_full_seventeen_twelve_fourteen_predecessors k R hk h (word 0++P0) v
  simp only [hroot,List.append_assoc]

#print axioms phase5_fourteen_ten_six_predecessor
#print axioms returning_full_seventeen_twelve_fourteen_predecessors
#print axioms returning_cap_seventeen_twelve_fourteen_predecessors
end NeutralNineCap.EightBulkSeventeenTwelveFourteenPrefix
