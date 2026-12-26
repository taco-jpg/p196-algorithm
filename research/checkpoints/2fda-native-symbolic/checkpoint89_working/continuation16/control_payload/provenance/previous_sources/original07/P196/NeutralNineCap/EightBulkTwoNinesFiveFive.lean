import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThreeNinesFiveFive
import P196.NeutralNineCap.EightBulkClosingPrefix
import P196.NeutralNineCap.EightBulkTenPhaseTwo

/-! The two-nine branch retains every actual prefix through the first
crop. The true phase5..14 continuation, the exact zero-pad prefix window,
and the earlier three-nine obstruction restrict its preceding coefficient.
No returned row is replaced and no temporal clock is reset. -/
namespace NeutralNineCap.EightBulkTwoNinesFiveFive
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTwoNinesPrefixBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkNineFiveFive
    `NeutralNineCap.EightBulkNineFiveFive.prefix_bound))

macro "existingTwoNinesSmallSeven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTenPhaseTwo
    `NeutralNineCap.EightBulkTenPhaseTwo.phase_seven_small_predecessor_impossible))

private theorem odd_terminal_two (b c : Nat)
    (hb : b=5 ∨ b=6) (hc : c≤1) :
    oddTail [b,2] c 5=[2*b+c,4,10] := by
  have hd : (b+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (b+c)%10=b+c := Nat.mod_eq_of_lt (by omega)
  have hm' : b%10=b := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hm'] <;> omega

private theorem even_terminal_four (u c : Nat)
    (hu : 10≤u ∧ u≤13) (hc : c≤1) :
    evenTail [u,4] c 1 0=[u-5,5] := by
  have hd : (u+c)/10=1 := by omega
  have hm : u%10=u-10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm] <;> omega

private theorem phase5_five_six_two_reset
    (r : Nat) (R : Nat → List Nat) (P5 : List Nat) (b : Nat)
    (hb : b=5 ∨ b=6)
    (hroot : wordAt r 5++R 5=P5++[b,2])
    (hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    exitCarry P5 (lowInAt r 5)=0 := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  let c := exitCarry P5 (lowInAt r 5)
  have hc : c≤1 := exit_bound P5 (lowInAt r 5) (lowInAt_le r 5) (by
    intro x hx
    apply h5.1 x
    rw [hroot]
    exact List.mem_append_left _ hx)
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [b,2] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R 6=P6++[2*b+c,4] := by
    have he := hw5.symm.trans (by
      simpa only [hroot] using
        existingCorridorRefinementWindow5 r _ _ h5)
    change P6++oddTail [b,2] c 5=(wordAt r 6++R 6)++[10] at he
    rw [odd_terminal_two b c hb hc] at he
    have hh : (P6++[2*b+c,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let e := exitCarry P6 (lowInAt r 6)
  have he : e≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro x hx
    apply h6.1 x
    rw [hs6]
    exact List.mem_append_left _ hx)
  obtain ⟨P7,hw6⟩ := even_window_split P6 [4] (2*b+c)
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R 7=P7++[2*b+c-5] := by
    have hh := hw6.symm.trans (by
      simpa only [hs6,Nat.zero_add] using
        existingCorridorRefinementWindow6 r _ _ h6)
    change P7++evenTail [2*b+c,4] e 1 0=(wordAt r 7++R 7)++[5] at hh
    rw [even_terminal_four (2*b+c) e (by omega) he] at hh
    have hh' : (P7++[2*b+c-5])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hopts := EightBulkCropPredecessor.first_crop_source_terminal r
    (R 7) (R 8) (R 9) (R 10) (R 11) P7 (2*b+c-5) hs7
    (hsteps 7 (by decide) (by decide)) (hsteps 8 (by decide) (by decide))
    (hsteps 9 (by decide) (by decide)) (hsteps 10 (by decide) (by decide))
  change c=0
  rcases hopts with h0|h2|h5|h7 <;> omega

private theorem odd_low_six_two (d c : Nat)
    (hd : d=5 ∨ d=6) (hc : c≤1) :
    oddTail [d,6,2] c 5=[2*d+c,12,4,10] := by
  have hq : (d+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (d+c)%10=d+c := Nat.mod_eq_of_lt (by omega)
  have hm' : d%10=d := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hm'] <;> omega

private theorem even_twelve_four (u c : Nat)
    (hu : 10≤u ∧ u≤13) (hc : c≤1) :
    evenTail [u,12,4] c 1 0=[u-6,7,5] := by
  have hq : (u+c)/10=1 := by omega
  have hm : (u+1)%10=u-9 := by omega
  simp [evenTail,digits,exitCarry,hq,hm] <;> omega

private theorem phase5_low_six_two_options
    (r : Nat) (R : Nat → List Nat) (P5 : List Nat) (d : Nat)
    (hd : d=5 ∨ d=6)
    (hroot : wordAt r 5++R 5=P5++[d,6,2])
    (hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    d=6 ∧ exitCarry P5 (lowInAt r 5)=1 := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  let c := exitCarry P5 (lowInAt r 5)
  have hc : c≤1 := exit_bound P5 (lowInAt r 5) (lowInAt_le r 5) (by
    intro x hx
    apply h5.1 x
    rw [hroot]
    exact List.mem_append_left _ hx)
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [d,6,2] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R 6=P6++[2*d+c,12,4] := by
    have he := hw5.symm.trans (by
      simpa only [hroot] using existingCorridorRefinementWindow5 r _ _ h5)
    change P6++oddTail [d,6,2] c 5=(wordAt r 6++R 6)++[10] at he
    rw [odd_low_six_two d c hd hc] at he
    have hh : (P6++[2*d+c,12,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let e := exitCarry P6 (lowInAt r 6)
  have he : e≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro x hx
    apply h6.1 x
    rw [hs6]
    exact List.mem_append_left _ hx)
  obtain ⟨P7,hw6⟩ := even_window_split P6 [12,4] (2*d+c)
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R 7=P7++[2*d+c-6,7] := by
    have hh := hw6.symm.trans (by
      simpa only [hs6,Nat.zero_add] using existingCorridorRefinementWindow6 r _ _ h6)
    change P7++evenTail [2*d+c,12,4] e 1 0=(wordAt r 7++R 7)++[5] at hh
    rw [even_twelve_four (2*d+c) e (by omega) he] at hh
    have hh' : (P7++[2*d+c-6,7])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hshort : wordAt r 7++R 7=(P7++[2*d+c-6])++[7] := by
    simpa only [List.append_assoc,List.singleton_append] using hs7
  obtain ⟨V7,b,V8,V9,V10,hV7,hopts,_,_,_,_⟩ :=
    EightBulkCorridorAdvance.first_crop_seven_extension r
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      (P7++[2*d+c-6]) hshort
      (hsteps 7 (by decide) (by decide)) (hsteps 8 (by decide) (by decide))
      (hsteps 9 (by decide) (by decide)) (hsteps 10 (by decide) (by decide))
      (hsteps 11 (by decide) (by decide)) (hsteps 12 (by decide) (by decide))
  have hb : b=2*d+c-6 := by
    have hh : (V7++[b])++[7]=(P7++[2*d+c-6])++[7] := by
      simpa only [List.append_assoc,List.singleton_append] using hV7.symm.trans hs7
    have hl := congrArg (fun L : List Nat => L.getLastD 0) (List.append_cancel_right hh)
    simpa only [List.getLastD_concat] using hl
  change d=6 ∧ c=1
  rcases hopts with h2|h7 <;> omega

private theorem odd_eleven_six_six :
    oddTail [11,6,6,2] 0 5=[2,13,12,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem even_two_thirteen (c : Nat) (hc : c≤1) :
    evenTail [2,13,12,4] c 1 0=[6,7,7,5] := by
  have hd : (2+c)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd]

private theorem phase5_eleven_zero_impossible
    (r : Nat) (R : Nat → List Nat) (P5 : List Nat)
    (hroot : wordAt r 5++R 5=P5++[11,6,6,2])
    (hc : exitCarry P5 (lowInAt r 5)=0)
    (hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [11,6,6,2] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R 6=P6++[2,13,12,4] := by
    have he := hw5.symm.trans (by
      simpa only [hroot] using existingCorridorRefinementWindow5 r _ _ h5)
    rw [hc,odd_eleven_six_six] at he
    have hh : (P6++[2,13,12,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let e := exitCarry P6 (lowInAt r 6)
  have he : e≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro x hx
    apply h6.1 x
    rw [hs6]
    exact List.mem_append_left _ hx)
  obtain ⟨P7,hw6⟩ := even_window_split P6 [13,12,4] 2
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R 7=P7++[6,7,7] := by
    have hh := hw6.symm.trans (by
      simpa only [hs6,Nat.zero_add] using existingCorridorRefinementWindow6 r _ _ h6)
    change P7++evenTail [2,13,12,4] e 1 0=(wordAt r 7++R 7)++[5] at hh
    rw [even_two_thirteen e he] at hh
    have hh' : (P7++[6,7,7])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  exact existingTwoNinesSmallSeven r R P7 6 (by decide) (by decide) hs7
    (fun t ht0 ht1 => hsteps t (by omega) (by omega))

private theorem image0 (z c : Nat) (hz : z≤9) (hc : (z+c)/10=0) :
    evenTail [z,9,9,5,5,1,4] c 1 0=[9+z,18,14,10,6,5,5] := by
  have hm : z%10=z := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hc,hm]

private theorem image1 (z c : Nat) (hz : z≤9) (hc : c≤1) :
    oddTail [9+z,18,14,10,6,5] c 5=
      [(9+z+c)%10+z,17+(9+z+c)/10,10,1,13,10,10] := by
  have hd : (18+(9+z+c)/10)/10=1 := by omega
  have hm : (18+(9+z+c)/10)%10=8+(9+z+c)/10 := by omega
  have hzmod : (9+z+1)%10=z := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hzmod] <;> omega

private theorem image2 (L q c : Nat) (hL : L≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [L,17+q,10,1,13,10] c 1 0=
      [7+q+(L+c)/10+(L+1)%10,9+q,2,5,5,2] := by
  have hd : (17+q+(L+c)/10)/10=1 := by omega
  have hm : (17+q+(L+c)/10)%10=7+q+(L+c)/10 := by omega
  have hd' : (17+q+1)/10=1 := by omega
  have hm' : (17+q+1)%10=8+q := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hd',hm'] <;> omega

private theorem image3 (M q c : Nat) (hM : M≤18) (hq : q≤1) (hc : c≤1) :
    oddTail [M,9+q,2,5,5] c 2=
      [(M+c)%10+(M+q)%10,
       (9+q+(M+c)/10)%10+(9+q)%10,
       4+(9+q+(M+c)/10)/10,10,10,4] := by
  have hp : (M+c)/10≤1 := by omega
  have hr : (9+q+(M+c)/10)/10≤1 := by omega
  have hd : (2+(9+q+(M+c)/10)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+(9+q+(M+c)/10)/10)%10=2+(9+q+(M+c)/10)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hqr : (9+q)/10=q := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hqr] <;> omega

private theorem image4 (N v r c : Nat)
    (hN : N≤18) (hv : v≤18) (hr : r≤1) (hc : c≤1) :
    evenTail [N,v,4+r,10,10] c 0 4=
      [(v+(N+c)/10)%10+(N+v/10)%10,
       4+r+(v+(N+c)/10)/10+v%10,5+r,2,5] := by
  have hp : (N+c)/10≤1 := by omega
  have hq : (v+(N+c)/10)/10≤1 := by omega
  have hd : (4+r+(v+(N+c)/10)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+r+(v+(N+c)/10)/10)%10=4+r+(v+(N+c)/10)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hd' : (4+r+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm' : (4+r+1)%10=5+r := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hd',hm'] <;> omega

private theorem small_d_forces_first_bit
    (q p t r v d : Nat) (hq : q≤1) (hp : p≤1) (ht : t≤1)
    (hr : r=(9+q+p)/10) (hv : v=(9+q+p)%10+(9+q)%10)
    (hd : d=4+r+(v+t)/10+v%10) (hd9 : d≤9) :
    q=1 ∧ r=1 ∧ v=p ∧ d=5+p := by
  have hq1 : q=1 := by
    by_cases h0 : q=0
    · have hpopt : p=0 ∨ p=1 := by omega
      rcases hpopt with hp0|hp1
      · have hr0 : r=0 := by
          simpa only [h0,hp0,Nat.add_zero,Nat.reduceDiv] using hr
        have hv18 : v=18 := by
          simpa only [h0,hp0,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using hv
        have hdiv : (v+t)/10=1 := by omega
        have hmod : v%10=8 := by omega
        omega
      · have hr1 : r=1 := by
          simpa only [h0,hp1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hr
        have hv9 : v=9 := by
          simpa only [h0,hp1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hv
        have hmod : v%10=9 := by omega
        omega
    · omega
  have hr1 : r=1 := by omega
  have hvp : v=p := by omega
  have hdiv : (v+t)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmod : v%10=v := Nat.mod_eq_of_lt (by omega)
  exact ⟨hq1,hr1,hvp,by omega⟩

private theorem prefix_options (N c4 c5 F : Nat)
    (hN : N≤18) (hc4 : c4≤1) (hc5 : c5≤1)
    (hF : F=1+(N+c4)/10+N%10) (hcarry : (F+c5)/10=1) :
    (F=9 ∧ (N=8 ∨ N=17)) ∨ F=10 ∨
      (F=11 ∧ N=9 ∧ c4=1) := by
  by_cases hlo : N≤8
  · have hd : (N+c4)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : N%10=N := Nat.mod_eq_of_lt (by omega)
    exact Or.inl ⟨by omega,Or.inl (by omega)⟩
  · by_cases hn : N=9
    · have hd : (N+c4)/10=c4 := by omega
      have hm : N%10=9 := by omega
      by_cases hc0 : c4=0
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr ⟨by omega,hn,by omega⟩)
    · have hd : (N+c4)/10=1 := by omega
      have hm : N%10=N-10 := by omega
      by_cases h17 : N=17
      · exact Or.inl ⟨by omega,Or.inr h17⟩
      · exact Or.inr (Or.inl (by omega))

private theorem source_selection (z c1 c2 c3 L M N : Nat)
    (_hz : z≤9) (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1)
    (hL : L≤18) (hM : M≤18)
    (hq : (9+z+c1)/10=1) (hp : (M+c3)/10=1)
    (hLdef : L=(9+z+c1)%10+z)
    (hMdef : M=8+(L+c2)/10+(L+1)%10)
    (hNdef : N=(M+c3)%10+(M+1)%10)
    (hN : N=8 ∨ N=17) :
    ((z=2 ∨ z=7) ∧ M=13 ∧ c3=1 ∧ N=8) ∨ z=9 := by
  have hlin : L+1=2*z+c1 := by omega
  have hM10 : 10≤M := by
    by_cases h9 : M=9
    · have hc31 : c3=1 := by omega
      have hn0 : N=0 := by
        simpa only [h9,hc31,Nat.reduceAdd,Nat.reduceMod] using hNdef
      omega
    · omega
  have hm : (M+c3)%10=M+c3-10 := by omega
  have hm' : (M+1)%10=M-9 := by omega
  have hMopt : (M=13 ∧ c3=1 ∧ N=8) ∨ (M=18 ∧ c3=0 ∧ N=17) := by
    rcases hN with h8|h17 <;> omega
  have hLopt : (L=4 ∨ L=13) ∨ L=18 := by
    by_cases hlo : L≤8
    · have hd : (L+c2)/10=0 := Nat.div_eq_of_lt (by omega)
      have hlm : (L+1)%10=L+1 := Nat.mod_eq_of_lt (by omega)
      rcases hMopt with h13|h18
      · exact Or.inl (Or.inl (by omega))
      · omega
    · by_cases h9 : L=9
      · have hd : (L+c2)/10=c2 := by omega
        have hlm : (L+1)%10=0 := by omega
        omega
      · have hd : (L+c2)/10=1 := by omega
        have hlm : (L+1)%10=L-9 := by omega
        rcases hMopt with h13|h18
        · exact Or.inl (Or.inr (by omega))
        · exact Or.inr (by omega)
  rcases hLopt with hsmall|h18
  · have hzopt : z=2 ∨ z=7 := by
      rcases hsmall with h4|h13 <;> omega
    have hM13 : M=13 := by
      rcases hMopt with h13|h18
      · exact h13.1
      · have hL18 : L=18 := by
          by_cases hlo : L≤8
          · have hd : (L+c2)/10=0 := Nat.div_eq_of_lt (by omega)
            have hlm : (L+1)%10=L+1 := Nat.mod_eq_of_lt (by omega)
            omega
          · by_cases h9 : L=9
            · have hd : (L+c2)/10=c2 := by omega
              have hlm : (L+1)%10=0 := by omega
              omega
            · have hd : (L+c2)/10=1 := by omega
              have hlm : (L+1)%10=L-9 := by omega
              omega
        omega
    exact Or.inl ⟨hzopt,hM13,by omega,by omega⟩
  · exact Or.inr (by omega)

private theorem zero_pad_four_window (P : List Nat) (J : Nat)
    (hP : exitCarry P 1=1) :
    window (P++[9,1,5,10,10]) 1 0
      [4+exitCarry (P++[9,1,5,10,10]) 1] [J] [] =
      window P 1 0 [0] [J] []++[11,6,6,2,5] := by
  have hlo : digits (P++[9,1,5,10,10]) 1=digits P 1++[0,2,5,0,1] := by
    simp [digits_append,hP,digits]
  have hhi : (digits (P++[9,1,5,10,10]).reverse 0).reverse=
      (digits P.reverse 0).reverse++[9,1,6,1,0] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  have hex : exitCarry (P++[9,1,5,10,10]) 1=1 := by
    simp [exit_append,hP,exitCarry]
  unfold window
  rw [hlo,hhi,hex]
  simp only [List.append_nil,Nat.reduceAdd]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits P 1++[0]) (l₂ := [J]++(digits P.reverse 0).reverse)
    (l₁' := [2,5,0,1,5]) (l₂' := [9,1,6,1,0]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hz

-- Each arithmetic obligation below is independent of the physical row context.
private theorem scalar_quotient_binary (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem scalar_nine_quotient (z c : Nat) (hz : z≤9) (hc : c≤1) :
    (9+z+c)/10≤1 := by omega

private theorem scalar_two_bits_quotient (q p : Nat) (hq : q≤1) (hp : p≤1) :
    (9+q+p)/10≤1 := by omega

private theorem scalar_nine_reset (q : Nat) (hq : q≤1)
    (h : (9+q)/10=0) : q=0 := by omega

private theorem scalar_reset_bound (a c : Nat) (h : (a+c)/10=0) :
    a≤9 := by omega

private theorem scalar_five_plus_bit_options (r : Nat) (hr : r≤1) :
    5+r=5 ∨ 5+r=6 := by omega

private theorem scalar_five_plus_bit_one (d p : Nat)
    (hd : d=6) (hdef : d=5+p) : p=1 := by omega

private theorem scalar_one_plus_mod (t : Nat) (ht : t≤1) :
    (1+t)%10=1+t := by omega

/-- The actual two-nine branch forces a preceding2 or7 and the displayed
same-row phase3, phase5 and phase6 carry interface. This is a necessary
condition for the original complete return, not a constructed return. -/
theorem returning_full_two_nines_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z : Nat)
    (hroot : word 0++R 0=P++[z,9,9,5,5,1,4]) :
    (z=2 ∨ z=7) ∧
    ∃ P3 P5 P6,
      word 3++R 3=P3++[13,10,2,5,5] ∧ exitCarry P3 0=1 ∧
      word 5++R 5=P5++[9,6,6,2] ∧ exitCarry P5 0=1 ∧
      word 6++R 6=P6++[9,13,12,4] ∧ exitCarry P6 1=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h0 : X 0=P++[z,9,9,5,5,1,4] := hroot
  have hz18 : z≤18 := hW.source_bounded 0 (by decide) z (by rw [h0]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := existingTwoNinesPrefixBound X C _ hW 0 (by decide) P _ h0
  have hs : word 0++R 0=(P++[z,9])++[9,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hzero := EightBulkNineFiveFive.returning_full_nine_five_five_prefix_zero
    k R hk h (P++[z,9]) hs
  have hzq1 : (z+c0)/10≤1 := scalar_quotient_binary z c0 hz18 hc0
  have hzq : (z+c0)/10=0 := by
    rw [exit_append] at hzero
    change (9+(z+c0)/10)/10=0 at hzero
    exact scalar_nine_reset ((z+c0)/10) hzq1 hzero
  have hz9 : z≤9 := scalar_reset_bound z c0 hzq
  obtain ⟨P1,hw0⟩ := even_window_split P [9,9,5,5,1,4] z (C 0) 1 0 9
  have h1 : X 1=P1++[9+z,18,14,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change P1++evenTail [z,9,9,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [image0 z c0 hz9 hzq] at he
    have hh : (P1++[9+z,18,14,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := existingTwoNinesPrefixBound X C _ hW 1 (by decide) P1 _ h1
  let q := (9+z+c1)/10
  let L := (9+z+c1)%10+z
  have hq : q≤1 := scalar_nine_quotient z c1 hz9 hc1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [9+z,18,14,10,6,5] (C 1) 5
  have h2 : X 2=P2++[L,17+q,10,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [9+z,18,14,10,6,5] c1 5=X 2++[10] at he
    rw [image1 z c1 hz9 hc1] at he
    have hh : (P2++[L,17+q,10,1,13,10])++[10]=X 2++[10] := by
      simpa only [L,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hL : L≤18 := hW.source_bounded 2 (by decide) L (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := existingTwoNinesPrefixBound X C _ hW 2 (by decide) P2 _ h2
  let M := 7+q+(L+c2)/10+(L+1)%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [17+q,10,1,13,10] L (C 2) 1 0 9
  have h3 : X 3=P3++[M,9+q,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [L,17+q,10,1,13,10] c2 1 0=X 3++[2] at he
    rw [image2 L q c2 hL hq hc2] at he
    have hh : (P3++[M,9+q,2,5,5])++[2]=X 3++[2] := by
      simpa only [M,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hM : M≤18 := hW.source_bounded 3 (by decide) M (by rw [h3]; simp)
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := existingTwoNinesPrefixBound X C _ hW 3 (by decide) P3 _ h3
  let p := (M+c3)/10
  let N := (M+c3)%10+(M+q)%10
  let v := (9+q+p)%10+(9+q)%10
  let r := (9+q+p)/10
  have hp : p≤1 := scalar_quotient_binary M c3 hM hc3
  have hr : r≤1 := scalar_two_bits_quotient q p hq hp
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [M,9+q,2,5,5] (C 3) 2
  have h4 : X 4=P4++[N,v,4+r,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [M,9+q,2,5,5] c3 2=X 4++[4] at he
    rw [image3 M q c3 hM hq hc3] at he
    have hh : (P4++[N,v,4+r,10,10])++[4]=X 4++[4] := by
      simpa only [N,v,r,p,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hN : N≤18 := hW.source_bounded 4 (by decide) N (by rw [h4]; simp)
  have hv : v≤18 := hW.source_bounded 4 (by decide) v (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := existingTwoNinesPrefixBound X C _ hW 4 (by decide) P4 _ h4
  let t := (N+c4)/10
  let F := (v+t)%10+(N+v/10)%10
  let d := 4+r+(v+t)/10+v%10
  have ht : t≤1 := scalar_quotient_binary N c4 hN hc4
  obtain ⟨P5,hw4⟩ := even_window_split P4 [v,4+r,10,10] N (C 4) 0 4 9
  have h5 : X 5=P5++[F,d,5+r,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [N,v,4+r,10,10] c4 0 4=X 5++[5] at he
    rw [image4 N v r c4 hN hv hr hc4] at he
    have hh : (P5++[F,d,5+r,2])++[5]=X 5++[5] := by
      simpa only [F,d,t,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ ht
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t
        (Nat.lt_trans ht (by decide : 15<19)))
  have hs5 : wordAt 0 5++R 5=(P5++[F,d])++[5+r,2] := by
    change X 5=(P5++[F,d])++[5+r,2]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h5
  have hreset := phase5_five_six_two_reset 0 R (P5++[F,d]) (5+r)
    (scalar_five_plus_bit_options r hr) hs5 hsteps
  let e5 := exitCarry (P5++[F]) 0
  have he5 : e5≤1 := by
    apply existingTwoNinesPrefixBound X C _ hW 5 (by decide) (P5++[F]) [d,5+r,2]
    simpa only [List.append_assoc,List.singleton_append] using h5
  have hdexit : (d+e5)/10=0 := by
    change exitCarry (P5++[F,d]) 0=0 at hreset
    have hh : P5++[F,d]=(P5++[F])++[d] := by
      simp only [List.append_assoc,List.singleton_append]
    rw [hh,exit_append] at hreset
    simpa only [exitCarry,e5] using hreset
  have hd9 : d≤9 := scalar_reset_bound d e5 hdexit
  obtain ⟨hq1,hr1,hvp,hdp⟩ := small_d_forces_first_bit q p t r v d
    hq hp ht rfl rfl rfl hd9
  have hs5' : wordAt 0 5++R 5=(P5++[F])++[d,6,2] := by
    change X 5=(P5++[F])++[d,6,2]
    simpa only [hr1,Nat.reduceAdd,List.append_assoc,List.singleton_append] using h5
  obtain ⟨hd6,he51⟩ := phase5_low_six_two_options 0 R (P5++[F]) d
    (by rw [hdp]; exact scalar_five_plus_bit_options p hp) hs5' hsteps
  have hp1 : p=1 := scalar_five_plus_bit_one d p hd6 hdp
  have hv1 : v=1 := hvp.trans hp1
  have hFdef : F=1+(N+c4)/10+N%10 := by
    have hm : (1+t)%10=1+t := scalar_one_plus_mod t ht
    simp only [F,hv1,Nat.reduceDiv,Nat.add_zero,hm,t]
  have h5' : X 5=P5++[F,6,6,2] := by
    simpa only [hd6,hr1,Nat.reduceAdd] using h5
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := existingTwoNinesPrefixBound X C _ hW 5 (by decide) P5 _ h5'
  have hFexit : (F+c5)/10=1 := by
    change exitCarry (P5++[F]) 0=1 at he51
    simpa only [exit_append,exitCarry,c5,C] using he51
  have hoptions := prefix_options N c4 c5 F hN hc4 hc5 hFdef hFexit
  have hF9 : F=9 ∧ (N=8 ∨ N=17) := by
    rcases hoptions with h9|h10|h11
    · exact h9
    · have hs : wordAt 0 5++R 5=P5++[10,6,6,2] := by
        change X 5=P5++[10,6,6,2]
        simpa only [h10] using h5'
      have hh := EightBulkSixSixCorridor.phase5_small_six_six_corridor
        0 R P5 10 (by decide) hs hsteps
      exact False.elim ((by decide : ¬ ((10 : Nat)=9)) hh.1)
    · obtain ⟨hF11,hN9,hc41⟩ := h11
      have hs4 : X 4=P4++[9,1,5,10,10] := by
        simpa only [hN9,hv1,hr1,Nat.reduceAdd] using h4
      have hs5 : X 5=P5++[11,6,6,2] := by simpa only [hF11] using h5'
      have hP4 : bounded P4 := fun x hx => hW.source_bounded 4 (by decide) x (by
        rw [hs4]
        exact List.mem_append_left _ hx)
      have hP5 : bounded P5 := fun x hx => hW.source_bounded 5 (by decide) x (by
        rw [hs5]
        exact List.mem_append_left _ hx)
      have hpw : window P4 1 0 [0] [9] []=P5 := by
        have hh := hW.window4
        rw [hs4,hs5] at hh
        have hc : exitCarry P4 1=1 := hc41
        change window (P4++[9,1,5,10,10]) 1 0
          [4+exitCarry (P4++[9,1,5,10,10]) 1] [9] []=
          P5++[11,6,6,2]++[5] at hh
        rw [zero_pad_four_window P4 9 hc] at hh
        have hcat : window P4 1 0 [0] [9] []++[11,6,6,2,5]=
            P5++[11,6,6,2,5] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
        exact List.append_cancel_right hcat
      have hb : bounded (window P4 1 0 [0] [9] []) := by
        rw [hpw]
        exact hP5
      have hz := EightBulkClosingPrefix.one_prefix_zero_window_exit_zero
        P4 9 hP4 hc41 (by decide) hb
      rw [hpw] at hz
      exact False.elim (phase5_eleven_zero_impossible 0 R P5 hs5 hz hsteps)
  have hMdef : M=8+(L+c2)/10+(L+1)%10 := by
    simp only [M,hq1,Nat.reduceAdd]
  have hNdef : N=(M+c3)%10+(M+1)%10 := by
    simp only [N,hq1]
  have hselect := source_selection z c1 c2 c3 L M N hz9 hc1 hc2 hc3 hL hM
    hq1 hp1 rfl hMdef hNdef hF9.2
  have hselected : (z=2 ∨ z=7) ∧ M=13 ∧ c3=1 ∧ N=8 := by
    rcases hselect with hs|hz
    · exact hs
    · have hthree : word 0++R 0=P++[9,9,9,5,5,1,4] := by
        simpa only [hz] using hroot
      exact False.elim
        (EightBulkThreeNinesFiveFive.returning_full_not_three_nines_five_five_tail
          k R hk h P hthree)
  have hroot5 : wordAt 0 5++R 5=P5++[9,6,6,2] := by
    change X 5=P5++[9,6,6,2]
    simpa only [hF9.1] using h5'
  obtain ⟨_,hc51,P6,h6,hc60⟩ :=
    EightBulkSixSixCorridor.phase5_small_six_six_corridor
      0 R P5 9 (by decide) hroot5 hsteps
  refine ⟨hselected.1,P3,P5,P6,?_,hselected.2.2.1,hroot5,hc51,h6,hc60⟩
  simpa only [hselected.2.1,hq1,Nat.reduceAdd] using h3

/-- Even when the free cap is short, the complete eight-cell bulk supplies
the predecessor before the six-cell suffix. -/
theorem returning_full_two_nines_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[9,9,5,5,1,4]) :
    ∃ P z, P0=P++[z] ∧ (z=2 ∨ z=7) := by
  have hne : P0≠[] := by
    intro hz
    have hbulk : (word 0).length=8 := by rfl
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,hbulk,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P0 with hz|⟨P,z,hP⟩
  · exact False.elim (hne hz)
  · rw [List.concat_eq_append] at hP
    have hs : word 0++R 0=P++[z,9,9,5,5,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    exact ⟨P,z,hP,(returning_full_two_nines_corridor k R hk h P z hs).1⟩

/-- The reported predecessor may be inside the retained bulk collar. -/
theorem returning_cap_two_nines_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[9,9,5,5,1,4]) :
    ∃ P z, word 0++P0=P++[z] ∧ (z=2 ∨ z=7) := by
  apply returning_full_two_nines_predecessor k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_two_nines_corridor
#print axioms returning_full_two_nines_predecessor
#print axioms returning_cap_two_nines_predecessor
end NeutralNineCap.EightBulkTwoNinesFiveFive
