import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFirstCropFivePredecessors

/-! Correlated two-cell predecessors of the actual first-crop terminal5
branch. The real crop and all edges7 through14 are retained. -/
namespace NeutralNineCap.EightBulkFirstCropFivePrefixAlphabet
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFirstCropFivePredecessors

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFivePrefixWindowEight" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkOuterTail
    `NeutralNineCap.EightBulkOuterTail.after8_window))

def LowOptions (a c : Nat) : Prop :=
  (a=0 ∧ c=1) ∨ a=1 ∨ a=5 ∨ (a=6 ∧ c=0)

def MiddleOptions (a c : Nat) : Prop :=
  a=10 ∨ (a=11 ∧ c=0) ∨ (a=12 ∧ c=1) ∨ a=13

def HighOptions (a c : Nat) : Prop :=
  (a=10 ∧ c=1) ∨ a=11 ∨ a=15 ∨ (a=16 ∧ c=0)

def TwoCellOptions (b a c : Nat) : Prop :=
  (b=2 ∧ LowOptions a c) ∨
  (b=4 ∧ MiddleOptions a c) ∨
  (b=6 ∧ HighOptions a c)

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem crop_length_impossible (n : Nat)
    (h : 4=1+(8+n)) : False := by omega

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem aligned_short (P : List Nat) (l a b : Nat)
    (ha : a≤18) (hc : exitCarry P l≤1) (hb : b≤8) :
    aligned (P++[a,b,5]) l 0=
      aligned P l (a/10)++
        [(a+exitCarry P l)%10+a%10,2*b+(a+exitCarry P l)/10,10] := by
  have hq : (a+exitCarry P l)/10≤1 := by omega
  have hb0 : b/10=0 := Nat.div_eq_of_lt (by omega)
  have hbm : b%10=b := Nat.mod_eq_of_lt (by omega)
  have hfd : (b+(a+exitCarry P l)/10)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hfm : (b+(a+exitCarry P l)/10)%10=b+(a+exitCarry P l)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have he : b+(a+exitCarry P l)/10+b=2*b+(a+exitCarry P l)/10 := by omega
  have hr : exitCarry [a,b,5].reverse 0=a/10 := by
    simp [exitCarry,hb0]
  have hs : aligned [a,b,5] (exitCarry P l) 0=
      [(a+exitCarry P l)%10+a%10,2*b+(a+exitCarry P l)/10,10] := by
    simp [NeutralRunInverse.aligned,digits,exitCarry,hb0,hbm,hfd,hfm,he]
  rw [aligned_append,hr,hs]

private theorem image8_two (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,4,10,10] c 0 4=
      [4+(a+c)/10+a%10,5,2,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (4+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+(a+c)/10)%10=4+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image8_four (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,9,10,10] c 0 4=
      [(9+(a+c)/10)%10+(a+1)%10,(a+c)/10,2,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (9+(a+c)/10)/10=(a+c)/10 := by
    rcases bit_options ((a+c)/10) hq with h0|h1
    · rw [h0] <;> rfl
    · rw [h1] <;> rfl
  have hnext : (10+(a+c)/10)/10=1 := by omega
  have hm : (10+(a+c)/10)%10=(a+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hnext,hm]

private theorem image8_six (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,13,10,10] c 0 4=
      [3+(a+c)/10+(a+1)%10,5,2,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (13+(a+c)/10)/10=1 := by omega
  have hm : (13+(a+c)/10)%10=3+(a+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem positive_five_options (a c : Nat) (ha : 3≤a)
    (h : PrefixOptions 1 a c) : (a=5 ∨ a=6 ∨ a=7) ∧ c=0 := by
  simp only [PrefixOptions,Nat.sub_self,Nat.mul_zero,Nat.zero_add] at h
  rcases h with ⟨hsmall,_⟩|⟨hlarge,hc⟩
  · rcases hsmall with h0|h1|h2 <;> omega
  · exact ⟨hlarge,hc⟩

private theorem inverse_two_image (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h : 4+(a+c)/10+a%10=5 ∨
      4+(a+c)/10+a%10=6 ∨ 4+(a+c)/10+a%10=7) :
    a=1 ∨ a=2 ∨ a=3 ∨ a=10 ∨ a=11 ∨ a=12 := by
  by_cases hsmall : a≤8
  · have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    rcases h with h5|h6|h7 <;> omega
  · by_cases hnine : a=9
    · have hq : (a+c)/10≤1 := by omega
      have hm : a%10=9 := by rw [hnine]
      rw [hm] at h
      rcases h with h5|h6|h7 <;> omega
    · have hlo : 10≤a := by omega
      have hd : (a+c)/10=1 := by omega
      have hm : a%10=a-10 := by omega
      rw [hd,hm] at h
      rcases h with h5|h6|h7 <;> omega

private theorem inverse_six_image (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h : 3+(a+c)/10+(a+1)%10=5 ∨
      3+(a+c)/10+(a+1)%10=6 ∨ 3+(a+c)/10+(a+1)%10=7) :
    a=1 ∨ a=2 ∨ a=3 ∨ a=10 ∨ a=11 ∨ a=12 := by
  by_cases hsmall : a≤8
  · have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    rcases h with h5|h6|h7 <;> omega
  · by_cases hnine : a=9
    · have hq : (a+c)/10≤1 := by omega
      have hm : (a+1)%10=0 := by rw [hnine]
      rw [hm] at h
      rcases h with h5|h6|h7 <;> omega
    · have hlo : 10≤a := by omega
      have hd : (a+c)/10=1 := by omega
      have hm : (a+1)%10=a-9 := by omega
      rw [hd,hm] at h
      rcases h with h5|h6|h7 <;> omega

private theorem inverse_four_image (a c n : Nat)
    (hq : (a+c)/10=0)
    (h : PrefixOptions 0 (9+(a+1)%10) n) :
    a=0 ∨ a=1 ∨ a=2 ∨ a=5 ∨ a=6 ∨ a=7 := by
  have ha : a≤9 := by omega
  by_cases hnine : a=9
  · have hm : (a+1)%10=0 := by rw [hnine]
    simp only [hm,Nat.add_zero,PrefixOptions,Nat.sub_zero,Nat.mul_one,
      Nat.reduceAdd] at h
    rcases h with ⟨hsmall,_⟩|⟨hlarge,_⟩
    · rcases hsmall with h0|h1|h2 <;> omega
    · rcases hlarge with h0|h1|h2 <;> omega
  · have hsmall : a≤8 := by omega
    have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    simp only [hm,PrefixOptions,Nat.sub_zero,Nat.mul_one,Nat.reduceAdd] at h
    rcases h with ⟨hsmall,_⟩|⟨hlarge,_⟩
    · rcases hsmall with h0|h1|h2 <;> omega
    · rcases hlarge with h0|h1|h2 <;> omega

private theorem low_inverse (a c : Nat) (hc : c≤1)
    (hq : (a+c)/10=0)
    (h : (a+c)%10+a%10=1 ∨ (a+c)%10+a%10=2 ∨
      (a+c)%10+a%10=3 ∨ (a+c)%10+a%10=10 ∨
      (a+c)%10+a%10=11 ∨ (a+c)%10+a%10=12) :
    LowOptions a c := by
  have hac : a+c<10 := by omega
  have ha : a<10 := by omega
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt hac
  have hm' : a%10=a := Nat.mod_eq_of_lt ha
  rw [hm,hm'] at h
  unfold LowOptions
  rcases bit_options c hc with h0|h1 <;>
    rcases h with he1|he2|he3|he10|he11|he12 <;> omega

private theorem high_inverse (a c : Nat) (ha : a≤18) (hc : c≤1)
    (hq : (a+c)/10=1)
    (h : (a+c)%10+a%10=1 ∨ (a+c)%10+a%10=2 ∨
      (a+c)%10+a%10=3 ∨ (a+c)%10+a%10=10 ∨
      (a+c)%10+a%10=11 ∨ (a+c)%10+a%10=12) :
    HighOptions a c := by
  have hlo : 9≤a := by omega
  by_cases hnine : a=9
  · have hc1 : c=1 := by omega
    simp only [hnine,hc1,Nat.reduceAdd,Nat.reduceMod] at h
    rcases h with he1|he2|he3|he10|he11|he12 <;> omega
  · have ha10 : 10≤a := by omega
    have hm : (a+c)%10=a+c-10 := by omega
    have hm' : a%10=a-10 := by omega
    rw [hm,hm'] at h
    unfold HighOptions
    rcases bit_options c hc with h0|h1 <;>
      rcases h with he1|he2|he3|he10|he11|he12 <;> omega

private theorem middle_inverse (a c : Nat) (ha : a≤18) (hc : c≤1)
    (hq : (a+c)/10=1)
    (h : (a+c)%10+a%10=0 ∨ (a+c)%10+a%10=1 ∨
      (a+c)%10+a%10=2 ∨ (a+c)%10+a%10=5 ∨
      (a+c)%10+a%10=6 ∨ (a+c)%10+a%10=7) :
    MiddleOptions a c := by
  have hlo : 9≤a := by omega
  by_cases hnine : a=9
  · have hc1 : c=1 := by omega
    simp only [hnine,hc1,Nat.reduceAdd,Nat.reduceMod] at h
    rcases h with he0|he1|he2|he5|he6|he7 <;> omega
  · have ha10 : 10≤a := by omega
    have hm : (a+c)%10=a+c-10 := by omega
    have hm' : a%10=a-10 := by omega
    rw [hm,hm'] at h
    unfold MiddleOptions
    rcases bit_options c hc with h0|h1 <;>
      rcases h with he0|he1|he2|he5|he6|he7 <;> omega

private theorem selected_coefficient_bound (b q : Nat)
    (h : (b=2 ∧ q=0) ∨ (b=4 ∧ q=1) ∨ (b=6 ∧ q=1)) : b≤8 := by
  rcases h with h2|h4|h6 <;> omega

private theorem base_lower (a b c : Nat) (ha : 3≤a) : 3≤a+b+c := by omega

private theorem actual_eighth_prefix (r : Nat)
    (R7 R8 R9 P : List Nat) (a b : Nat) (hb : b≤8)
    (hroot : wordAt r 7++R7=P++[a,b,5])
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9)) :
    ∃ P8, wordAt r 8++R8=P8++
      [(a+exitCarry P (lowInAt r 7))%10+a%10,
        2*b+(a+exitCarry P (lowInAt r 7))/10,10,10] := by
  have ha : a≤18 := h7.1 a (by rw [hroot]; simp)
  have hc : exitCarry P (lowInAt r 7)≤1 :=
    exit_bound P (lowInAt r 7) (lowInAt_le r 7) (fun x hx =>
      h7.1 x (by rw [hroot]; exact List.mem_append_left [a,b,5] hx))
  have hcrop := (EightBulkOuterTail.first_crop_outer_tail r R7 R8 R9 h7 h8).2.2.2
  rw [hroot,aligned_short P (lowInAt r 7) a b ha hc hb] at hcrop
  cases hw : aligned P (lowInAt r 7) (a/10) with
  | nil =>
      rw [hw] at hcrop
      have hl := congrArg List.length hcrop
      have hn : 4=1+(8+R8.length) := by
        simpa only [List.length_append,List.length_cons,List.length_nil,
          EightBulkWidth.wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] using hl
      exact False.elim (crop_length_impossible R8.length hn)
  | cons v P8 =>
      rw [hw] at hcrop
      refine ⟨P8,?_⟩
      have hh := congrArg List.tail hcrop
      simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append] using hh.symm

private theorem actual_ninth_image (r : Nat) (R8 R9 P8 T : List Nat) (a b : Nat)
    (hrow : wordAt r 8++R8=P8++[a,b,10,10])
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (himage : evenTail [a,b,10,10] (exitCarry P8 (lowInAt r 8)) 0 4=T++[5]) :
    ∃ P9, wordAt r 9++R9=P9++T := by
  have hw := existingFivePrefixWindowEight r
    (wordAt r 8++R8) (wordAt r 9++R9) h8
  obtain ⟨P9,hs⟩ := even_window_split P8 [b,10,10] a
    (lowInAt r 8) 0 4 (highAAt r 8)
  have he := hs.symm.trans (by simpa only [hrow] using hw)
  rw [himage] at he
  have hh : (P9++T)++[5]=(wordAt r 9++R9)++[5] := by
    simpa only [List.append_assoc] using he
  exact ⟨P9,(List.append_cancel_right hh).symm⟩

private theorem same_ninth_prefix (P Q : List Nat) (a b z : Nat)
    (h : P++[a,b,2]=Q++[z,2]) : b=z ∧ Q=P++[a] := by
  have hh : (P++[a,b])++[2]=(Q++[z])++[2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
  have hs := List.append_cancel_right hh
  have hl : (P++[a])++[b]=Q++[z] := by
    simpa only [List.append_assoc,List.singleton_append] using hs
  have hb := last_cell_eq (P++[a]) Q b z hl
  refine ⟨hb,?_⟩
  rw [hb] at hl
  exact (List.append_cancel_right hl).symm

private theorem actual_ninth_options (r : Nat)
    (R9 R10 R11 R12 R13 R14 R15 P9 : List Nat) (a j : Nat) (hj : j≤1)
    (hroot : wordAt r 9++R9=P9++[a,5*j,2])
    (hcarry : exitCarry (P9++[a]) (lowInAt r 9)=1-j)
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13))
    (h13 : Accept (rightFrameAtCut r 13) (wordAt r 13++R13) (wordAt r 14++R14))
    (h14 : Accept (rightFrameAtCut r 14) (wordAt r 14++R14) (wordAt r 15++R15)) :
    PrefixOptions j a (exitCarry P9 (lowInAt r 9)) := by
  have hs : wordAt r 9++R9=(P9++[a])++[5*j,2] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨Q,x,_,_,hx,hopts,_,_⟩ :=
    phase9_zero_or_five_two_predecessor r
      R9 R10 R11 R12 R13 R14 R15 (P9++[a]) j hj hs hcarry h9 h10 h11 h12 h13 h14
  have hpair : P9++[a]=Q++[x] := by
    have hh : (P9++[a])++[5*j,2]=(Q++[x])++[5*j,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hroot.symm.trans hx
    exact List.append_cancel_right hh
  have hxa : x=a := (last_cell_eq P9 Q a x hpair).symm
  subst x
  have hQ : Q=P9 := (List.append_cancel_right hpair).symm
  simpa only [hQ] using hopts

/-- At every spatial cut, the two coefficients immediately before the
actual terminal5 have the correlated options below. Eight genuine edges,
including the true crop at7, are required. -/
theorem phase7_five_prefix_options (r : Nat)
    (R7 R8 R9 R10 R11 R12 R13 R14 R15 P : List Nat) (a b : Nat)
    (hroot : wordAt r 7++R7=P++[a,b,5])
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13))
    (h13 : Accept (rightFrameAtCut r 13) (wordAt r 13++R13) (wordAt r 14++R14))
    (h14 : Accept (rightFrameAtCut r 14) (wordAt r 14++R14) (wordAt r 15++R15)) :
    TwoCellOptions b a (exitCarry P (lowInAt r 7)) := by
  have ha : a≤18 := h7.1 a (by rw [hroot]; simp)
  let c := exitCarry P (lowInAt r 7)
  have hc : c≤1 := exit_bound P (lowInAt r 7) (lowInAt_le r 7)
    (fun x hx => h7.1 x (by rw [hroot]; exact List.mem_append_left [a,b,5] hx))
  let q := (a+c)/10
  let H := (a+c)%10+a%10
  have hshort : wordAt r 7++R7=(P++[a,b])++[5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨Q,d,_,Q9,_,z,_,hs,ho,_,hQ9,_,hr⟩ :=
    EightBulkFirstCropFive.first_crop_five_extension r
      R7 R8 R9 R10 R11 R12 R13 (P++[a,b]) hshort h7 h8 h9 h10 h11 h12
  have hlast : (P++[a])++[b]=Q++[d] := by
    have hh : ((P++[a])++[b])++[5]=(Q++[d])++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot.symm.trans hs
    exact List.append_cancel_right hh
  have hd : d=b := (last_cell_eq (P++[a]) Q b d hlast).symm
  subst d
  have hQ : Q=P++[a] := (List.append_cancel_right hlast).symm
  have hqQ : exitCarry Q (lowInAt r 7)=q := by
    rw [hQ,exit_append]
    rfl
  have hopt : (b=2 ∧ q=0) ∨ (b=4 ∧ q=1) ∨ (b=6 ∧ q=1) := by
    rw [hqQ] at ho
    exact ho
  have hb8 : b≤8 := selected_coefficient_bound b q hopt
  obtain ⟨P8,h8row⟩ := actual_eighth_prefix r R7 R8 R9 P a b hb8 hroot h7 h8
  change wordAt r 8++R8=P8++[H,2*b+q,10,10] at h8row
  have hH : H≤18 := h8.1 H (by rw [h8row]; simp)
  let c8 := exitCarry P8 (lowInAt r 8)
  have hc8 : c8≤1 := exit_bound P8 (lowInAt r 8) (lowInAt_le r 8)
    (fun x hx => h8.1 x (by rw [h8row]; exact List.mem_append_left [H,2*b+q,10,10] hx))
  rcases hopt with ⟨hb,hq0⟩|⟨hb,hq1⟩|⟨hb,hq1⟩
  · subst b
    refine Or.inl ⟨rfl,?_⟩
    have hz : z=5 ∧ exitCarry Q9 (lowInAt r 9)=0 := by
      rcases hr with h4|h26
      · exact False.elim ((by decide : (2 : Nat) ≠ 4) h4.1)
      · exact ⟨h26.2.1,h26.2.2.1⟩
    have hs8 : wordAt r 8++R8=P8++[H,4,10,10] := by
      simpa only [hq0,Nat.reduceMul,Nat.add_zero] using h8row
    let B := 4+(H+c8)/10+H%10
    obtain ⟨P9,hs9⟩ := actual_ninth_image r R8 R9 P8 [B,5,2] H 4 hs8 h8
      (by simpa only [B] using image8_two H c8 hH hc8)
    rw [hz.1] at hQ9
    have hsame := same_ninth_prefix P9 Q9 B 5 5 (hs9.symm.trans hQ9)
    have hn := hz.2
    rw [hsame.2] at hn
    have hopts := actual_ninth_options r R9 R10 R11 R12 R13 R14 R15 P9 B 1
      (by decide) (by simpa only [Nat.mul_one] using hs9)
      (by simpa only [Nat.sub_self] using hn) h9 h10 h11 h12 h13 h14
    have hBlo : 3≤B := base_lower 4 ((H+c8)/10) (H%10) (by decide)
    have hBopts := (positive_five_options B (exitCarry P9 (lowInAt r 9)) hBlo hopts).1
    have hHopts := inverse_two_image H c8 hH hc8 hBopts
    exact low_inverse a c hc hq0 hHopts
  · subst b
    refine Or.inr (Or.inl ⟨rfl,?_⟩)
    have hz : z=0 ∧ exitCarry Q9 (lowInAt r 9)=1 := by
      rcases hr with h4|h26
      · exact ⟨h4.2.2.1,h4.2.2.2.1⟩
      · rcases h26.1 with h2|h6
        · exact False.elim ((by decide : (4 : Nat) ≠ 2) h2)
        · exact False.elim ((by decide : (4 : Nat) ≠ 6) h6)
    have hs8 : wordAt r 8++R8=P8++[H,9,10,10] := by
      simpa only [hq1,Nat.reduceMul,Nat.reduceAdd] using h8row
    let q8 := (H+c8)/10
    let B := (9+q8)%10+(H+1)%10
    obtain ⟨P9,hs9⟩ := actual_ninth_image r R8 R9 P8 [B,q8,2] H 9 hs8 h8
      (by simpa only [B,q8] using image8_four H c8 hH hc8)
    rw [hz.1] at hQ9
    have hsame := same_ninth_prefix P9 Q9 B q8 0 (hs9.symm.trans hQ9)
    have hq80 : q8=0 := hsame.1
    have hn := hz.2
    rw [hsame.2] at hn
    have hs90 : wordAt r 9++R9=P9++[B,0,2] := by
      simpa only [hq80] using hs9
    have hopts := actual_ninth_options r R9 R10 R11 R12 R13 R14 R15 P9 B 0
      (by decide) (by simpa only [Nat.mul_zero] using hs90)
      (by simpa only [Nat.sub_zero] using hn) h9 h10 h11 h12 h13 h14
    have hBvalue : B=9+(H+1)%10 := by
      simp only [B,hq80,Nat.add_zero,Nat.reduceMod]
    rw [hBvalue] at hopts
    have hHopts := inverse_four_image H c8 (exitCarry P9 (lowInAt r 9)) hq80 hopts
    exact middle_inverse a c ha hc hq1 hHopts
  · subst b
    refine Or.inr (Or.inr ⟨rfl,?_⟩)
    have hz : z=5 ∧ exitCarry Q9 (lowInAt r 9)=0 := by
      rcases hr with h4|h26
      · exact False.elim ((by decide : (6 : Nat) ≠ 4) h4.1)
      · exact ⟨h26.2.1,h26.2.2.1⟩
    have hs8 : wordAt r 8++R8=P8++[H,13,10,10] := by
      simpa only [hq1,Nat.reduceMul,Nat.reduceAdd] using h8row
    let B := 3+(H+c8)/10+(H+1)%10
    obtain ⟨P9,hs9⟩ := actual_ninth_image r R8 R9 P8 [B,5,2] H 13 hs8 h8
      (by simpa only [B] using image8_six H c8 hH hc8)
    rw [hz.1] at hQ9
    have hsame := same_ninth_prefix P9 Q9 B 5 5 (hs9.symm.trans hQ9)
    have hn := hz.2
    rw [hsame.2] at hn
    have hopts := actual_ninth_options r R9 R10 R11 R12 R13 R14 R15 P9 B 1
      (by decide) (by simpa only [Nat.mul_one] using hs9)
      (by simpa only [Nat.sub_self] using hn) h9 h10 h11 h12 h13 h14
    have hBlo : 3≤B := base_lower 3 ((H+c8)/10) ((H+1)%10) (by decide)
    have hBopts := (positive_five_options B (exitCarry P9 (lowInAt r 9)) hBlo hopts).1
    have hHopts := inverse_six_image H c8 hH hc8 hBopts
    exact high_inverse a c ha hc hq1 hHopts

#print axioms phase7_five_prefix_options
end NeutralNineCap.EightBulkFirstCropFivePrefixAlphabet
