import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFirstCropFivePredecessors

/-! A correlated predecessor restriction at the actual first moving crop.
The suffix [a,10,4,5] is transported through its genuine phase7 crop and
the phase8 border. Six further actual edges supply the phase9 inverse.
No independent prefix carry or shorter source word is introduced. -/
namespace NeutralNineCap.EightBulkFirstCropTenFourPrefix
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

def TenFourOptions (a c : Nat) : Prop :=
  (a=4 ∧ c=0) ∨ (a=8 ∧ c=1) ∨ (a=9 ∧ c=0) ∨
  (a=13 ∧ c=1) ∨ (a=14 ∧ c=0) ∨ a=18

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem crop_length_impossible (n : Nat)
    (h : 5=1+(8+n)) : False := by omega

private theorem low_floor_output (h d : Nat) (hh : h≤18) (hd : d≤1)
    (hb : 9≤(h+d)/10+h%10) : h=9 ∨ h=18 := by
  by_cases hsmall : h≤8
  · have hdiv : (h+d)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmod : h%10=h := Nat.mod_eq_of_lt (by omega)
    rw [hdiv,hmod] at hb
    omega
  · by_cases hnine : h=9
    · exact Or.inl hnine
    · have hlo : 10≤h := by omega
      have hdiv : (h+d)/10=1 := by omega
      have hmod : h%10=h-10 := by omega
      rw [hdiv,hmod] at hb
      exact Or.inr (by omega)

private theorem high_floor_output (h d : Nat) (hh : h≤18) (hd : d≤1)
    (hb : 9≤1+(h+d)/10+h%10) : h=8 ∨ h=9 ∨ 17≤h := by
  by_cases hsmall : h≤7
  · have hdiv : (h+d)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmod : h%10=h := Nat.mod_eq_of_lt (by omega)
    rw [hdiv,hmod] at hb
    omega
  · by_cases height : h=8
    · exact Or.inl height
    · by_cases hnine : h=9
      · exact Or.inr (Or.inl hnine)
      · have hlo : 10≤h := by omega
        have hdiv : (h+d)/10=1 := by omega
        have hmod : h%10=h-10 := by omega
        rw [hdiv,hmod] at hb
        exact Or.inr (Or.inr (by omega))

private theorem scalar_inverse (a c d : Nat) (ha : a≤18) (hc : c≤1) (hd : d≤1)
    (hb : 9≤(a+c)/10+((a+c)%10+(a+1)%10+d)/10+
      ((a+c)%10+(a+1)%10)%10) : TenFourOptions a c := by
  let H := (a+c)%10+(a+1)%10
  have hH : H≤18 := by
    have h0 := Nat.mod_lt (a+c) (show 0<10 by decide)
    have h1 := Nat.mod_lt (a+1) (show 0<10 by decide)
    dsimp [H]
    omega
  change 9≤(a+c)/10+(H+d)/10+H%10 at hb
  by_cases hsmall : a≤8
  · have hdiv : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmod : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
    have hnext : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    have hvalue : H=2*a+1+c := by
      dsimp [H]
      rw [hmod,hnext]
      omega
    have hlow : 9≤(H+d)/10+H%10 := by
      simpa only [hdiv,Nat.zero_add] using hb
    rcases low_floor_output H d hH hd hlow with h9|h18
    · have hv : a=4 ∧ c=0 := by omega
      exact Or.inl hv
    · have hv : a=8 ∧ c=1 := by omega
      exact Or.inr (Or.inl hv)
  · by_cases hnine : a=9
    · rcases bit_options c hc with hc0|hc1
      · exact Or.inr (Or.inr (Or.inl ⟨hnine,hc0⟩))
      · have hvalue : H=0 := by
          simp only [H,hnine,hc1,Nat.reduceAdd,Nat.reduceMod]
        have hdiv : (a+c)/10=1 := by
          simp only [hnine,hc1,Nat.reduceAdd,Nat.reduceDiv]
        rw [hvalue,hdiv] at hb
        have hdd : d/10=0 := Nat.div_eq_of_lt (by omega)
        simp only [Nat.zero_add,Nat.zero_mod,hdd,Nat.add_zero] at hb
        omega
    · have hlo : 10≤a := by omega
      have hdiv : (a+c)/10=1 := by omega
      have hmod : (a+c)%10=a+c-10 := by omega
      have hnext : (a+1)%10=a+1-10 := by omega
      have hvalue : H+19=2*a+c := by
        dsimp [H]
        rw [hmod,hnext]
        omega
      have hhigh : 9≤1+(H+d)/10+H%10 := by
        simpa only [hdiv] using hb
      rcases high_floor_output H d hH hd hhigh with h8|h9|h17
      · have hv : a=13 ∧ c=1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl hv)))
      · have hv : a=14 ∧ c=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))
      · have hv : a=18 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv))))

private theorem zero_ten_prefix_carry (q c : Nat) (hq : q≤1)
    (h : PrefixOptions 0 (10+q) c) : c=1 := by
  simp only [PrefixOptions,Nat.sub_zero,Nat.mul_one,Nat.reduceAdd] at h
  rcases h with ⟨_,hc⟩|⟨hlarge,_⟩
  · exact hc
  · rcases hlarge with h15|h16|h17 <;> omega

private theorem quotient_bound (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem carry_one_lower (b c : Nat) (hc : c≤1)
    (h : (b+c)/10=1) : 9≤b := by omega

private theorem aligned_ten_four (P : List Nat) (l a : Nat)
    (ha : a≤18) (hc : exitCarry P l≤1) :
    aligned (P++[a,10,4,5]) l 0=
      aligned P l ((a+1)/10)++
        [(a+exitCarry P l)%10+(a+1)%10,(a+exitCarry P l)/10,9,10] := by
  have hq : (a+exitCarry P l)/10≤1 := by omega
  have hdiv : (10+(a+exitCarry P l)/10)/10=1 := by omega
  have hmod : (10+(a+exitCarry P l)/10)%10=(a+exitCarry P l)/10 := by omega
  have hr : exitCarry [a,10,4,5].reverse 0=(a+1)/10 := by
    simp [exitCarry]
  have hs : aligned [a,10,4,5] (exitCarry P l) 0=
      [(a+exitCarry P l)%10+(a+1)%10,(a+exitCarry P l)/10,9,10] := by
    simp [NeutralRunInverse.aligned,digits,exitCarry,hdiv,hmod]
  rw [aligned_append,hr,hs]

private theorem image8 (a c q : Nat) (ha : a≤18) (hc : c≤1) (hq : q≤1) :
    evenTail [a,q,9,10,10] c 0 4=
      [q+(a+c)/10+a%10,10+q,0,2,5] := by
  have hp : (a+c)/10≤1 := by omega
  have hfd : (q+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hfm : (q+(a+c)/10)%10=q+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hrd : (q+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hrm : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by omega)
  have hsum : 9+(q+1)=10+q := by omega
  simp [evenTail,digits,exitCarry,hfd,hfm,hrd,hrm,hsum]

private theorem actual_eighth_prefix (r : Nat)
    (R7 R8 R9 P : List Nat) (a : Nat)
    (hroot : wordAt r 7++R7=P++[a,10,4,5])
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9)) :
    ∃ P8, wordAt r 8++R8=P8++
      [(a+exitCarry P (lowInAt r 7))%10+(a+1)%10,
        (a+exitCarry P (lowInAt r 7))/10,9,10,10] := by
  have ha : a≤18 := h7.1 a (by rw [hroot]; simp)
  have hc : exitCarry P (lowInAt r 7)≤1 :=
    exit_bound P (lowInAt r 7) (lowInAt_le r 7) (fun x hx =>
      h7.1 x (by rw [hroot]; exact List.mem_append_left [a,10,4,5] hx))
  have hcrop := (EightBulkOuterTail.first_crop_outer_tail r R7 R8 R9 h7 h8).2.2.2
  rw [hroot,aligned_ten_four P (lowInAt r 7) a ha hc] at hcrop
  cases hw : aligned P (lowInAt r 7) ((a+1)/10) with
  | nil =>
      rw [hw] at hcrop
      have hl := congrArg List.length hcrop
      have hn : 5=1+(8+R8.length) := by
        simpa only [List.length_append,List.length_cons,List.length_nil,
          EightBulkWidth.wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] using hl
      exact False.elim (crop_length_impossible R8.length hn)
  | cons v P8 =>
      rw [hw] at hcrop
      refine ⟨P8,?_⟩
      have hh := congrArg List.tail hcrop
      simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append] using hh.symm

private theorem actual_ninth_image (r : Nat) (R8 R9 P8 : List Nat) (a q : Nat)
    (ha : a≤18) (hq : q≤1)
    (hrow : wordAt r 8++R8=P8++[a,q,9,10,10])
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9)) :
    ∃ P9, wordAt r 9++R9=P9++
      [q+(a+exitCarry P8 (lowInAt r 8))/10+a%10,10+q,0,2] := by
  have hc : exitCarry P8 (lowInAt r 8)≤1 :=
    exit_bound P8 (lowInAt r 8) (lowInAt_le r 8) (fun x hx =>
      h8.1 x (by rw [hrow]; exact List.mem_append_left [a,q,9,10,10] hx))
  have hw := existingFivePrefixWindowEight r
    (wordAt r 8++R8) (wordAt r 9++R9) h8
  obtain ⟨P9,hs⟩ := even_window_split P8 [q,9,10,10] a
    (lowInAt r 8) 0 4 (highAAt r 8)
  have he := hs.symm.trans (by simpa only [hrow] using hw)
  rw [image8 a (exitCarry P8 (lowInAt r 8)) q ha hc hq] at he
  have hh :
      (P9++[q+(a+exitCarry P8 (lowInAt r 8))/10+a%10,10+q,0,2])++[5]=
      (wordAt r 9++R9)++[5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
  exact ⟨P9,(List.append_cancel_right hh).symm⟩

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

/-- Eight genuine edges determine the coefficient and the carry of the
same actual phase7 prefix. The first edge is the moving crop. The final
alternative retains both possible prefix carries at coefficient18. -/
theorem phase7_ten_four_prefix_options (r : Nat)
    (R7 R8 R9 R10 R11 R12 R13 R14 R15 P : List Nat) (a : Nat)
    (hroot : wordAt r 7++R7=P++[a,10,4,5])
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13))
    (h13 : Accept (rightFrameAtCut r 13) (wordAt r 13++R13) (wordAt r 14++R14))
    (h14 : Accept (rightFrameAtCut r 14) (wordAt r 14++R14) (wordAt r 15++R15)) :
    TenFourOptions a (exitCarry P (lowInAt r 7)) := by
  have ha : a≤18 := h7.1 a (by rw [hroot]; simp)
  let c := exitCarry P (lowInAt r 7)
  have hc : c≤1 := exit_bound P (lowInAt r 7) (lowInAt_le r 7)
    (fun x hx => h7.1 x (by rw [hroot]; exact List.mem_append_left [a,10,4,5] hx))
  let q := (a+c)/10
  let H := (a+c)%10+(a+1)%10
  have hq : q≤1 := quotient_bound a c ha hc
  have hshort : wordAt r 7++R7=(P++[a,10,4])++[5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨Q,d,_,Q9,_,z,_,hs,_,_,hQ9,_,hr⟩ :=
    EightBulkFirstCropFive.first_crop_five_extension r
      R7 R8 R9 R10 R11 R12 R13 (P++[a,10,4]) hshort h7 h8 h9 h10 h11 h12
  have hlast : (P++[a,10])++[4]=Q++[d] := by
    have hh : ((P++[a,10])++[4])++[5]=(Q++[d])++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot.symm.trans hs
    exact List.append_cancel_right hh
  have hd : d=4 := (last_cell_eq (P++[a,10]) Q 4 d hlast).symm
  subst d
  have hz : z=0 ∧ exitCarry Q9 (lowInAt r 9)=1 := by
    rcases hr with h4|h26
    · exact ⟨h4.2.2.1,h4.2.2.2.1⟩
    · rcases h26.1 with h2|h6
      · exact False.elim ((by decide : (4 : Nat) ≠ 2) h2)
      · exact False.elim ((by decide : (4 : Nat) ≠ 6) h6)
  obtain ⟨P8,h8row⟩ := actual_eighth_prefix r R7 R8 R9 P a hroot h7 h8
  change wordAt r 8++R8=P8++[H,q,9,10,10] at h8row
  have hH : H≤18 := h8.1 H (by rw [h8row]; simp)
  let c8 := exitCarry P8 (lowInAt r 8)
  have hc8 : c8≤1 := exit_bound P8 (lowInAt r 8) (lowInAt_le r 8)
    (fun x hx => h8.1 x (by rw [h8row]; exact List.mem_append_left [H,q,9,10,10] hx))
  let B := q+(H+c8)/10+H%10
  obtain ⟨P9,h9row⟩ := actual_ninth_image r R8 R9 P8 H q hH hq h8row h8
  change wordAt r 9++R9=P9++[B,10+q,0,2] at h9row
  rw [hz.1] at hQ9
  have hsame : (P9++[B,10+q])++[0,2]=Q9++[0,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h9row.symm.trans hQ9
  have hQ : Q9=P9++[B,10+q] := (List.append_cancel_right hsame).symm
  have hn := hz.2
  rw [hQ] at hn
  have hopts := actual_ninth_options r R9 R10 R11 R12 R13 R14 R15
    (P9++[B]) (10+q) 0 (by decide)
    (by simpa only [Nat.mul_zero,List.append_assoc,List.singleton_append] using h9row)
    (by simpa only [Nat.sub_zero,List.append_assoc,List.singleton_append] using hn)
    h9 h10 h11 h12 h13 h14
  have hBexit : exitCarry (P9++[B]) (lowInAt r 9)=1 :=
    zero_ten_prefix_carry q (exitCarry (P9++[B]) (lowInAt r 9)) hq hopts
  let c9 := exitCarry P9 (lowInAt r 9)
  have hc9 : c9≤1 := exit_bound P9 (lowInAt r 9) (lowInAt_le r 9)
    (fun x hx => h9.1 x (by rw [h9row]; exact List.mem_append_left [B,10+q,0,2] hx))
  have hBq : (B+c9)/10=1 := by
    simpa only [exit_append,exitCarry,c9] using hBexit
  have hBlo : 9≤B := carry_one_lower B c9 hc9 hBq
  exact scalar_inverse a c c8 ha hc hc8 hBlo

#print axioms phase7_ten_four_prefix_options
end NeutralNineCap.EightBulkFirstCropTenFourPrefix
