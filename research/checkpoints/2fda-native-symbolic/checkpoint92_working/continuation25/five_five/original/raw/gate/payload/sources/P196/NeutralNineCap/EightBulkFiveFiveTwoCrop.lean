import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThreeFivesPredecessors
import P196.NeutralNineCap.EightBulkFirstCropFive
import P196.NeutralNineCap.EightBulkCorridorMiddle

/-! Actual phase3-to-crop restrictions for the original five-five family.
All prefixes and exits are retained from the same returned rows. -/
namespace NeutralNineCap.EightBulkFiveFiveTwoCrop
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFiveFivePredecessors
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFiveFiveTwoCropOpeningZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThreeFivesPredecessors
    `NeutralNineCap.EightBulkThreeFivesPredecessors.opening_prefix_zero))
macro "existingFiveFiveTwoCropFirstImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThreeFivesPredecessors
    `NeutralNineCap.EightBulkThreeFivesPredecessors.extended_first_image))

def LowSource (j c : Nat) : Prop :=
  (j=0 ∧ c=1) ∨ j=1 ∨ j=5 ∨ (j=6 ∧ c=0)

def CropRoute (j c q e h g n : Nat) : Prop :=
  (q=0 ∧ LowSource j c ∧ h=0 ∧
    ((e=5 ∧ g=2 ∧ n=0) ∨ (e=6 ∧ g=4 ∧ n=1) ∨
      (e=7 ∧ g=6 ∧ n=1))) ∨
  (q=1 ∧ ((j=10 ∧ c=1) ∨ (j=15 ∧ c=0)) ∧
    e=6 ∧ h=1 ∧ g=7 ∧ n=0)

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega
private theorem div_one (a : Nat) (ha : 10≤a) (hb : a≤19) :
    a/10=1 := by omega
private theorem large_mod (a : Nat) (ha : 10≤a) (hb : a≤19) :
    a%10=a-10 := by omega
private theorem quotient_bound (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem image3 (j c : Nat) (hj : j≤18) (hc : c≤1) :
    oddTail [j,2,5,5] c 2=
      [(j+c)%10+j%10,4+(j+c)/10,10,10,4] := by
  have hq := quotient_bound j c hj hc
  have hd : (2+(j+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+(j+c)/10)%10=2+(j+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem image4 (K q c : Nat) (hK : K≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [K,4+q,10,10] c 0 4=
      [4+q+(K+c)/10+K%10,5+q,2,5] := by
  have hk := quotient_bound K c hK hc
  have hd : (4+q+(K+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+q+(K+c)/10)%10=4+q+(K+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hr : (4+q+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmr : (4+q+1)%10=4+q+1 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm,hr,hmr] <;> omega

private theorem image5 (e q c : Nat) (hq : q≤1)
    (hreset : (e+c)/10=0) :
    oddTail [e,5+q,2] c 5=[2*e+c,10+2*q,4,10] := by
  have hec : e+c<10 := by omega
  have he : e<10 := by omega
  have hm : (e+c)%10=e+c := Nat.mod_eq_of_lt hec
  have hm' : e%10=e := Nat.mod_eq_of_lt he
  have hdq : (5+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmq : (5+q)%10=5+q := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,
    hreset,hm,hm',hdq,hmq] <;> omega

private theorem image6 (F q c : Nat) (hF : F≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [F,10+2*q,4] c 1 0=
      [2*q+(F+c)/10+(F+1)%10,5+2*q,5] := by
  have hf := quotient_bound F c hF hc
  have hd : (10+2*q+(F+c)/10)/10=1 := by omega
  have hm : (10+2*q+(F+c)/10)%10=2*q+(F+c)/10 := by omega
  have hr : (10+2*q)/10=1 := by omega
  have hmr : (10+2*q)%10=2*q := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hr,hmr]

private theorem fifth_reset (q c : Nat) (hq : q≤1)
    (h : FifthOptions (5+q) c) : c=0 := by
  rcases h with h0|h1|h5|h6 <;> omega

private theorem low_crop_selection (e c d : Nat)
    (he : 4≤e) (hc : c≤1) (hd : d≤1)
    (hF : 2*e+c≤18)
    (hG : (2*e+c+d)/10+(2*e+c+1)%10=2 ∨
      (2*e+c+d)/10+(2*e+c+1)%10=4 ∨
      (2*e+c+d)/10+(2*e+c+1)%10=6) :
    (e=5 ∨ e=6 ∨ e=7) ∧ c=0 := by
  by_cases hlo : 2*e+c≤8
  · have he4 : e=4 := by omega
    have hc0 : c=0 := by omega
    have hq : (2*e+c+d)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (2*e+c+1)%10=9 := by
      simp only [he4,hc0,Nat.reduceMul,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
    rcases hG with h2|h4|h6 <;> omega
  · by_cases h9 : 2*e+c=9
    · have hq : (2*e+c+d)/10≤1 := by omega
      have hm : (2*e+c+1)%10=0 := by rw [h9]
      rcases hG with h2|h4|h6 <;> omega
    · have hq : (2*e+c+d)/10=1 := div_one _ (by omega) (by omega)
      have hm : (2*e+c+1)%10=2*e+c+1-10 :=
        large_mod _ (by omega) (by omega)
      rcases hG with h2|h4|h6 <;> omega

private theorem low_crop_value (e d : Nat)
    (he : e=5 ∨ e=6 ∨ e=7) (hd : d≤1) :
    (2*e+d)/10+(2*e+1)%10=2*e-8 := by
  have hlo : 5≤e := by rcases he with h5|h6|h7 <;> omega
  have hhi : e≤7 := by rcases he with h5|h6|h7 <;> omega
  have hq : (2*e+d)/10=1 := div_one _ (by omega) (by omega)
  have hm : (2*e+1)%10=2*e+1-10 := large_mod _ (by omega) (by omega)
  omega

private theorem low_crop_correlations (e g n : Nat)
    (he : e=5 ∨ e=6 ∨ e=7) (hg : g=2*e-8)
    (ho : (g=2 ∧ n=0) ∨ (g=4 ∧ n=1) ∨ (g=6 ∧ n=1)) :
    (e=5 ∧ g=2 ∧ n=0) ∨ (e=6 ∧ g=4 ∧ n=1) ∨
      (e=7 ∧ g=6 ∧ n=1) := by
  rcases he with h5|h6|h7 <;> rcases ho with h2|h4|h6 <;> omega

private theorem high_crop_selection (e c d : Nat)
    (he : 5≤e) (hc : c≤1) (hd : d≤1)
    (hF : 2*e+c≤18)
    (hG : 2+(2*e+c+d)/10+(2*e+c+1)%10=2 ∨
      2+(2*e+c+d)/10+(2*e+c+1)%10=7) :
    e=6 ∧ c=1 ∧ 2+(2*e+c+d)/10+(2*e+c+1)%10=7 := by
  have hq : (2*e+c+d)/10=1 := div_one _ (by omega) (by omega)
  have hm : (2*e+c+1)%10=2*e+c+1-10 :=
    large_mod _ (by omega) (by omega)
  rcases hG with h2|h7 <;> omega

private theorem low_fifth_inverse (K c e : Nat)
    (hK : K≤18) (hc : c≤1)
    (he : e=4+(K+c)/10+K%10) (ho : e=5 ∨ e=6 ∨ e=7) :
    K=1 ∨ K=2 ∨ K=3 ∨ K=10 ∨ K=11 ∨ K=12 := by
  by_cases hlo : K≤8
  · have hd : (K+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : K%10=K := Nat.mod_eq_of_lt (by omega)
    rcases ho with h5|h6|h7 <;> omega
  · by_cases h9 : K=9
    · have hm : K%10=9 := by rw [h9]
      rcases ho with h5|h6|h7 <;> omega
    · have hd : (K+c)/10=1 := div_one _ (by omega) (by omega)
      have hm : K%10=K-10 := large_mod _ (by omega) (by omega)
      rcases ho with h5|h6|h7 <;> omega

private theorem high_fifth_inverse (K c : Nat)
    (hK : K≤18) (hc : c≤1)
    (he : 6=5+(K+c)/10+K%10) : K=1 ∨ K=10 := by
  by_cases hlo : K≤8
  · have hd : (K+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : K%10=K := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : K=9
    · have hm : K%10=9 := by rw [h9]
      omega
    · have hd : (K+c)/10=1 := div_one _ (by omega) (by omega)
      have hm : K%10=K-10 := large_mod _ (by omega) (by omega)
      omega

private theorem low_source_inverse (j c K : Nat)
    (hc : c≤1) (hq : (j+c)/10=0)
    (hK : K=(j+c)%10+j%10)
    (ho : K=1 ∨ K=2 ∨ K=3 ∨ K=10 ∨ K=11 ∨ K=12) :
    LowSource j c := by
  have hl : j+c<10 := by omega
  have hm : (j+c)%10=j+c := Nat.mod_eq_of_lt hl
  have hm' : j%10=j := Nat.mod_eq_of_lt (by omega)
  unfold LowSource
  rcases ho with h1|h2|h3|h10|h11|h12 <;> omega

private theorem high_source_inverse (j c K : Nat)
    (hj : j≤18) (hc : c≤1) (hq : (j+c)/10=1)
    (hK : K=(j+c)%10+j%10) (ho : K=1 ∨ K=10) :
    (j=10 ∧ c=1) ∨ (j=15 ∧ c=0) := by
  have hj9 : 9≤j := by omega
  by_cases h9 : j=9
  · have hc1 : c=1 := by omega
    have hk9 : K=9 := by simpa only [h9,hc1,Nat.reduceAdd,Nat.reduceMod] using hK
    rcases ho with h1|h10 <;> omega
  · have hm : (j+c)%10=j+c-10 := large_mod _ (by omega) (by omega)
    have hm' : j%10=j-10 := large_mod _ (by omega) (by omega)
    rcases ho with h1|h10 <;> omega

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem lower_fifth (K c q : Nat) : 4+q≤4+q+(K+c)/10+K%10 := by omega
private theorem crop_seven_carry (g n : Nat) (hg : g=7)
    (h : (g=2 ∧ n=1) ∨ (g=7 ∧ n=0)) : n=0 := by
  rcases h with h2|h7 <;> omega

/-- The selected fifth and seventh rows belong to the original family.
The high-carry branch at phase3 remains explicit. -/
theorem returning_five_five_two_crop
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[5,5,1,4])
    (P3 : List Nat) (j : Nat)
    (h3 : word 3++R 3=P3++[j,2,5,5]) :
    ∃ P5 P7 : List Nat, ∃ e g : Nat,
      word 5++R 5=P5++[e,5+(j+exitCarry P3 0)/10,2] ∧
      word 7++R 7=P7++[g,5+2*((j+exitCarry P3 0)/10)] ∧
      CropRoute j (exitCarry P3 0) ((j+exitCarry P3 0)/10)
        e (exitCarry P5 0) g (exitCarry P7 0) := by
  obtain ⟨_,_,_,_,_,hprofile⟩ :=
    returning_full_five_five_predecessor_exists k R hk h P0 hroot
  obtain ⟨_,Q5,_,_,a,_,_,_,_,hQ5,ha,_,_,_,_⟩ := hprofile
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 3=P3++[j,2,5,5] at h3
  change X 5=Q5++[a,2] at hQ5
  have hj : j≤18 := hW.source_bounded 3 (by decide) j (by rw [h3]; simp)
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 3 (by decide) P3 _ h3
  let q := (j+c3)/10
  have hq : q≤1 := quotient_bound j c3 hj hc3
  let K := (j+c3)%10+j%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [j,2,5,5] (C 3) 2
  have h4 : X 4=P4++[K,4+q,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [j,2,5,5] c3 2=X 4++[4] at he
    rw [image3 j c3 hj hc3] at he
    have hh : (P4++[K,4+q,10,10])++[4]=X 4++[4] := by
      simpa only [K,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hK : K≤18 := hW.source_bounded 4 (by decide) K (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 4 (by decide) P4 _ h4
  let E := 4+q+(K+c4)/10+K%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [4+q,10,10] K (C 4) 0 4 9
  have h5 : X 5=P5++[E,5+q,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [K,4+q,10,10] c4 0 4=X 5++[5] at he
    rw [image4 K q c4 hK hq hc4] at he
    have hh : (P5++[E,5+q,2])++[5]=X 5++[5] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hlast : (P5++[E])++[5+q]=Q5++[a] := by
    have hh : ((P5++[E])++[5+q])++[2]=(Q5++[a])++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        h5.symm.trans hQ5
    exact List.append_cancel_right hh
  have heqa : 5+q=a := last_cell_eq (P5++[E]) Q5 (5+q) a hlast
  have hQzero : exitCarry Q5 0=0 :=
    fifth_reset q (exitCarry Q5 0) hq (by simpa only [←heqa] using ha)
  have hprefix : Q5=P5++[E] := by
    rw [←heqa] at hlast
    exact (List.append_cancel_right hlast).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 5 (by decide) P5 _ h5
  have hreset : (E+c5)/10=0 := by
    rw [hprefix,exit_append] at hQzero
    simpa only [exitCarry] using hQzero
  let F := 2*E+c5
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [E,5+q,2] (C 5) 5
  have h6 : X 6=P6++[F,10+2*q,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [E,5+q,2] c5 5=X 6++[10] at he
    rw [image5 E q c5 hq hreset] at he
    have hh : (P6++[F,10+2*q,4])++[10]=X 6++[10] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hF : F≤18 := hW.source_bounded 6 (by decide) F (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 6 (by decide) P6 _ h6
  let G := 2*q+(F+c6)/10+(F+1)%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [10+2*q,4] F (C 6) 1 0 9
  have h7 : X 7=P7++[G,5+2*q] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [F,10+2*q,4] c6 1 0=X 7++[5] at he
    rw [image6 F q c6 hF hq hc6] at he
    have hh : (P7++[G,5+2*q])++[5]=X 7++[5] := by
      simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsteps (t : Nat) (ht : t<19) :
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using existingCorridorMiddleEdge k R hk h t ht
  have hElo : 4+q≤E := lower_fifth K c4 q
  have hroute : CropRoute j c3 q E c5 G (exitCarry P7 0) := by
    rcases bit_options q hq with hq0|hq1
    · have h7cut : wordAt 0 7++R 7=(P7++[G])++[5] := by
        simpa only [X,hq0,Nat.mul_zero,Nat.add_zero,wordAt_time,cutShift,
          Nat.zero_mod,List.append_assoc,List.singleton_append] using h7
      obtain ⟨S7,a7,_,_,_,_,_,hs,ho,_,_,_,_⟩ :=
        EightBulkFirstCropFive.first_crop_five_extension 0
          (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
          (P7++[G]) h7cut
          (hsteps 7 (by decide)) (hsteps 8 (by decide)) (hsteps 9 (by decide))
          (hsteps 10 (by decide)) (hsteps 11 (by decide)) (hsteps 12 (by decide))
      have hs' : P7++[G]=S7++[a7] := by
        have hh : (P7++[G])++[5]=(S7++[a7])++[5] := by
          simpa only [List.append_assoc,List.singleton_append] using h7cut.symm.trans hs
        exact List.append_cancel_right hh
      have haG : G=a7 := last_cell_eq P7 S7 G a7 hs'
      have hsame : P7=S7 := by
        rw [←haG] at hs'
        exact List.append_cancel_right hs'
      have hopt : (G=2 ∧ exitCarry P7 0=0) ∨
          (G=4 ∧ exitCarry P7 0=1) ∨ (G=6 ∧ exitCarry P7 0=1) := by
        simpa only [←haG,←hsame,lowInAt] using ho
      have hg : G=2 ∨ G=4 ∨ G=6 := by
        rcases hopt with h2|h4|h6
        · exact Or.inl h2.1
        · exact Or.inr (Or.inl h4.1)
        · exact Or.inr (Or.inr h6.1)
      have hcalc : G=(F+c6)/10+(F+1)%10 := by
        simp only [G,hq0,Nat.mul_zero,Nat.zero_add]
      have hchoices : (2*E+c5+c6)/10+(2*E+c5+1)%10=2 ∨
          (2*E+c5+c6)/10+(2*E+c5+1)%10=4 ∨
          (2*E+c5+c6)/10+(2*E+c5+1)%10=6 := by
        simpa only [hcalc,F] using hg
      have he4 : 4≤E := by simpa only [hq0,Nat.add_zero] using hElo
      obtain ⟨heopts,hc50⟩ := low_crop_selection E c5 c6 he4 hc5 hc6 hF hchoices
      have hE : E=4+(K+c4)/10+K%10 := by
        simp only [E,hq0,Nat.add_zero]
      have hKopts := low_fifth_inverse K c4 E hK hc4 hE heopts
      have hsource := low_source_inverse j c3 K hc3 hq0 rfl hKopts
      have hGvalue : G=2*E-8 := by
        rw [hcalc]
        change (2*E+c5+c6)/10+(2*E+c5+1)%10=2*E-8
        rw [hc50,Nat.add_zero]
        exact low_crop_value E c6 heopts hc6
      exact Or.inl ⟨hq0,hsource,hc50,
        low_crop_correlations E G (exitCarry P7 0) heopts hGvalue hopt⟩
    · have h7cut : wordAt 0 7++R 7=(P7++[G])++[7] := by
        simpa only [X,hq1,Nat.mul_one,Nat.reduceAdd,wordAt_time,cutShift,
          Nat.mul_zero,Nat.zero_mod,Nat.add_zero,List.append_assoc,
          List.singleton_append] using h7
      obtain ⟨S7,a7,_,_,_,hs,ho,_,_,_,_⟩ :=
        EightBulkCorridorAdvance.first_crop_seven_extension 0
          (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
          (P7++[G]) h7cut
          (hsteps 7 (by decide)) (hsteps 8 (by decide)) (hsteps 9 (by decide))
          (hsteps 10 (by decide)) (hsteps 11 (by decide)) (hsteps 12 (by decide))
      have hs' : P7++[G]=S7++[a7] := by
        have hh : (P7++[G])++[7]=(S7++[a7])++[7] := by
          simpa only [List.append_assoc,List.singleton_append] using h7cut.symm.trans hs
        exact List.append_cancel_right hh
      have haG : G=a7 := last_cell_eq P7 S7 G a7 hs'
      have hsame : P7=S7 := by
        rw [←haG] at hs'
        exact List.append_cancel_right hs'
      have hopt : (G=2 ∧ exitCarry P7 0=1) ∨ (G=7 ∧ exitCarry P7 0=0) := by
        simpa only [←haG,←hsame,lowInAt] using ho
      have hg : G=2 ∨ G=7 := by
        rcases hopt with h2|h7
        · exact Or.inl h2.1
        · exact Or.inr h7.1
      have hcalc : G=2+(F+c6)/10+(F+1)%10 := by
        simp only [G,hq1,Nat.mul_one]
      have hchoices : 2+(2*E+c5+c6)/10+(2*E+c5+1)%10=2 ∨
          2+(2*E+c5+c6)/10+(2*E+c5+1)%10=7 := by
        simpa only [hcalc,F] using hg
      have he5 : 5≤E := by simpa only [hq1,Nat.reduceAdd] using hElo
      obtain ⟨hE6,hc51,hG7'⟩ := high_crop_selection E c5 c6 he5 hc5 hc6 hF hchoices
      have hG7 : G=7 := by
        change 2+(F+c6)/10+(F+1)%10=7 at hG7'
        exact hcalc.trans hG7'
      have hP70 : exitCarry P7 0=0 :=
        crop_seven_carry G (exitCarry P7 0) hG7 hopt
      have hEeq : 6=5+(K+c4)/10+K%10 := by
        have hh : E=4+q+(K+c4)/10+K%10 := rfl
        simpa only [hE6,hq1,Nat.reduceAdd] using hh
      have hKopts := high_fifth_inverse K c4 hK hc4 hEeq
      have hsource := high_source_inverse j c3 K hj hc3 hq1 rfl hKopts
      exact Or.inr ⟨hq1,hsource,hE6,hc51,hG7,hP70⟩
  exact ⟨P5,P7,E,G,h5,h7,hroute⟩

private theorem retained_image0 (u c : Nat)
    (hu : u=12 ∨ u=13) (hc : c≤1) :
    evenTail [u,5,5,5,1,4] c 1 0=[u-4,10,10,6,5,5] := by
  have hu18 : u≤18 := by rcases hu with h12|h13 <;> omega
  have hq : (u+c)/10=1 := div_one _ (by rcases hu with h12|h13 <;> omega)
    (by rcases hu with h12|h13 <;> omega)
  have hm : u%10=u-10 := large_mod _ (by rcases hu with h12|h13 <;> omega)
    (by rcases hu with h12|h13 <;> omega)
  have he : 5+1+(u-10)=u-4 := by rcases hu with h12|h13 <;> omega
  rw [existingFiveFiveTwoCropFirstImage u c hu18 hc]
  simp only [hq,hm,he]

private theorem retained_image1 (A c : Nat) (hz : (A+c)/10=0) :
    oddTail [A,10,10,6,5] c 5=
      [(A+c)%10+(A+1)%10,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hz]

private theorem retained_image2 (B c : Nat) (hB : B≤18) (hc : c≤1) :
    evenTail [B,1,1,13,10] c 1 0=
      [1+(B+c)/10+B%10,2,5,5,2] := by
  have hq := quotient_bound B c hB hc
  have hd : (1+(B+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(B+c)/10)%10=1+(B+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem retained_third_options (u c d : Nat)
    (hu : u=12 ∨ u=13) (hc : c≤1) (hd : d≤1)
    (hz : (u-4+c)/10=0) :
    let B := (u-4+c)%10+(u-4+1)%10
    1+(B+d)/10+B%10=9 ∨ 1+(B+d)/10+B%10=10 ∨
      1+(B+d)/10+B%10=11 := by
  rcases hu with rfl|rfl
  · rcases bit_options c hc with rfl|rfl
    · have hq : (17+d)/10=1 := div_one _ (by omega) (by omega)
      simp only [Nat.reduceSub,Nat.add_zero,Nat.reduceAdd,
        Nat.reduceMod,hq,true_or]
    · have hq : (18+d)/10=1 := div_one _ (by omega) (by omega)
      simp only [Nat.reduceSub,Nat.reduceAdd,Nat.reduceMod,hq,true_or,or_true]
  · have hc0 : c=0 := by omega
    have hq : (9+d)/10=d := by
      rcases bit_options d hd with rfl|rfl <;> rfl
    subst c
    simp only [Nat.reduceSub,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,hq]
    rcases bit_options d hd with rfl|rfl <;> decide

private theorem low_interval_disjoint (j c : Nat)
    (hj : j=9 ∨ j=10 ∨ j=11) (hl : LowSource j c) : False := by
  rcases hj with h9|h10|h11 <;>
    rcases hl with h0|h1|h5|h6 <;> omega

private theorem fifteen_interval_disjoint (j : Nat)
    (hj : j=9 ∨ j=10 ∨ j=11) (h15 : j=15) : False := by
  rcases hj with h9|h10|h11 <;> omega

/-- In the original three-fives family, the surviving12/13 branches
share the same phase3, phase5 and phase7 suffixes and prefix exits.
The alternative10 is retained without alteration. -/
theorem returning_three_fives_crop_routes
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u : Nat)
    (hroot : word 0++R 0=P++[u,5,5,5,1,4]) :
    u=10 ∨
      ((u=12 ∨ u=13) ∧ ∃ P3 P5 P7 : List Nat,
        word 3++R 3=P3++[10,2,5,5] ∧ exitCarry P3 0=1 ∧
        word 5++R 5=P5++[6,6,2] ∧ exitCarry P5 0=1 ∧
        word 7++R 7=P7++[7,7] ∧ exitCarry P7 0=0) := by
  have hu := EightBulkThreeFivesPredecessors.returning_full_three_fives_predecessor_options
    k R hk h P u hroot
  rcases hu with hu10|hu
  · exact Or.inl hu10
  · apply Or.inr
    refine ⟨hu,?_⟩
    have hshort : word 0++R 0=(P++[u])++[5,5,5,1,4] := by
      simpa only [List.append_assoc,List.singleton_append] using hroot
    obtain ⟨Q1,hQ1,hQzero⟩ :=
      existingFiveFiveTwoCropOpeningZero k R hk h (P++[u]) hshort
    let X : Nat → List Nat := fun t => word t++R t
    let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
    have hW : OpeningWindows X C (fun _ => 9) :=
      existingSevenTailOpeningWindows k R hk h
    change X 0=P++[u,5,5,5,1,4] at hroot
    change X 1=Q1++[10,10,6,5] at hQ1
    let c0 := exitCarry P (C 0)
    have hc0 : c0≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 0 (by decide) P _ hroot
    let A := u-4
    obtain ⟨P1,hw0⟩ := even_window_split P [5,5,5,1,4] u (C 0) 1 0 9
    have h1 : X 1=P1++[A,10,10,6,5] := by
      have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
      change P1++evenTail [u,5,5,5,1,4] c0 1 0=X 1++[5] at he
      rw [retained_image0 u c0 hu hc0] at he
      have hh : (P1++[A,10,10,6,5])++[5]=X 1++[5] := by
        simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hp1 : Q1=P1++[A] := by
      have hh : Q1++[10,10,6,5]=(P1++[A])++[10,10,6,5] := by
        simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
      exact List.append_cancel_right hh
    let c1 := exitCarry P1 (C 1)
    have hc1 : c1≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 1 (by decide) P1 _ h1
    have hreset : (A+c1)/10=0 := by
      rw [hp1,exit_append] at hQzero
      simpa only [exitCarry] using hQzero
    let B := (A+c1)%10+(A+1)%10
    obtain ⟨P2,hw1⟩ := odd_window_split P1 [A,10,10,6,5] (C 1) 5
    have h2 : X 2=P2++[B,1,1,13,10] := by
      have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
      change P2++oddTail [A,10,10,6,5] c1 5=X 2++[10] at he
      rw [retained_image1 A c1 hreset] at he
      have hh : (P2++[B,1,1,13,10])++[10]=X 2++[10] := by
        simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hB : B≤18 := hW.source_bounded 2 (by decide) B (by rw [h2]; simp)
    let c2 := exitCarry P2 (C 2)
    have hc2 : c2≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 2 (by decide) P2 _ h2
    let j := 1+(B+c2)/10+B%10
    obtain ⟨P3,hw2⟩ := even_window_split P2 [1,1,13,10] B (C 2) 1 0 9
    have h3 : X 3=P3++[j,2,5,5] := by
      have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
      change P3++evenTail [B,1,1,13,10] c2 1 0=X 3++[2] at he
      rw [retained_image2 B c2 hB hc2] at he
      have hh : (P3++[j,2,5,5])++[2]=X 3++[2] := by
        simpa only [j,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hj : j=9 ∨ j=10 ∨ j=11 :=
      retained_third_options u c1 c2 hu hc1 hc2 hreset
    have hroot55 : word 0++R 0=(P++[u,5])++[5,5,1,4] := by
      simpa only [X,List.append_assoc,List.cons_append,List.nil_append] using hroot
    obtain ⟨P5,P7,e,g,h5,h7,hroute⟩ :=
      returning_five_five_two_crop k R hk h (P++[u,5]) hroot55 P3 j h3
    rcases hroute with hlow|⟨hq1,hjopts,he6,hc51,hg7,hc70⟩
    · exact False.elim (low_interval_disjoint j (exitCarry P3 0) hj hlow.2.1)
    · rcases hjopts with h10|h15
      · have hs3 : word 3++R 3=P3++[10,2,5,5] := by
          simpa only [X,h10.1] using h3
        have hs5 : word 5++R 5=P5++[6,6,2] := by
          simpa only [hq1,he6,Nat.reduceAdd] using h5
        have hs7 : word 7++R 7=P7++[7,7] := by
          simpa only [hq1,hg7,Nat.mul_one,Nat.reduceAdd] using h7
        exact ⟨P3,P5,P7,hs3,h10.2,hs5,hc51,hs7,hc70⟩
      · exact False.elim (fifteen_interval_disjoint j hj h15.1)

#print axioms returning_five_five_two_crop
#print axioms returning_three_fives_crop_routes
end NeutralNineCap.EightBulkFiveFiveTwoCrop
