import P196.NeutralNineCap.EightBulkFirstCropFivePrefixAlphabet
import P196.NeutralNineCap.EightBulkFirstCropTenFourPrefix
import P196.NeutralNineCap.EightBulkSevenTail
import P196.NeutralNineCap.EightBulkCorridorMiddle

/-! Correlated opening predecessors of the remaining six/fifteen branch.
The actual phase1 suffix [7,6,10,10,6,5] fixes two later prefix exits.
The genuine preceding coefficient is then restricted by the real phase7
crop. All rows belong to the unchanged original complete return. -/
namespace NeutralNineCap.EightBulkSevenSixOpeningPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFirstCropFivePrefixAlphabet
open NeutralNineCap.EightBulkFirstCropTenFourPrefix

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

private theorem middle_four (a c : Nat) (h : TwoCellOptions 4 a c) :
    MiddleOptions a c := by
  rcases h with ⟨h2,_⟩|⟨_,hm⟩|⟨h6,_⟩
  · exact False.elim ((by decide : (4 : Nat) ≠ 2) h2)
  · exact hm
  · exact False.elim ((by decide : (4 : Nat) ≠ 6) h6)

private theorem middle_lower (a c : Nat) (h : MiddleOptions a c) : 10≤a := by
  rcases h with h10|⟨h11,_⟩|⟨h12,_⟩|h13 <;> omega

private def shortQ (c1 c3 : Nat) : Nat := (9+c1+c3)/10
private def shortK (c1 c3 : Nat) : Nat := (9+c1+c3)%10+(9+c1)%10
private def shortE (c1 c3 c4 : Nat) : Nat :=
  shortQ c1 c3+(shortK c1 c3+c4)/10+(shortK c1 c3+1)%10
private def shortF (c1 c3 c4 c5 : Nat) : Nat :=
  (shortE c1 c3 c4+c5)%10+shortE c1 c3 c4%10
private def shortM (c1 c3 c4 c5 : Nat) : Nat :=
  2*shortQ c1 c3+(shortE c1 c3 c4+c5)/10
private def shortG (c1 c3 c4 c5 c6 : Nat) : Nat :=
  shortM c1 c3 c4 c5+(shortF c1 c3 c4 c5+c6)/10+
    (shortF c1 c3 c4 c5+1)%10

private theorem shortQ_bound (c1 c3 : Nat) (h1 : c1≤1) (h3 : c3≤1) :
    shortQ c1 c3≤1 := by unfold shortQ; omega

private theorem tail_bound (q a c : Nat) (hq : q≤1) (ha : a≤18) (hc : c≤1) :
    2*q+(a+c)/10≤3 := by omega

private theorem image1 (c : Nat) (hc : c≤1) :
    oddTail [7,6,10,10,6,5] c 5=[14+c,13,1,1,13,10,10] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image2 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [14+c,13,1,1,13,10] d 1 0=[9+c,5,2,5,5,2] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem image3 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    oddTail [9+c,5,2,5,5] d 2=[shortK c d,10+shortQ c d,4,10,10,4] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem image4 (a q c : Nat) (ha : a≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [a,10+q,4,10,10] c 0 4=
      [q+(a+c)/10+(a+1)%10,5+q,5,2,5] := by
  have hp : (a+c)/10≤1 := by omega
  have hfd : (10+q+(a+c)/10)/10=1 := by omega
  have hfm : (10+q+(a+c)/10)%10=q+(a+c)/10 := by omega
  have hrd : (10+q)/10=1 := by omega
  have hrm : (10+q)%10=q := by omega
  simp [evenTail,digits,exitCarry,hfd,hfm,hrd,hrm]

private theorem image5 (a q c : Nat) (ha : a≤18) (hq : q≤1) (hc : c≤1) :
    oddTail [a,5+q,5,2] c 5=
      [(a+c)%10+a%10,10+(2*q+(a+c)/10),10,4,10] := by
  have hp : (a+c)/10≤1 := by omega
  have hfd : (5+q+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hfm : (5+q+(a+c)/10)%10=5+q+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hrd : (5+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hrm : (5+q)%10=5+q := Nat.mod_eq_of_lt (by omega)
  have hsum : 5+q+(a+c)/10+(5+q)=10+(2*q+(a+c)/10) := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hfd,hfm,hrd,hrm,hsum]

private theorem shortM_zero_zero (c4 c5 : Nat) (h4 : c4≤1) (h5 : c5≤1) :
    shortM 0 0 c4 c5=1 := by
  rcases bit_options c4 h4 with rfl|rfl <;>
    rcases bit_options c5 h5 with rfl|rfl <;> rfl

private theorem shortM_zero_one (c4 c5 : Nat) (h4 : c4≤1) (h5 : c5≤1) :
    shortM 0 1 c4 c5=2 := by
  rcases bit_options c4 h4 with rfl|rfl <;>
    rcases bit_options c5 h5 with rfl|rfl <;> rfl

private theorem shortG_zero_one (c4 c5 c6 : Nat)
    (h4 : c4≤1) (h5 : c5≤1) (h6 : c6≤1) :
    shortG 0 1 c4 c5 c6=5+2*c4+c5 := by
  rcases bit_options c4 h4 with rfl|rfl <;>
    rcases bit_options c5 h5 with rfl|rfl <;>
    rcases bit_options c6 h6 with rfl|rfl <;> rfl

private theorem shortQ_one (c3 : Nat) (h3 : c3≤1) : shortQ 1 c3=1 := by
  rcases bit_options c3 h3 with rfl|rfl <;> rfl

private theorem shortE_one (c3 c4 : Nat) (h3 : c3≤1) (h4 : c4≤1) :
    shortE 1 c3 c4=2+c3 := by
  rcases bit_options c3 h3 with rfl|rfl <;>
    rcases bit_options c4 h4 with rfl|rfl <;> rfl

private theorem shortM_one (c3 c4 c5 : Nat)
    (h3 : c3≤1) (h4 : c4≤1) (h5 : c5≤1) :
    shortM 1 c3 c4 c5=2 := by
  unfold shortM
  rw [shortQ_one c3 h3,shortE_one c3 c4 h3 h4]
  have hd : (2+c3+c5)/10=0 := Nat.div_eq_of_lt (by omega)
  simp only [hd,Nat.mul_one,Nat.add_zero]

private theorem small_double (c3 c5 : Nat) (h3 : c3≤1) (h5 : c5≤1) :
    (2+c3+c5)%10+(2+c3)%10=4+2*c3+c5 := by
  rcases bit_options c3 h3 with rfl|rfl <;>
    rcases bit_options c5 h5 with rfl|rfl <;> rfl

private theorem small_crop (c3 c5 c6 : Nat)
    (h3 : c3≤1) (h5 : c5≤1) (h6 : c6≤1) :
    2+(4+2*c3+c5+c6)/10+(4+2*c3+c5+1)%10=7+2*c3+c5 := by
  rcases bit_options c3 h3 with rfl|rfl <;>
    rcases bit_options c5 h5 with rfl|rfl <;>
    rcases bit_options c6 h6 with rfl|rfl <;> rfl

private theorem shortG_one (c3 c4 c5 c6 : Nat)
    (h3 : c3≤1) (h4 : c4≤1) (h5 : c5≤1) (h6 : c6≤1) :
    shortG 1 c3 c4 c5 c6=7+2*c3+c5 := by
  unfold shortG
  rw [shortM_one c3 c4 c5 h3 h4 h5]
  have hF : shortF 1 c3 c4 c5=4+2*c3+c5 := by
    unfold shortF
    rw [shortE_one c3 c4 h3 h4]
    exact small_double c3 c5 h3 h5
  rw [hF]
  exact small_crop c3 c5 c6 h3 h5 h6

private theorem three_tail_impossible (a c : Nat) (h : TwoCellOptions 3 a c) :
    False := by
  rcases h with ⟨h2,_⟩|⟨h4,_⟩|⟨h6,_⟩
  · exact (by decide : (3 : Nat) ≠ 2) h2
  · exact (by decide : (3 : Nat) ≠ 4) h4
  · exact (by decide : (3 : Nat) ≠ 6) h6

private theorem small_middle_impossible (c4 c5 c7 : Nat)
    (h4 : c4≤1) (h5 : c5≤1)
    (h : TwoCellOptions 4 (5+2*c4+c5) c7) : False := by
  have hlo := middle_lower _ c7 (middle_four _ c7 h)
  omega

private theorem binary_maximum (c3 c5 : Nat) (h3 : c3≤1) (h5 : c5≤1)
    (h : 10≤7+2*c3+c5) : c3=1 ∧ c5=1 := by omega

private theorem short_select (c1 c3 c4 c5 c6 c7 : Nat)
    (h1 : c1≤1) (h3 : c3≤1) (h4 : c4≤1) (h5 : c5≤1) (h6 : c6≤1)
    (h : TwoCellOptions (2+shortM c1 c3 c4 c5) (shortG c1 c3 c4 c5 c6) c7) :
    c1=1 ∧ c3=1 ∧ c5=1 := by
  rcases bit_options c1 h1 with hc10|hc11
  · rcases bit_options c3 h3 with hc30|hc31
    · have hm := shortM_zero_zero c4 c5 h4 h5
      have hb : TwoCellOptions 3 (shortG c1 c3 c4 c5 c6) c7 := by
        simpa only [hc10,hc30,hm,Nat.reduceAdd] using h
      exact False.elim (three_tail_impossible _ c7 hb)
    · have hm := shortM_zero_one c4 c5 h4 h5
      have hg := shortG_zero_one c4 c5 c6 h4 h5 h6
      have hb : TwoCellOptions 4 (5+2*c4+c5) c7 := by
        simpa only [hc10,hc31,hm,hg,Nat.reduceAdd] using h
      exact False.elim (small_middle_impossible c4 c5 c7 h4 h5 hb)
  · have hm := shortM_one c3 c4 c5 h3 h4 h5
    have hg := shortG_one c3 c4 c5 c6 h3 h4 h5 h6
    have hb : TwoCellOptions 4 (7+2*c3+c5) c7 := by
      simpa only [hc11,hm,hg,Nat.reduceAdd] using h
    have hlo := middle_lower _ c7 (middle_four _ c7 hb)
    exact ⟨hc11,binary_maximum c3 c5 h3 h5 hlo⟩

private theorem phase_one_seven_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (h1 : word 1++R 1=P1++[7,6,10,10,6,5]) :
    exitCarry P1 0=1 ∧ ∃ Q3 Q5 : List Nat,
      word 3++R 3=Q3++[10,5,2,5,5] ∧ exitCarry Q3 0=1 ∧
      word 5++R 5=Q5++[3,6,5,2] ∧ exitCarry Q5 0=1 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 1=P1++[7,6,10,10,6,5] at h1
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) P1 _ h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [7,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[14+c1,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [7,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [image1 c1 hc1] at he
    have hh : (P2++[14+c1,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [13,1,1,13,10] (14+c1) (C 2) 1 0 9
  have h3 : X 3=P3++[9+c1,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [14+c1,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [image2 c1 c2 hc1 hc2] at he
    have hh : (P3++[9+c1,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  let q := shortQ c1 c3
  let K := shortK c1 c3
  have hq : q≤1 := shortQ_bound c1 c3 hc1 hc3
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [9+c1,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[K,10+q,4,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [9+c1,5,2,5,5] c3 2=X 4++[4] at he
    rw [image3 c1 c3 hc1 hc3] at he
    have hh : (P4++[K,10+q,4,10,10])++[4]=X 4++[4] := by
      simpa only [K,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hK : K≤18 := hW.source_bounded 4 (by decide) K (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C _ hW 4 (by decide) P4 _ h4
  let E := shortE c1 c3 c4
  obtain ⟨P5,hw4⟩ := even_window_split P4 [10+q,4,10,10] K (C 4) 0 4 9
  have h5 : X 5=P5++[E,5+q,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [K,10+q,4,10,10] c4 0 4=X 5++[5] at he
    rw [image4 K q c4 hK hq hc4] at he
    have hh : (P5++[E,5+q,5,2])++[5]=X 5++[5] := by
      simpa only [E,shortE,K,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hE : E≤18 := hW.source_bounded 5 (by decide) E (by rw [h5]; simp)
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C _ hW 5 (by decide) P5 _ h5
  let F := shortF c1 c3 c4 c5
  let m := shortM c1 c3 c4 c5
  have hm : m≤3 := tail_bound q E c5 hq hE hc5
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [E,5+q,5,2] (C 5) 5
  have h6 : X 6=P6++[F,10+m,10,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [E,5+q,5,2] c5 5=X 6++[10] at he
    rw [image5 E q c5 hE hq hc5] at he
    have hh : (P6++[F,10+m,10,4])++[10]=X 6++[10] := by
      simpa only [F,shortF,m,shortM,E,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hF : F≤18 := hW.source_bounded 6 (by decide) F (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C _ hW 6 (by decide) P6 _ h6
  let G := shortG c1 c3 c4 c5 c6
  obtain ⟨P7,hw6⟩ := even_window_split P6 [10+m,10,4] F (C 6) 1 0 9
  have h7 : X 7=P7++[G,2+m,5] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [F,10+m,10,4] c6 1 0=X 7++[5] at he
    rw [image6 F m c6 hF hm hc6] at he
    have hh : (P7++[G,2+m,5])++[5]=X 7++[5] := by
      simpa only [G,shortG,m,F,List.append_assoc,List.cons_append,List.nil_append] using he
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
  obtain ⟨hc11,hc31,hc51⟩ :=
    short_select c1 c3 c4 c5 c6 c7 hc1 hc3 hc4 hc5 hc6 hopts
  have hq1 : q=1 := by
    change shortQ c1 c3=1
    rw [hc11]
    exact shortQ_one c3 hc3
  have hE3 : E=3 := by
    change shortE c1 c3 c4=3
    rw [hc11,shortE_one c3 c4 hc3 hc4,hc31]
  refine ⟨hc11,P3,P5,?_,hc31,?_,hc51⟩
  · simpa only [hc11,Nat.reduceAdd] using h3
  · simpa only [hE3,hq1,Nat.reduceAdd] using h5

private theorem extended_image1 (a c : Nat) (hq : (a+c)/10=1) :
    oddTail [a,7,6,10,10,6,5] c 5=
      [(a+c)%10+a%10,15,13,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem extended_image2 (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,15,13,1,1,13,10] c 1 0=
      [5+(a+c)/10+(a+1)%10,10,5,2,5,5,2] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (15+(a+c)/10)/10=1 := by omega
  have hm : (15+(a+c)/10)%10=5+(a+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem extended_image3 (a c : Nat) (hq : (a+c)/10=1) :
    oddTail [a,10,5,2,5,5] c 2=
      [(a+c)%10+(a+1)%10,1,11,4,10,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem extended_image4 (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,1,11,4,10,10] c 0 4=
      [1+(a+c)/10+a%10,3,6,5,2,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (1+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(a+c)/10)%10=1+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem extended_image5 (a c : Nat) (hq : (a+c)/10=1) :
    oddTail [a,3,6,5,2] c 5=
      [(a+c)%10+a%10,7,12,10,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem extended_image6 (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,7,12,10,4] c 1 0=
      [7+(a+c)/10+a%10,10,4,5,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (7+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (7+(a+c)/10)%10=7+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem third_bounds (a c : Nat) (ha : a≤18) (hc : c≤1) :
    5≤5+(a+c)/10+(a+1)%10 ∧
    5+(a+c)/10+(a+1)%10≤15 := by
  have hq : (a+c)/10≤1 := by omega
  have hm := Nat.mod_lt (a+1) (show 0<10 by decide)
  omega

private theorem third_reset (a c : Nat) (ha : a≤15) (hc : c≤1)
    (hr : (a+c)/10=1) :
    (a=9 ∧ c=1 ∧ (a+c)%10+(a+1)%10=0) ∨
    (10≤a ∧ (a+c)%10+(a+1)%10≤12 ∧
      ((a+c)%10+(a+1)%10)+19=2*a+c) := by
  by_cases hlo : 10≤a
  · have hm : (a+c)%10=a+c-10 := by omega
    have hn : (a+1)%10=a+1-10 := by omega
    rw [hm,hn]
    exact Or.inr ⟨hlo,by omega,by omega⟩
  · have ha9 : a=9 := by omega
    have hc1 : c=1 := by omega
    refine Or.inl ⟨ha9,hc1,?_⟩
    simp only [ha9,hc1,Nat.reduceAdd,Nat.reduceMod]

private theorem zero_third_impossible (c d : Nat) (hc : c≤1) (hd : d≤1)
    (h : (1+(0+c)/10+0%10+d)/10=1) : False := by
  have hq : c/10=0 := Nat.div_eq_of_lt (by omega)
  simp only [Nat.zero_add,Nat.zero_mod,hq,Nat.add_zero] at h
  omega

private theorem fifth_reset_options (a c d : Nat)
    (ha : a≤12) (hc : c≤1) (hd : d≤1)
    (h : (1+(a+c)/10+a%10+d)/10=1) : a=8 ∨ a=9 := by
  by_cases hsmall : a≤7
  · have hq : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at h
    omega
  · by_cases hbig : 10≤a
    · have hq : (a+c)/10=1 := by omega
      have hm : a%10=a-10 := by omega
      rw [hq,hm] at h
      omega
    · omega

private theorem eighth_fifth (c : Nat) (hc : c≤1) :
    1+(8+c)/10+8%10=9 := by
  have hq : (8+c)/10=0 := Nat.div_eq_of_lt (by omega)
  simp only [hq,Nat.reduceMod,Nat.add_zero,Nat.reduceAdd]

private theorem eighth_reset_impossible (c5 c6 c7 : Nat)
    (h5 : c5≤1) (h6 : c6≤1) (hr : (9+c5)/10=1)
    (ho : TenFourOptions
      (7+((9+c5)%10+9%10+c6)/10+((9+c5)%10+9%10)%10) c7) : False := by
  have hc51 : c5=1 := by omega
  simp only [hc51,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at ho
  have hq : (9+c6)/10≤1 := by omega
  rcases ho with ⟨h4,_⟩|⟨h8,_⟩|⟨h9,_⟩|⟨h13,_⟩|⟨h14,_⟩|h18 <;> omega

private theorem ninth_fifth (c : Nat) (hc : c≤1) :
    1+(9+c)/10+9%10=10+c := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem ninth_crop (c4 c5 c6 : Nat)
    (h4 : c4≤1) (h5 : c5≤1) (h6 : c6≤1) :
    7+((10+c4+c5)%10+(10+c4)%10+c6)/10+
      ((10+c4+c5)%10+(10+c4)%10)%10=7+2*c4+c5 := by
  rcases bit_options c4 h4 with rfl|rfl <;>
    rcases bit_options c5 h5 with rfl|rfl <;>
    rcases bit_options c6 h6 with rfl|rfl <;> rfl

private theorem ninth_selection (c4 c5 c7 : Nat) (h4 : c4≤1) (h5 : c5≤1)
    (ho : TenFourOptions (7+2*c4+c5) c7) :
    (c4=0 ∧ c5=1 ∧ c7=1) ∨ (c4=1 ∧ c5=0 ∧ c7=0) := by
  rcases ho with ⟨h4a,_⟩|⟨h8,hc7⟩|⟨h9,hc7⟩|⟨h13,_⟩|⟨h14,_⟩|h18
  · omega
  · exact Or.inl ⟨by omega,by omega,hc7⟩
  · exact Or.inr ⟨by omega,by omega,hc7⟩
  · omega
  · omega
  · omega

private theorem ninth_third (a c : Nat) (hc : c≤1)
    (h : 28=2*a+c) : a=14 ∧ c=0 := by omega

private theorem extended_selection (a c3 c4 c5 c6 c7 : Nat)
    (ha : a≤15) (h3 : c3≤1) (h4 : c4≤1) (h5 : c5≤1) (h6 : c6≤1)
    (hr3 : (a+c3)/10=1)
    (hr5 : let K := (a+c3)%10+(a+1)%10;
      (1+(K+c4)/10+K%10+c5)/10=1)
    (ho : let K := (a+c3)%10+(a+1)%10;
      let L := 1+(K+c4)/10+K%10;
      let M := (L+c5)%10+L%10;
      TenFourOptions (7+(M+c6)/10+M%10) c7) :
    a=14 ∧ c3=0 ∧
      ((c4=0 ∧ c5=1 ∧ c7=1) ∨ (c4=1 ∧ c5=0 ∧ c7=0)) := by
  let K := (a+c3)%10+(a+1)%10
  let L := 1+(K+c4)/10+K%10
  let M := (L+c5)%10+L%10
  change (L+c5)/10=1 at hr5
  change TenFourOptions (7+(M+c6)/10+M%10) c7 at ho
  rcases third_reset a c3 ha h3 hr3 with hsmall|⟨_,hK12,hrel⟩
  · have hK0 : K=0 := hsmall.2.2
    have hh : (1+(0+c4)/10+0%10+c5)/10=1 := by
      simpa only [L,hK0] using hr5
    exact False.elim (zero_third_impossible c4 c5 h4 h5 hh)
  · have hKopts : K=8 ∨ K=9 := fifth_reset_options K c4 c5 hK12 h4 h5 hr5
    have hK9 : K=9 := by
      rcases hKopts with hK8|hK9
      · have hL9 : L=9 := by
          dsimp [L]
          rw [hK8]
          exact eighth_fifth c4 h4
        have hreset : (9+c5)/10=1 := by simpa only [hL9] using hr5
        have hopts : TenFourOptions
            (7+((9+c5)%10+9%10+c6)/10+((9+c5)%10+9%10)%10) c7 := by
          simpa only [M,hL9] using ho
        exact False.elim (eighth_reset_impossible c5 c6 c7 h5 h6 hreset hopts)
      · exact hK9
    have hvalue : 28=2*a+c3 := by
      change K+19=2*a+c3 at hrel
      simpa only [hK9,Nat.reduceAdd] using hrel
    obtain ⟨ha14,hc30⟩ := ninth_third a c3 h3 hvalue
    have hL : L=10+c4 := by
      dsimp [L]
      rw [hK9]
      exact ninth_fifth c4 h4
    have hN : 7+(M+c6)/10+M%10=7+2*c4+c5 := by
      dsimp [M]
      rw [hL]
      exact ninth_crop c4 c5 c6 h4 h5 h6
    rw [hN] at ho
    exact ⟨ha14,hc30,ninth_selection c4 c5 c7 h4 h5 ho⟩

private theorem third_predecessor (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h : 5+(a+c)/10+(a+1)%10=14) : a=8 ∨ a=17 := by
  by_cases hsmall : a≤8
  · have hq : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at h
    exact Or.inl (by omega)
  · by_cases hnine : a=9
    · have hm : (a+1)%10=0 := by simp only [hnine,Nat.reduceAdd,Nat.reduceMod]
      have hq : (a+c)/10≤1 := by omega
      rw [hm] at h
      omega
    · have hlo : 10≤a := by omega
      have hq : (a+c)/10=1 := by omega
      have hm : (a+1)%10=a+1-10 := by omega
      rw [hq,hm] at h
      exact Or.inr (by omega)

private theorem first_predecessor (a c : Nat) (ha : a≤18) (hc : c≤1)
    (hr : (a+c)/10=1) (h : (a+c)%10+a%10=8 ∨ (a+c)%10+a%10=17) :
    (a=14 ∧ c=0) ∨ (a=18 ∧ c=1) := by
  by_cases hsmall : a≤9
  · have ha9 : a=9 := by omega
    have hc1 : c=1 := by omega
    simp only [ha9,hc1,Nat.reduceAdd,Nat.reduceMod] at h
    rcases h with h8|h17 <;> omega
  · have hm : (a+c)%10=a+c-10 := by omega
    have hn : a%10=a-10 := by omega
    rw [hm,hn] at h
    rcases h with h8|h17
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩

private theorem root_six_image (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,6,10,5,5,5,1,4] c 1 0=
      [6+(a+c)/10+a%10,7,6,10,10,6,5,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (6+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (6+(a+c)/10)%10=6+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem root_fifteen_image (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,15,10,5,5,5,1,4] c 1 0=
      [5+(a+c)/10+(a+1)%10,7,6,10,10,6,5,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (15+(a+c)/10)/10=1 := by omega
  have hm : (15+(a+c)/10)%10=5+(a+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem root_six_upper (a c : Nat) (ha : a≤18) (hc : c≤1) :
    6+(a+c)/10+a%10≤16 := by
  have hq : (a+c)/10≤1 := by omega
  have hm := Nat.mod_lt a (show 0<10 by decide)
  omega

private theorem root_fifteen_upper (a c : Nat) (ha : a≤18) (hc : c≤1) :
    5+(a+c)/10+(a+1)%10≤15 := (third_bounds a c ha hc).2

private theorem root_six_predecessor (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h : 6+(a+c)/10+a%10=14) : a=8 ∨ a=17 := by
  by_cases hsmall : a≤8
  · have hq : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at h
    exact Or.inl (by omega)
  · by_cases hnine : a=9
    · have hm : a%10=9 := by simp only [hnine,Nat.reduceMod]
      have hq : (a+c)/10≤1 := by omega
      rw [hm] at h
      omega
    · have hlo : 10≤a := by omega
      have hq : (a+c)/10=1 := by omega
      have hm : a%10=a-10 := by omega
      rw [hq,hm] at h
      exact Or.inr (by omega)

private theorem low_sixteen_not_eighteen (a : Nat) (ha : a≤16) (he : a=18) : False := by omega
private theorem low_fifteen_not_eighteen (a : Nat) (ha : a≤15) (he : a=18) : False := by omega

/-- The actual phase1 predecessor has two correlated possibilities.
Both later prefix exits used in the proof belong to these same full rows. -/
theorem returning_full_phase_one_seven_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (H : Nat)
    (hroot : word 1++R 1=P1++[H,7,6,10,10,6,5]) :
    (H=14 ∧ exitCarry P1 0=0) ∨ (H=18 ∧ exitCarry P1 0=1) := by
  have hshort : word 1++R 1=(P1++[H])++[7,6,10,10,6,5] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨hcarry,Q3,Q5,hQ3,hc3Q,hQ5,hc5Q⟩ :=
    phase_one_seven_profile k R hk h (P1++[H]) hshort
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h1 : X 1=P1++[H,7,6,10,10,6,5] := hroot
  have hH : H≤18 := hW.source_bounded 1 (by decide) H (by rw [h1]; simp)
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) P1 _ h1
  have hHcarry : (H+c1)/10=1 := by
    rw [exit_append] at hcarry
    change (H+c1)/10=1 at hcarry
    exact hcarry
  let I := (H+c1)%10+H%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [H,7,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[I,15,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [H,7,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [extended_image1 H c1 hHcarry] at he
    have hh : (P2++[I,15,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hI : I≤18 := hW.source_bounded 2 (by decide) I (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  let J := 5+(I+c2)/10+(I+1)%10
  have hJ15 : J≤15 := (third_bounds I c2 hI hc2).2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [15,13,1,1,13,10] I (C 2) 1 0 9
  have h3 : X 3=P3++[J,10,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [I,15,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [extended_image2 I c2 hI hc2] at he
    have hh : (P3++[J,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [J,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame3 : Q3=P3++[J] := by
    have hh : Q3++[10,5,2,5,5]=(P3++[J])++[10,5,2,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  have hJreset : (J+c3)/10=1 := by
    have hh := hc3Q
    rw [hsame3,exit_append] at hh
    change (J+c3)/10=1 at hh
    exact hh
  let K := (J+c3)%10+(J+1)%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [J,10,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[K,1,11,4,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [J,10,5,2,5,5] c3 2=X 4++[4] at he
    rw [extended_image3 J c3 hJreset] at he
    have hh : (P4++[K,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hK18 : K≤18 := hW.source_bounded 4 (by decide) K (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C _ hW 4 (by decide) P4 _ h4
  let L := 1+(K+c4)/10+K%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [1,11,4,10,10] K (C 4) 0 4 9
  have h5 : X 5=P5++[L,3,6,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [K,1,11,4,10,10] c4 0 4=X 5++[5] at he
    rw [extended_image4 K c4 hK18 hc4] at he
    have hh : (P5++[L,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame5 : Q5=P5++[L] := by
    have hh : Q5++[3,6,5,2]=(P5++[L])++[3,6,5,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ5.symm.trans h5
    exact List.append_cancel_right hh
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C _ hW 5 (by decide) P5 _ h5
  have hLreset : (L+c5)/10=1 := by
    have hh := hc5Q
    rw [hsame5,exit_append] at hh
    change (L+c5)/10=1 at hh
    exact hh
  let M := (L+c5)%10+L%10
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [L,3,6,5,2] (C 5) 5
  have h6 : X 6=P6++[M,7,12,10,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [L,3,6,5,2] c5 5=X 6++[10] at he
    rw [extended_image5 L c5 hLreset] at he
    have hh : (P6++[M,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [M,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hM18 : M≤18 := hW.source_bounded 6 (by decide) M (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C _ hW 6 (by decide) P6 _ h6
  let N := 7+(M+c6)/10+M%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [7,12,10,4] M (C 6) 1 0 9
  have h7 : X 7=P7++[N,10,4,5] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [M,7,12,10,4] c6 1 0=X 7++[5] at he
    rw [extended_image6 M c6 hM18 hc6] at he
    have hh : (P7++[N,10,4,5])++[5]=X 7++[5] := by
      simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsteps (t : Nat) (ht : t<19) :
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using existingCorridorMiddleEdge k R hk h t ht
  have h7cut : wordAt 0 7++R 7=P7++[N,10,4,5] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h7
  let c7 := exitCarry P7 (lowInAt 0 7)
  have hopts : TenFourOptions N c7 :=
    phase7_ten_four_prefix_options 0
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
      P7 N h7cut
      (hsteps 7 (by decide)) (hsteps 8 (by decide)) (hsteps 9 (by decide))
      (hsteps 10 (by decide)) (hsteps 11 (by decide)) (hsteps 12 (by decide))
      (hsteps 13 (by decide)) (hsteps 14 (by decide))
  have hselected := extended_selection J c3 c4 c5 c6 c7
    hJ15 hc3 hc4 hc5 hc6 hJreset hLreset hopts
  have hIopts : I=8 ∨ I=17 := third_predecessor I c2 hI hc2 hselected.1
  exact first_predecessor H c1 hH hc1 hHcarry hIopts

/-- In the original full root, either w=6 or w=15 forces the genuine
preceding coefficient to be8 or17. This is a necessary condition only. -/
theorem returning_full_six_or_fifteen_ten_three_fives_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v w : Nat) (hw : w=6 ∨ w=15)
    (hroot : word 0++R 0=P++[v,w,10,5,5,5,1,4]) : v=8 ∨ v=17 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[v,w,10,5,5,5,1,4] at hroot
  have hv : v≤18 := hW.source_bounded 0 (by decide) v (by rw [hroot]; simp)
  let c := exitCarry P (C 0)
  have hc : c≤1 := prefix_bound X C _ hW 0 (by decide) P _ hroot
  rcases hw with rfl|rfl
  · let H := 6+(v+c)/10+v%10
    obtain ⟨P1,hwindow⟩ := even_window_split P [6,10,5,5,5,1,4] v (C 0) 1 0 9
    have h1 : X 1=P1++[H,7,6,10,10,6,5] := by
      have he := hwindow.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
      change P1++evenTail [v,6,10,5,5,5,1,4] c 1 0=X 1++[5] at he
      rw [root_six_image v c hv hc] at he
      have hh : (P1++[H,7,6,10,10,6,5])++[5]=X 1++[5] := by
        simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hH16 : H≤16 := root_six_upper v c hv hc
    have hchoice := returning_full_phase_one_seven_predecessor k R hk h P1 H h1
    rcases hchoice with ⟨h14,_⟩|⟨h18,_⟩
    · exact root_six_predecessor v c hv hc h14
    · exact False.elim (low_sixteen_not_eighteen H hH16 h18)
  · let H := 5+(v+c)/10+(v+1)%10
    obtain ⟨P1,hwindow⟩ := even_window_split P [15,10,5,5,5,1,4] v (C 0) 1 0 9
    have h1 : X 1=P1++[H,7,6,10,10,6,5] := by
      have he := hwindow.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
      change P1++evenTail [v,15,10,5,5,5,1,4] c 1 0=X 1++[5] at he
      rw [root_fifteen_image v c hv hc] at he
      have hh : (P1++[H,7,6,10,10,6,5])++[5]=X 1++[5] := by
        simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hH15 : H≤15 := root_fifteen_upper v c hv hc
    have hchoice := returning_full_phase_one_seven_predecessor k R hk h P1 H h1
    rcases hchoice with ⟨h14,_⟩|⟨h18,_⟩
    · exact third_predecessor v c hv hc h14
    · exact False.elim (low_fifteen_not_eighteen H hH15 h18)

/-- The same restriction applies when the displayed suffix lies wholly
inside the original free cap. The full bulk is retained in the proof. -/
theorem returning_cap_six_or_fifteen_ten_three_fives_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v w : Nat) (hw : w=6 ∨ w=15)
    (hroot : R 0=P++[v,w,10,5,5,5,1,4]) : v=8 ∨ v=17 := by
  apply returning_full_six_or_fifteen_ten_three_fives_predecessor k R hk h (word 0++P) v w hw
  rw [hroot,List.append_assoc]

#print axioms returning_full_phase_one_seven_predecessor
#print axioms returning_full_six_or_fifteen_ten_three_fives_predecessor
#print axioms returning_cap_six_or_fifteen_ten_three_fives_predecessor
end NeutralNineCap.EightBulkSevenSixOpeningPrefix
