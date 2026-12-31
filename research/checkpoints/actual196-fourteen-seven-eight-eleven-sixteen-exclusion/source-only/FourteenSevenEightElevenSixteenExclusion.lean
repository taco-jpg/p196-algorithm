import Lean
import P196.Actual196FourteenSevenEightReturn

/-! SOURCE_ONLY_UNCOMPILED. Expose the rejected c=0,V=3 interior from the
accepted FourteenSevenEightReturn proof, then attach its actual Y=16 entrance.
Accepted scalar/return theorems are reused directly. The interior structural
argument is attributed in REUSE.json; no inverse or orbit search is performed. -/
namespace P196.Actual196NongrowthAdjacency.FourteenSevenEightElevenSixteenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FiveFamilyFinalF
open Actual196ThreeFourLowFourthObstructions
open Actual196ThreeFourNineEightReturn
open Actual196FourteenSevenEightReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "rAccepted[" n:ident "]" : term => do
  let supplier := `P196.Actual196FourteenSevenEightReturn
  let owner := `Actual196FourteenSevenEightReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem interior_width_room
    (L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (word : wordPrefix (columnSum d L) 5=[3,11,16,12,3]) : 8≤L := by
  have second := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change columnSum d L 1=11 at second
  change columnSum d L 2=16 at third
  change columnSum d L 3=12 at fourth
  change columnSum d L 4=3 at fifth
  by_cases wide : 8≤L
  · exact wide
  · have choices : L=5 ∨ L=6 ∨ L=7 := by omega
    rcases choices with rfl | rfl | rfl
    · have reflection := columnSum_symmetric d 5 1 (by decide)
      change columnSum d 5 1=columnSum d 5 3 at reflection
      omega
    · have reflection := columnSum_symmetric d 6 2 (by decide)
      change columnSum d 6 2=columnSum d 6 3 at reflection
      omega
    · have reflection := columnSum_symmetric d 7 2 (by decide)
      change columnSum d 7 2=columnSum d 7 4 at reflection
      omega

theorem actual_three_eleven_sixteen_twelve_three_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[3,11,16,12,3]) : False := by
  have wide := interior_width_room L d hL word
  let c : Nat := 0
  let V : Nat := 3
  have hc : c<2 := by decide
  have hc0 : c=0 := rfl
  have hVcases : V=3+c ∨ (c=1 ∧ V=9) := Or.inl rfl
  have hp2 : wordPrefix (columnSum d L) 5=[3,11,16,12+c,V] := by
    simpa only [c,V,Nat.add_zero] using word
  have he2 := can
  have ht2 := actual_width_four_positive t L d (by omega) he2
  obtain ⟨e3,K3,he3,hw3,hmap3⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht2 he2
  let q3 := columnSum e3 K3
  have ha3 : Admissible K3 q3 := canonical_admissible _ _ _ he3
  change nextWidth q3 K3 = L at hw3
  have hmax3 : nextWidth q3 K3 ≤ K3+1 := by
    unfold nextWidth
    split <;> omega
  have hK3 : 7 ≤ K3 := by omega
  have hip3 := (image_five q3 K3 L d (by omega) hmap3).trans hp2
  have ho3 : DecimalDigits.carry q3 K3 = 1 := by
    by_cases hz : DecimalDigits.carry q3 K3 = 0
    · have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
        q3 K3 5 [3,11,16,12+c,V] ha3 (by omega) hz hip3
      obtain ⟨A,B,C,hs⟩ := rAccepted[ng_three_eleven_sixteen_high_first_two] c V _ hno
      have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
      have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
      change columnSum e3 K3 0 = 1 at h0
      change columnSum e3 K3 1 = 15 at h1
      have ht3 := actual_width_four_positive (t-1) K3 e3 (by omega) he3
      exact False.elim
        (Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
          (t-1) K3 e3 ht3 (by omega) he3 h0 (by omega))
    · have hbit := DecimalDigits.carry_bounded q3 K3 ha3.2.2.1 K3 (Nat.le_refl K3)
      omega
  have hK3K2 : K3+1 = L := by simpa [nextWidth,ho3] using hw3
  obtain ⟨hzero3,htail3⟩ := growing_five_frame 3 11 16 (12+c) V
    q3 K3 ha3 (by omega) ho3 hip3
  change q3 0 = 12 at hzero3
  change OverflowTail [11,16,12+c,V] (segment q3 1 4) 12 1 1 at htail3
  obtain ⟨a,b,r,F,z,_m,ha,hb,hr,_hF,hz,_hm,hs3,_hrevC,_hcolF,_hrevF,hGcases⟩ :=
    growing_three_eleven_sixteen_selected_source c V hc hVcases _ htail3
  have hp3 := prefix_five_of_tail q3 12 (8+9*a) (8+9*b) (4+c+9*r) F hzero3 hs3
  obtain ⟨e4,K4,he4,hK4K3,hw4,hmap4,ho4,hno4⟩ :=
    actual_nongrowing_five_relation (t-1) K3
      12 (8+9*a) (8+9*b) (4+c+9*r) F e3
      (by omega) he3 hp3 (by
        intro q K had _hK hip
        have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
        change nextColumns q K 0 = 12 at hhead
        exact forward_head_gt_ten_nongrowing q K had (by omega))
  obtain ⟨D,E,n4,m4,hD,hE,hn4,hm4,hp4,hrevD,hcolD,hrevE,hcolE⟩ :=
    ng_twelve_eight_family_five a b (4+c+9*r) F ha hb _ hno4
  have ha1 : a = 1 := by
    by_cases hzero : a = 0
    · have hshort : wordPrefix (columnSum e4 K4) 3 = [6,4,4+4*b] := by
        simpa only [hzero,Nat.mul_zero,Nat.add_zero] using
          (first_three_of_five (columnSum e4 K4) 6 (4+4*a) (4+10*a+4*b) D E hp4)
      exact False.elim (Actual196TwoFourteenOuterOneZero.actual_six_four_bounded_impossible
        ((t-1)-1) K4 (4+4*b) e4 (by omega) (by omega) he4 hshort)
    · omega
  have hb1 : b = 1 := by
    by_cases hzero : b = 0
    · have hrev : SevenColumn.carry D n4 = 0 := by simpa only [hzero] using hrevD
      have hcol : 4+c+9*r = lowDigit D 1 + lowDigit D n4 := by
        simpa only [ha1] using hcolD
      have hDsmall : D ≤ 8 := by
        have hDdiv : (D+n4)/10 = 0 := hrev
        have hDle : D ≤ 9 := by omega
        by_cases hD9 : D = 9
        · have hn4zero : n4 = 0 := by
            rw [hD9] at hDdiv
            omega
          rw [hD9,hn4zero] at hcol
          change 4+c+9*r = 9 at hcol
          omega
        · omega
      have hshort : wordPrefix (columnSum e4 K4) 4 = [6,8,14,D] := by
        simpa only [ha1,hzero,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using
          (first_four_of_five (columnSum e4 K4) 6 (4+4*a) (4+10*a+4*b) D E hp4)
      exact False.elim (actual_six_eight_fourteen_low_fourth_impossible
        ((t-1)-1) K4 D e4 (by omega) hDsmall he4 hshort)
    · omega
  have hp4' : wordPrefix (columnSum e4 K4) 5 = [6,8,18,D,E] := by
    simpa only [ha1,hb1,Nat.mul_one] using hp4
  have hrevD' : SevenColumn.carry D n4 = 1 := by simpa only [hb1] using hrevD
  have hcolD' : 4+c+9*r = lowDigit D 1 + lowDigit D n4 := by simpa only [ha1] using hcolD
  have hcolE' : F = lowDigit E (SevenColumn.carry D 1) + lowDigit E m4 := by
    simpa only [ha1] using hcolE
  obtain ⟨e5,K5,he5,hK5K4,hw5,hmap5,ho5,hno5⟩ :=
    actual_nongrowing_five_relation ((t-1)-1) K4 6 8 18 D E e4
      (by omega) he4 hp4' (by
        intro q K had hK hip
        exact short_forward_nongrowing 6 [8,18,D,E] (by decide) (by decide)
          (fun src h => growing_six_eight_high_impossible 18 [D,E] src (by decide) h)
          q K had (by change 5 ≤ K; exact hK) hip)
  obtain ⟨U,W,n5,m5,hU,hW,hn5,hm5,hp5,hrevU,hcolU,hrevW,hcolW⟩ :=
    ng_six_eight_eighteen_five D E _ hno5

  rcases hGcases with ⟨_hVsmall,hr1,_hz0,hF9⟩ | ⟨hc1,_hV9,_hFform⟩
  ·
    have hcol13 : 13+c = lowDigit D 1 + lowDigit D n4 := by omega
    have hE9 : 9 = lowDigit E (SevenColumn.carry D 1) + lowDigit E m4 := by
      simpa only [hF9] using hcolE'
    obtain ⟨hD16,_hn4c,hElo,hEhi⟩ :=
      high_first_terminal_values c D E n4 m4 hc hD hE hn4 hm4 hrevD' hcol13 hrevE hE9
    have hU16 : 16 = lowDigit U 0 + lowDigit U n5 := by
      simpa only [hD16] using hcolU
    obtain ⟨hU8,_hn50,hWlo,hWhi⟩ :=
      lower_first_terminal_values E U W n5 m5 hElo hEhi hU hW hn5 hm5
        hrevU hU16 hrevW hcolW
    have hmiddle : wordPrefix (columnSum e5 K5) 5 = [3,4,9,8,W] := by
      simpa only [hU8] using hp5
    have hreturn := actual_three_four_nine_eight_return_history
      (((t-1)-1)-1) K5 W e5 (by omega) (by omega) (by omega) he5 hmiddle
    have hW8 := hreturn.2.2.2.2.2.1
    omega
  · omega

private theorem entrance_width_room
    (L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (word : wordPrefix (columnSum d L) 5=[14,7,8,11,16]) : 8≤L := by
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have second := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change columnSum d L 0=14 at first
  change columnSum d L 1=7 at second
  change columnSum d L 2=8 at third
  change columnSum d L 4=16 at fifth
  by_cases wide : 8≤L
  · exact wide
  · have choices : L=5 ∨ L=6 ∨ L=7 := by omega
    rcases choices with rfl | rfl | rfl
    · have reflection := columnSum_symmetric d 5 0 (by decide)
      change columnSum d 5 0=columnSum d 5 4 at reflection
      omega
    · have reflection := columnSum_symmetric d 6 1 (by decide)
      change columnSum d 6 1=columnSum d 6 4 at reflection
      omega
    · have reflection := columnSum_symmetric d 7 2 (by decide)
      change columnSum d 7 2=columnSum d 7 4 at reflection
      omega

private theorem entrance_values :
    ∀ (Z V : Fin 10) (n m : Fin 2),
      16=lowDigit Z.val 0+lowDigit Z.val n.val →
      Z.val=lowDigit V.val 1+lowDigit V.val m.val →
      Z.val=8 ∧ V.val=3 := by decide

theorem actual_fourteen_seven_eight_eleven_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[14,7,8,11,16]) : False := by
  have wide := entrance_width_room L d hL word
  obtain ⟨e1,K1,he1,hK1L,hw1,hmap1,ho1,hno1⟩ :=
    actual_nongrowing_five_relation t L 14 7 8 11 16 d
      (by omega) can word (by
        intro q K ha _hK hip
        have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
        change nextColumns q K 0=14 at hhead
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  obtain ⟨Z,n1,hn1,hp1,hrevZ,hcolZ,hZ⟩ :=
    rAccepted[ng_fourteen_seven_eight_high_fourth] 0 16 (by decide) _ hno1
  obtain ⟨e2,K2,he2,hK2K1,hw2,hmap2,ho2,hno2⟩ :=
    actual_nongrowing_five_relation (t-1) K1 7 3 14 5 Z e1
      (by omega) he1 hp1 (by
        intro q K ha hK hip
        exact short_forward_nongrowing 7 [3,14,5,Z]
          (by decide) (by decide)
          (rAccepted[growing_seven_three_fourteen_high_impossible] 0 Z)
          q K ha (by change 5≤K; exact hK) hip)
  obtain ⟨V,n2,hn2,hp2,hrevV,hcolV,hV⟩ :=
    rAccepted[ng_seven_three_fourteen_high_fourth] 0 Z (by decide) _ hno2
  obtain ⟨_hZ8,hV3⟩ :=
    entrance_values ⟨Z,by omega⟩ ⟨V,by omega⟩ ⟨n1,hn1⟩ ⟨n2,hn2⟩ hcolZ hcolV
  have selected : wordPrefix (columnSum e2 K2) 5=[3,11,16,12,3] := by
    simpa only [hV3,Nat.mul_zero,Nat.add_zero] using hp2
  exact actual_three_eleven_sixteen_twelve_three_impossible
    ((t-1)-1) K2 e2 (by omega) he2 selected

#print axioms actual_three_eleven_sixteen_twelve_three_impossible
#print axioms actual_fourteen_seven_eight_eleven_sixteen_impossible
end P196.Actual196NongrowthAdjacency.FourteenSevenEightElevenSixteenExclusion
