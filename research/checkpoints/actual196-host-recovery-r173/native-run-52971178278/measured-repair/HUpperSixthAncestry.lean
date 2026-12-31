import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196TwoFourteenOuterMiddleRows
import P196.Actual196TwoFourteenOuterDescent
import P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
import P196.Actual196NongrowthAdjacency.HUpperSixthRows

/-! SOURCE_ONLY_UNCOMPILED.
Exactly two actual predecessor steps from the supplied upper six-prefix.
The nine new six-prefix rows are isolated in HUpperSixthRows. Two second-step
five-prefix rows are reused from the saved original checkpoint, without new
inverse calls. The accepted [2,13,14] exclusion is applied at its own width.
Every public actual entrance requires own width at least seven. This makes
each predecessor width at least six before using its original sixth emission.
No width-six entrance or unconditional actual occurrence is asserted. -/
namespace P196.Actual196NongrowthAdjacency.HUpperSixthAncestry
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
open P196.Actual196NongrowthAdjacency.HUpperSixthRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def secondTarget (i : Fin 9) : List Nat :=
  if i.val<6 then [5,7,10,14,9] else [5,7,10,14,14]

def nongrowingFive (i : Fin 9) : List Nat :=
  if i.val<6 then [2,13,14,16,14] else [2,13,14,16,16]

def growingFives (i : Fin 9) : List (List Nat) :=
  if i.val<6 then [[14,2,8,6,3],[14,2,8,6,12],[14,2,8,15,3],[14,2,8,15,12],[14,2,17,6,3],[14,2,17,6,12],[14,2,17,15,3],[14,2,17,15,12],[14,11,8,6,3],[14,11,8,6,12],[14,11,8,15,3],[14,11,8,15,12],[14,11,17,6,3],[14,11,17,6,12],[14,11,17,15,3],[14,11,17,15,12]]
  else [[14,2,8,6,8],[14,2,8,6,17],[14,2,8,15,8],[14,2,8,15,17],[14,2,17,6,8],[14,2,17,6,17],[14,2,17,15,8],[14,2,17,15,17],[14,11,8,6,8],[14,11,8,6,17],[14,11,8,15,8],[14,11,8,15,17],[14,11,17,6,8],[14,11,17,6,17],[14,11,17,15,8],[14,11,17,15,17]]

def LowerSix (q : Nat → Nat) : List Nat :=
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,
   DecimalDigits.carry q 2,DecimalDigits.carry q 3,
   DecimalDigits.carry q 4,DecimalDigits.carry q 5,DecimalDigits.carry q 6]

def UpperSix (q : Nat → Nat) (K : Nat) : List Nat :=
  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
   DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
   DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5),
   DecimalDigits.carry q (K-6)]

def UpperTwoStepHistory (t W : Nat) (d : Nat → Nat) (i : Fin 9) : Prop :=
  ∃ (e : Nat → Nat) (K : Nat) (f : Nat → Nat) (J : Nat),
    PreviousColumnRow t W d e K 0 ∧
    Admissible K (columnSum e K) ∧ K=W ∧ 7≤K ∧ 1≤t ∧
    wordPrefix (columnSum e K) 6=(upperProfile i).source ∧
    LowerSix (columnSum e K)=(upperProfile i).low ∧
    UpperSix (columnSum e K) K=(upperProfile i).high ∧
    PreviousColumnRow (t-1) K e f J 1 ∧
    Admissible J (columnSum f J) ∧ J+1=K ∧ 6≤J ∧ 2≤t ∧
    wordPrefix (columnSum f J) 5∈growingFives i ∧
    columnSum e K 5=
      (columnSum f J 5+DecimalDigits.carry (columnSum f J) 5)%10+
      (columnSum f J 4+DecimalDigits.carry (columnSum f J) (J-5))%10

private theorem profile_source_five (i : Fin 9) :
    (upperProfile i).source.take 5=secondTarget i := by
  have checked : ∀ j : Fin 9, (upperProfile j).source.take 5=secondTarget j := by decide
  exact checked i

private theorem profile_source_head (i : Fin 9) :
    (upperProfile i).source.getD 0 0=5 := by
  have checked : ∀ j : Fin 9, (upperProfile j).source.getD 0 0=5 := by decide
  exact checked i

private theorem profile_low_checked (i : Fin 9) :
    LowerSix (fun j => (upperProfile i).source.getD j 0)=(upperProfile i).low := by
  have checked : ∀ j : Fin 9,
      LowerSix (fun k => (upperProfile j).source.getD k 0)=(upperProfile j).low := by decide
  exact checked i

private theorem profile_high_checked (i : Fin 9) (j : Fin 6) :
    ((upperProfile i).source.getD j.val 0+
      (upperProfile i).high.getD (j.val+1) 0)/10=
      (upperProfile i).high.getD j.val 0 := by
  have checked : ∀ a : Fin 9, ∀ b : Fin 6,
      ((upperProfile a).source.getD b.val 0+
        (upperProfile a).high.getD (b.val+1) 0)/10=
        (upperProfile a).high.getD b.val 0 := by decide
  exact checked i j

private theorem profile_cut_checked (i : Fin 9) (n : Fin 2)
    (emission : (upperProfile i).input.getD 5 0=
      ((upperProfile i).source.getD 5 0+(upperProfile i).low.getD 5 0)%10+
      ((upperProfile i).source.getD 5 0+n.val)%10) :
    n.val=(upperProfile i).high.getD 6 0 := by
  have checked : ∀ a : Fin 9, ∀ b : Fin 2,
      (upperProfile a).input.getD 5 0=
        ((upperProfile a).source.getD 5 0+(upperProfile a).low.getD 5 0)%10+
        ((upperProfile a).source.getD 5 0+b.val)%10 →
      b.val=(upperProfile a).high.getD 6 0 := by decide
  exact checked i n emission

private theorem profile_survival (i : Fin 9)
    (bound : if i.val<6 then (upperProfile i).source.getD 5 0≤13
      else 7≤(upperProfile i).source.getD 5 0) :
    i.val∈[0,2,4] := by
  have checked : ∀ j : Fin 9,
      (if j.val<6 then (upperProfile j).source.getD 5 0≤13
        else 7≤(upperProfile j).source.getD 5 0) →
      j.val∈[0,2,4] := by decide
  exact checked i bound

private theorem profile_high_eta (i : Fin 9) :
    [(upperProfile i).high.getD 0 0,(upperProfile i).high.getD 1 0,
     (upperProfile i).high.getD 2 0,(upperProfile i).high.getD 3 0,
     (upperProfile i).high.getD 4 0,(upperProfile i).high.getD 5 0,
     (upperProfile i).high.getD 6 0]=(upperProfile i).high := by
  have checked : ∀ j : Fin 9,
      [(upperProfile j).high.getD 0 0,(upperProfile j).high.getD 1 0,
       (upperProfile j).high.getD 2 0,(upperProfile j).high.getD 3 0,
       (upperProfile j).high.getD 4 0,(upperProfile j).high.getD 5 0,
       (upperProfile j).high.getD 6 0]=(upperProfile j).high := by decide
  exact checked i


private theorem actual_profile_ports
    (q : Nat → Nat) (K : Nat) (i : Fin 9)
    (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=0)
    (wordEq : wordPrefix q 6=(upperProfile i).source)
    (imageEq : wordPrefix (nextColumns q K) 6=(upperProfile i).input) :
    LowerSix q=(upperProfile i).low ∧ UpperSix q K=(upperProfile i).high := by
  have q0 := congrArg (fun xs : List Nat => xs.getD 0 0) wordEq
  change q 0=(upperProfile i).source.getD 0 0 at q0
  have q1 := congrArg (fun xs : List Nat => xs.getD 1 0) wordEq
  change q 1=(upperProfile i).source.getD 1 0 at q1
  have q2 := congrArg (fun xs : List Nat => xs.getD 2 0) wordEq
  change q 2=(upperProfile i).source.getD 2 0 at q2
  have q3 := congrArg (fun xs : List Nat => xs.getD 3 0) wordEq
  change q 3=(upperProfile i).source.getD 3 0 at q3
  have q4 := congrArg (fun xs : List Nat => xs.getD 4 0) wordEq
  change q 4=(upperProfile i).source.getD 4 0 at q4
  have q5 := congrArg (fun xs : List Nat => xs.getD 5 0) wordEq
  change q 5=(upperProfile i).source.getD 5 0 at q5
  have low : LowerSix q=(upperProfile i).low := by
    simpa only [LowerSix,DecimalDigits.carry,q0,q1,q2,q3,q4,q5]
      using profile_low_checked i
  have low5 := congrArg (fun xs : List Nat => xs.getD 5 0) low
  change DecimalDigits.carry q 5=(upperProfile i).low.getD 5 0 at low5
  have output5 := congrArg (fun xs : List Nat => xs.getD 5 0) imageEq
  change nextColumns q K 5=(upperProfile i).input.getD 5 0 at output5
  have cutBound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
  have bit : DecimalDigits.carry q (K-6)<2 := by omega
  have emission := folded_emission_no_overflow q K 5 (by omega) ad.2.2.2.1 mode
  have idx : K-1-5=K-6 := by omega
  simp only [idx,q5,low5,output5] at emission
  have cut : DecimalDigits.carry q (K-6)=(upperProfile i).high.getD 6 0 :=
    profile_cut_checked i ⟨DecimalDigits.carry q (K-6),bit⟩ emission

  have r5 := (folded_carry_transition q K 5 (by omega) ad.2.2.2.1).2
  have idx5 : K-1-5=K-6 := by omega
  rw [idx5] at r5
  have high5 : DecimalDigits.carry q (K-5)=(upperProfile i).high.getD 5 0 := by
    rw [q5,cut] at r5
    exact r5.trans (profile_high_checked i ⟨5,by decide⟩)

  have r4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  have idx4 : K-1-4=K-5 := by omega
  rw [idx4] at r4
  have high4 : DecimalDigits.carry q (K-4)=(upperProfile i).high.getD 4 0 := by
    rw [q4,high5] at r4
    exact r4.trans (profile_high_checked i ⟨4,by decide⟩)

  have r3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  have idx3 : K-1-3=K-4 := by omega
  rw [idx3] at r3
  have high3 : DecimalDigits.carry q (K-3)=(upperProfile i).high.getD 3 0 := by
    rw [q3,high4] at r3
    exact r3.trans (profile_high_checked i ⟨3,by decide⟩)

  have r2 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  have idx2 : K-1-2=K-3 := by omega
  rw [idx2] at r2
  have high2 : DecimalDigits.carry q (K-2)=(upperProfile i).high.getD 2 0 := by
    rw [q2,high3] at r2
    exact r2.trans (profile_high_checked i ⟨2,by decide⟩)

  have r1 := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2
  have idx1 : K-1-1=K-2 := by omega
  rw [idx1] at r1
  have high1 : DecimalDigits.carry q (K-1)=(upperProfile i).high.getD 1 0 := by
    rw [q1,high2] at r1
    exact r1.trans (profile_high_checked i ⟨1,by decide⟩)

  have r0 := (folded_carry_transition q K 0 (by omega) ad.2.2.2.1).2
  have idx0 : K-1-0=K-1 := by omega
  rw [idx0] at r0
  have high0 : DecimalDigits.carry q (K-0)=(upperProfile i).high.getD 0 0 := by
    rw [q0,high1] at r0
    exact r0.trans (profile_high_checked i ⟨0,by decide⟩)

  simp only [Nat.sub_zero] at high0
  refine ⟨low,?_⟩
  unfold UpperSix
  rw [high0,high1,high2,high3,high4,high5,cut]
  exact profile_high_eta i

private theorem checked_saved_row
    (target : List Nat) (sources : List (List Nat))
    (listed : (target,sources)∈newExploredRows) :
    prefixPredecessors target=sources := by
  have checked := (List.all_eq_true.mp complete_new_explored_rows)
    (target,sources) listed
  change decide (prefixPredecessors target=sources)=true at checked
  exact of_decide_eq_true checked

private theorem second_predecessors (i : Fin 9) :
    prefixPredecessors (secondTarget i)=nongrowingFive i :: growingFives i := by
  by_cases h : i.val<6
  · simp only [secondTarget,nongrowingFive,growingFives,h,if_true]
    exact checked_saved_row [5,7,10,14,9]
      [[2,13,14,16,14],[14,2,8,6,3],[14,2,8,6,12],[14,2,8,15,3],[14,2,8,15,12],[14,2,17,6,3],[14,2,17,6,12],[14,2,17,15,3],[14,2,17,15,12],[14,11,8,6,3],[14,11,8,6,12],[14,11,8,15,3],[14,11,8,15,12],[14,11,17,6,3],[14,11,17,6,12],[14,11,17,15,3],[14,11,17,15,12]] (by decide)
  · simp only [secondTarget,nongrowingFive,growingFives,h,if_false]
    exact checked_saved_row [5,7,10,14,14]
      [[2,13,14,16,16],[14,2,8,6,8],[14,2,8,6,17],[14,2,8,15,8],[14,2,8,15,17],[14,2,17,6,8],[14,2,17,6,17],[14,2,17,15,8],[14,2,17,15,17],[14,11,8,6,8],[14,11,8,6,17],[14,11,8,15,8],[14,11,8,15,17],[14,11,17,6,8],[14,11,17,6,17],[14,11,17,15,8],[14,11,17,15,17]] (by decide)

private theorem nongrowing_head (i : Fin 9) :
    (nongrowingFive i).take 3=[2,13,14] := by
  unfold nongrowingFive
  split <;> rfl

private theorem growing_entry_facts (i : Fin 9) (s : List Nat)
    (member : s∈growingFives i) :
    s.getD 0 0=14 ∧
      (if i.val<6 then s.getD 4 0=3 ∨ s.getD 4 0=12
       else s.getD 4 0=8 ∨ s.getD 4 0=17) := by
  have checked : ∀ j : Fin 9,
      (growingFives j).all (fun row =>
        decide (row.getD 0 0=14 ∧
          (if j.val<6 then row.getD 4 0=3 ∨ row.getD 4 0=12
           else row.getD 4 0=8 ∨ row.getD 4 0=17)))=true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp (checked i)) s member)

private theorem image_six
    (q : Nat → Nat) (K W : Nat) (d : Nat → Nat) (room : 6≤W)
    (columns : ∀ i, i<W → nextColumns q K i=columnSum d W i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d W) 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
     columnSum d W 3,columnSum d W 4,columnSum d W 5]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
    columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]

private theorem image_five
    (q : Nat → Nat) (K W : Nat) (d : Nat → Nat) (room : 5≤W)
    (columns : ∀ i, i<W → nextColumns q K i=columnSum d W i) :
    wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d W) 5 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4]=
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
     columnSum d W 3,columnSum d W 4]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
    columns 3 (by omega),columns 4 (by omega)]

private theorem growing_sixth_emission
    (q : Nat → Nat) (J v : Nat) (room : 6≤J)
    (ad : Admissible J q) (mode : DecimalDigits.carry q J=1)
    (image : nextColumns q J 5=v) :
    v=(q 5+DecimalDigits.carry q 5)%10+
      (q 4+DecimalDigits.carry q (J-5))%10 := by
  have emitted := folded_emission_overflow q J 5 (by omega) mode
  have delayed := folded_delay_update q J 4 (by omega) ad.2.2.2.1
  have idx : J-1-4=J-5 := by omega
  rw [idx] at delayed
  change extended q J (J-5)=(q 4+DecimalDigits.carry q (J-5))%10 at delayed
  rw [image,delayed] at emitted
  exact emitted

private theorem small_last_bound
    (B Z x v n : Nat) (hn : n<2) (hv : v=3 ∨ v=12)
    (emission : B=(Z+x)%10+(v+n)%10) : B≤13 := by
  have lower : (Z+x)%10≤9 := by
    have h := Nat.mod_lt (Z+x) (by decide : 0<10)
    omega
  have choices : n=0 ∨ n=1 := by omega
  rcases hv with rfl | rfl <;> rcases choices with rfl | rfl <;> omega

private theorem large_last_bound
    (B Z x v n : Nat) (hn : n<2) (hv : v=8 ∨ v=17)
    (emission : B=(Z+x)%10+(v+n)%10) : 7≤B := by
  have choices : n=0 ∨ n=1 := by omega
  rcases hv with rfl | rfl <;> rcases choices with rfl | rfl <;> omega

theorem actual_upper_profile_history
    (t W : Nat) (d : Nat → Nat) (i : Fin 9)
    (room : 7≤W) (can : Canonical (orbit 196 t) d W)
    (wordEq : wordPrefix (columnSum d W) 6=(upperProfile i).input) :
    i.val∈[0,2,4] ∧ UpperTwoStepHistory t W d i := by
  have positive := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,canE,widthE,mapE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  have widthBoundE : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have roomE : 6≤K := by omega
  have adE := canonical_admissible _ _ _ canE
  have imageE := image_six (columnSum e K) K W d (by omega) mapE
  have memberE := actual_mem_prefixPredecessors (columnSum e K) K 6 adE (by decide) roomE
  rw [imageE,wordEq,upper_profile_predecessors i] at memberE
  have wordE : wordPrefix (columnSum e K) 6=(upperProfile i).source := by
    simpa only [List.mem_singleton] using memberE
  have headE := congrArg (fun xs : List Nat => xs.getD 0 0) wordE
  change columnSum e K 0=(upperProfile i).source.getD 0 0 at headE
  rw [profile_source_head i] at headE
  have modeE := NormalizationBridge.outer_small_no_overflow
    (columnSum e K) K adE (by omega)
  have sameWidth : K=W := by simpa [nextWidth,modeE] using widthE
  have wideE : 7≤K := by omega
  have previousE : PreviousColumnRow t W d e K 0 := ⟨canE,widthE,mapE,modeE⟩
  have ports := actual_profile_ports (columnSum e K) K i adE roomE modeE
    wordE (imageE.trans wordEq)
  have positiveE := actual_width_four_positive (t-1) K e (by omega) canE
  obtain ⟨f,J,canF,widthF,mapF⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (t-1) K e positiveE canE
  have widthBoundF : nextWidth (columnSum f J) J≤J+1 := by
    unfold nextWidth
    split <;> omega
  have roomF : 6≤J := by omega
  have adF := canonical_admissible _ _ _ canF
  have wordE5 := congrArg (fun xs : List Nat => xs.take 5) wordE
  change wordPrefix (columnSum e K) 5=(upperProfile i).source.take 5 at wordE5
  rw [profile_source_five i] at wordE5
  have imageF := image_five (columnSum f J) J K e (by omega) mapF
  have memberF := actual_mem_prefixPredecessors (columnSum f J) J 5 adF (by decide) (by omega)
  rw [imageF,wordE5,second_predecessors i] at memberF
  rcases List.mem_cons.mp memberF with dead | live
  · have head := congrArg (fun xs : List Nat => xs.take 3) dead
    change wordPrefix (columnSum f J) 3=(nongrowingFive i).take 3 at head
    rw [nongrowing_head i] at head
    exact False.elim
      (Actual196TwoFourteenOuterAncestry.actual_two_thirteen_even_large_impossible
        ((t-1)-1) J 0 f (by omega) (by decide) canF (by simpa using head))
  · have facts := growing_entry_facts i (wordPrefix (columnSum f J) 5) live
    have headF := facts.1
    change columnSum f J 0=14 at headF
    have lastF := facts.2
    change (if i.val<6 then columnSum f J 4=3 ∨ columnSum f J 4=12
      else columnSum f J 4=8 ∨ columnSum f J 4=17) at lastF
    have modeF := OverflowNormalizationNine.outer_large_overflow
      (columnSum f J) J adF (by omega)
    have widthJF : J+1=K := by simpa [nextWidth,modeF] using widthF
    have previousF : PreviousColumnRow (t-1) K e f J 1 :=
      ⟨canF,widthF,mapF,modeF⟩
    have emission := growing_sixth_emission (columnSum f J) J (columnSum e K 5)
      roomF adF modeF (mapF 5 (by omega))
    have carryBound := DecimalDigits.carry_bounded
      (columnSum f J) J adF.2.2.1 (J-5) (by omega)
    have bit : DecimalDigits.carry (columnSum f J) (J-5)<2 := by omega
    have bounds : if i.val<6 then columnSum e K 5≤13 else 7≤columnSum e K 5 := by
      by_cases h : i.val<6
      · simp only [h,if_true] at lastF ⊢
        exact small_last_bound (columnSum e K 5) (columnSum f J 5)
          (DecimalDigits.carry (columnSum f J) 5) (columnSum f J 4)
          (DecimalDigits.carry (columnSum f J) (J-5)) bit lastF emission
      · simp only [h,if_false] at lastF ⊢
        exact large_last_bound (columnSum e K 5) (columnSum f J 5)
          (DecimalDigits.carry (columnSum f J) 5) (columnSum f J 4)
          (DecimalDigits.carry (columnSum f J) (J-5)) bit lastF emission
    have sixthE := congrArg (fun xs : List Nat => xs.getD 5 0) wordE
    change columnSum e K 5=(upperProfile i).source.getD 5 0 at sixthE
    have surviving := profile_survival i (by simpa only [sixthE] using bounds)
    refine ⟨surviving,e,K,f,J,previousE,adE,sameWidth,wideE,?_,wordE,
      ports.1,ports.2,previousF,adF,widthJF,roomF,?_,live,emission⟩
    · omega
    · omega

theorem actual_upper_zero_high_impossible
    (t W : Nat) (d : Nat → Nat) (Y : Nat)
    (room : 7≤W) (lo : 2≤Y) (hi : Y≤4)
    (can : Canonical (orbit 196 t) d W)
    (wordEq : wordPrefix (columnSum d W) 6=[10,15,1,10,0,Y+9]) : False := by
  have choices : Y=2 ∨ Y=3 ∨ Y=4 := by omega
  rcases choices with rfl | rfl | rfl
  · have impossible := (actual_upper_profile_history t W d ⟨1,by decide⟩
      room can (by exact wordEq)).1
    exact (by decide : ¬ (1:Nat)∈([0,2,4]:List Nat)) impossible
  · have impossible := (actual_upper_profile_history t W d ⟨3,by decide⟩
      room can (by exact wordEq)).1
    exact (by decide : ¬ (3:Nat)∈([0,2,4]:List Nat)) impossible
  · have impossible := (actual_upper_profile_history t W d ⟨5,by decide⟩
      room can (by exact wordEq)).1
    exact (by decide : ¬ (5:Nat)∈([0,2,4]:List Nat)) impossible

theorem actual_upper_nine_impossible
    (t W : Nat) (d : Nat → Nat) (Y : Nat)
    (room : 7≤W) (lo : 2≤Y) (hi : Y≤4)
    (can : Canonical (orbit 196 t) d W)
    (wordEq : wordPrefix (columnSum d W) 6=[10,15,1,10,9,Y+9]) : False := by
  have choices : Y=2 ∨ Y=3 ∨ Y=4 := by omega
  rcases choices with rfl | rfl | rfl
  · have impossible := (actual_upper_profile_history t W d ⟨6,by decide⟩
      room can (by exact wordEq)).1
    exact (by decide : ¬ (6:Nat)∈([0,2,4]:List Nat)) impossible
  · have impossible := (actual_upper_profile_history t W d ⟨7,by decide⟩
      room can (by exact wordEq)).1
    exact (by decide : ¬ (7:Nat)∈([0,2,4]:List Nat)) impossible
  · have impossible := (actual_upper_profile_history t W d ⟨8,by decide⟩
      room can (by exact wordEq)).1
    exact (by decide : ¬ (8:Nat)∈([0,2,4]:List Nat)) impossible

#check secondTarget
#check nongrowingFive
#check growingFives
#check LowerSix
#check UpperSix
#check UpperTwoStepHistory
#print axioms actual_upper_profile_history
#print axioms actual_upper_zero_high_impossible
#print axioms actual_upper_nine_impossible
end P196.Actual196NongrowthAdjacency.HUpperSixthAncestry
