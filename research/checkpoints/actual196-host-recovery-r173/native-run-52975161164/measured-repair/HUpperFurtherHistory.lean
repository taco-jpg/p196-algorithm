import P196.Actual196NongrowthAdjacency.HUpperSixthAncestry

/-! SOURCE_ONLY_UNCOMPILED.
Continuation only for the three upper profiles retained by the original
two-step result. The supplied first two maps and every carry conjunct remain
literal. Exactly two further actual predecessor steps use sixteen saved
five-prefix rows and eight new short four-prefix rows. No previous inverse
rows, accepted proofs, or broad graph are recomputed. Reflection on the
supplied maps first raises the original upper width to at least twelve. -/
namespace P196.Actual196NongrowthAdjacency.HUpperFurtherHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
open P196.Actual196NongrowthAdjacency.HUpperSixthRows
open P196.Actual196NongrowthAdjacency.HUpperSixthAncestry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

structure FurtherProfile where
  target : List Nat
  first : List Nat
  second : List Nat
deriving DecidableEq

def furtherProfile (r : Fin 16) : FurtherProfile :=
  match r.val with
  | 0 => ⟨[14,2,8,6,3],[7,1,4,3,1],[3,10,11,11]⟩
  | 1 => ⟨[14,2,8,6,12],[7,1,4,3,6],[3,10,11,11]⟩
  | 2 => ⟨[14,2,8,15,3],[7,1,4,7,11],[3,10,11,13]⟩
  | 3 => ⟨[14,2,8,15,12],[7,1,4,7,16],[3,10,11,13]⟩
  | 4 => ⟨[14,2,17,6,3],[7,1,8,13,1],[3,10,13,16]⟩
  | 5 => ⟨[14,2,17,6,12],[7,1,8,13,5],[3,10,13,16]⟩
  | 6 => ⟨[14,2,17,15,3],[7,1,8,17,11],[3,10,13,18]⟩
  | 7 => ⟨[14,2,17,15,12],[7,1,8,17,15],[3,10,13,18]⟩
  | 8 => ⟨[14,11,8,6,3],[7,5,14,2,11],[3,12,16,10]⟩
  | 9 => ⟨[14,11,8,6,12],[7,5,14,2,16],[3,12,16,10]⟩
  | 10 => ⟨[14,11,8,15,3],[7,5,14,7,1],[3,12,16,13]⟩
  | 11 => ⟨[14,11,8,15,12],[7,5,14,7,6],[3,12,16,13]⟩
  | 12 => ⟨[14,11,17,6,3],[7,5,18,12,11],[3,12,18,15]⟩
  | 13 => ⟨[14,11,17,6,12],[7,5,18,12,15],[3,12,18,15]⟩
  | 14 => ⟨[14,11,17,15,3],[7,5,18,17,1],[3,12,18,18]⟩
  | _ => ⟨[14,11,17,15,12],[7,5,18,17,5],[3,12,18,18]⟩

def SuppliedUpperTwoSteps
    (t W : Nat) (d : Nat → Nat) (i : Fin 9)
    (e : Nat → Nat) (K : Nat) (f : Nat → Nat) (J : Nat) : Prop :=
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

def FurtherOnSameUpperPair
    (t W : Nat) (d : Nat → Nat) (i : Fin 9)
    (e : Nat → Nat) (K : Nat) (f : Nat → Nat) (J : Nat) : Prop :=
  SuppliedUpperTwoSteps t W d i e K f J ∧ 11≤J ∧ 12≤W ∧
  ∃ (r : Fin 16) (g : Nat → Nat) (L : Nat) (h : Nat → Nat) (M : Nat),
    wordPrefix (columnSum f J) 5=(furtherProfile r).target ∧
    PreviousColumnRow ((t-1)-1) J f g L 0 ∧
    Admissible L (columnSum g L) ∧ L=J ∧ 11≤L ∧
    wordPrefix (columnSum g L) 5=(furtherProfile r).first ∧
    PreviousColumnRow (((t-1)-1)-1) L g h M 0 ∧
    Admissible M (columnSum h M) ∧ M=L ∧ 11≤M ∧ 4≤t ∧
    wordPrefix (columnSum h M) 4=(furtherProfile r).second

def UpperFourStepHistory (t W : Nat) (d : Nat → Nat) (i : Fin 9) : Prop :=
  ∃ (e : Nat → Nat) (K : Nat) (f : Nat → Nat) (J : Nat),
    FurtherOnSameUpperPair t W d i e K f J

private theorem new_four_row_0 :
    prefixPredecessors [7,1,4,3]=[[3,10,11,11]] := by
  decide

private theorem new_four_row_1 :
    prefixPredecessors [7,1,4,7]=[[3,10,11,13]] := by
  decide

private theorem new_four_row_2 :
    prefixPredecessors [7,1,8,13]=[[3,10,13,16]] := by
  decide

private theorem new_four_row_3 :
    prefixPredecessors [7,1,8,17]=[[3,10,13,18]] := by
  decide

private theorem new_four_row_4 :
    prefixPredecessors [7,5,14,2]=[[3,12,16,10]] := by
  decide

private theorem new_four_row_5 :
    prefixPredecessors [7,5,14,7]=[[3,12,16,13]] := by
  decide

private theorem new_four_row_6 :
    prefixPredecessors [7,5,18,12]=[[3,12,18,15]] := by
  decide

private theorem new_four_row_7 :
    prefixPredecessors [7,5,18,17]=[[3,12,18,18]] := by
  decide

private theorem saved_five_predecessors (r : Fin 16) :
    prefixPredecessors (furtherProfile r).target=[(furtherProfile r).first] := by
  have listed : ∀ j : Fin 16,
      ((furtherProfile j).target,[(furtherProfile j).first])∈newExploredRows := by
    decide
  have checked := (List.all_eq_true.mp complete_new_explored_rows)
    ((furtherProfile r).target,[(furtherProfile r).first]) (listed r)
  change decide
    (prefixPredecessors (furtherProfile r).target=[(furtherProfile r).first])=true at checked
  exact of_decide_eq_true checked

private theorem new_four_predecessors (r : Fin 16) :
    prefixPredecessors ((furtherProfile r).first.take 4)=[(furtherProfile r).second] := by
  have bound := r.isLt
  have choices : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 ∨ r.val=6 ∨ r.val=7 ∨ r.val=8 ∨ r.val=9 ∨ r.val=10 ∨ r.val=11 ∨ r.val=12 ∨ r.val=13 ∨ r.val=14 ∨ r.val=15 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simpa [furtherProfile,h] using new_four_row_0
  · simpa [furtherProfile,h] using new_four_row_0
  · simpa [furtherProfile,h] using new_four_row_1
  · simpa [furtherProfile,h] using new_four_row_1
  · simpa [furtherProfile,h] using new_four_row_2
  · simpa [furtherProfile,h] using new_four_row_2
  · simpa [furtherProfile,h] using new_four_row_3
  · simpa [furtherProfile,h] using new_four_row_3
  · simpa [furtherProfile,h] using new_four_row_4
  · simpa [furtherProfile,h] using new_four_row_4
  · simpa [furtherProfile,h] using new_four_row_5
  · simpa [furtherProfile,h] using new_four_row_5
  · simpa [furtherProfile,h] using new_four_row_6
  · simpa [furtherProfile,h] using new_four_row_6
  · simpa [furtherProfile,h] using new_four_row_7
  · simpa [furtherProfile,h] using new_four_row_7

private theorem select_further_profile
    (i : Fin 9) (selected : i.val∈[0,2,4])
    (w : List Nat) (member : w∈growingFives i) :
    ∃ r : Fin 16, w=(furtherProfile r).target := by
  have small : i.val<6 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
    omega
  have member0 : w∈growingFives ⟨0,by decide⟩ := by
    simpa [growingFives,small] using member
  let indices : List (Fin 16) := [⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨6,by decide⟩,⟨7,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨10,by decide⟩,⟨11,by decide⟩,⟨12,by decide⟩,⟨13,by decide⟩,⟨14,by decide⟩,⟨15,by decide⟩]
  have checked :
      (growingFives ⟨0,by decide⟩).all (fun w =>
        indices.any (fun r => decide (w=(furtherProfile r).target)))=true := by
    decide
  have selectedRow := (List.all_eq_true.mp checked) w member0
  obtain ⟨r,_listed,equal⟩ := List.any_eq_true.mp selectedRow
  exact ⟨r,of_decide_eq_true equal⟩

private theorem profile_heads (r : Fin 16) :
    (furtherProfile r).first.getD 0 0=7 ∧
    (furtherProfile r).second.getD 0 0=3 := by
  have checked : ∀ j : Fin 16,
      (furtherProfile j).first.getD 0 0=7 ∧
      (furtherProfile j).second.getD 0 0=3 := by decide
  exact checked r

private theorem selected_source_limits
    (i : Fin 9) (selected : i.val∈[0,2,4]) :
    (upperProfile i).source.getD 4 0=9 ∧
      10≤(upperProfile i).source.getD 5 0 := by
  have checked : ∀ j : Fin 9, j.val∈[0,2,4] →
      (upperProfile j).source.getD 4 0=9 ∧
      10≤(upperProfile j).source.getD 5 0 := by decide
  exact checked i selected

private theorem selected_growing_limits
    (i : Fin 9) (selected : i.val∈[0,2,4])
    (w : List Nat) (member : w∈growingFives i) :
    w.getD 2 0≠w.getD 3 0 ∧
    w.getD 2 0≠w.getD 4 0 ∧
    w.getD 3 0≠w.getD 4 0 ∧
    (w.getD 4 0=3 ∨ w.getD 4 0=12) := by
  have checked : ∀ j : Fin 9, j.val∈[0,2,4] →
      (growingFives j).all (fun row =>
        decide (row.getD 2 0≠row.getD 3 0 ∧
          row.getD 2 0≠row.getD 4 0 ∧
          row.getD 3 0≠row.getD 4 0 ∧
          (row.getD 4 0=3 ∨ row.getD 4 0=12)))=true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp (checked i selected)) w member)

private theorem doubled_small_last_bound
    (B v n : Nat) (bit : n<2) (last : v=3 ∨ v=12)
    (emission : B=(v+n)%10+(v+n)%10) : B≤8 := by
  have choices : n=0 ∨ n=1 := by omega
  rcases last with rfl | rfl <;> rcases choices with rfl | rfl <;> omega

private theorem supplied_width_bound
    (t W : Nat) (d : Nat → Nat) (i : Fin 9)
    (e : Nat → Nat) (K : Nat) (f : Nat → Nat) (J : Nat)
    (selected : i.val∈[0,2,4])
    (history : SuppliedUpperTwoSteps t W d i e K f J) :
    11≤J ∧ 12≤W := by
  rcases history with ⟨_,_,sameK,_,_,wordE,_,_,_,adF,widthJF,roomF,_,member,emission⟩
  have profile := selected_source_limits i selected
  have e4 := congrArg (fun xs : List Nat => xs.getD 4 0) wordE
  change columnSum e K 4=(upperProfile i).source.getD 4 0 at e4
  have e4nine : columnSum e K 4=9 := e4.trans profile.1
  have e5 := congrArg (fun xs : List Nat => xs.getD 5 0) wordE
  change columnSum e K 5=(upperProfile i).source.getD 5 0 at e5
  have e5large : 10≤columnSum e K 5 := by
    rw [e5]
    exact profile.2
  have facts := selected_growing_limits i selected (wordPrefix (columnSum f J) 5) member
  change columnSum f J 2≠columnSum f J 3 ∧
    columnSum f J 2≠columnSum f J 4 ∧
    columnSum f J 3≠columnSum f J 4 ∧
    (columnSum f J 4=3 ∨ columnSum f J 4=12) at facts
  have not6 : J≠6 := by
    intro eqJ
    have sym := columnSum_symmetric f J 2 (by omega)
    exact facts.1 (by simpa [eqJ] using sym)
  have not7 : J≠7 := by
    intro eqJ
    have sym := columnSum_symmetric f J 2 (by omega)
    exact facts.2.1 (by simpa [eqJ] using sym)
  have not8 : J≠8 := by
    intro eqJ
    have sym := columnSum_symmetric f J 3 (by omega)
    exact facts.2.2.1 (by simpa [eqJ] using sym)
  have not9 : J≠9 := by
    intro eqJ
    have eqK : K=10 := by omega
    have sym := columnSum_symmetric e K 4 (by omega)
    have equality : columnSum e K 4=columnSum e K 5 := by
      simpa [eqK] using sym
    omega
  have not10 : J≠10 := by
    intro eqJ
    have sym := columnSum_symmetric f J 4 (by omega)
    have equality : columnSum f J 5=columnSum f J 4 := by
      simpa [eqJ] using sym.symm
    have index : J-5=5 := by omega
    have doubled := emission
    rw [index,equality] at doubled
    have bounded := DecimalDigits.carry_bounded (columnSum f J) J adF.2.2.1 5 (by omega)
    have small := doubled_small_last_bound (columnSum e K 5)
      (columnSum f J 4) (DecimalDigits.carry (columnSum f J) 5)
      (by omega) facts.2.2.2 doubled
    omega
  constructor <;> omega

private theorem image_five
    (q : Nat → Nat) (L J : Nat) (f : Nat → Nat) (room : 5≤J)
    (columns : ∀ k, k<J → nextColumns q L k=columnSum f J k) :
    wordPrefix (nextColumns q L) 5=wordPrefix (columnSum f J) 5 := by
  change [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,
    nextColumns q L 3,nextColumns q L 4]=
    [columnSum f J 0,columnSum f J 1,columnSum f J 2,
     columnSum f J 3,columnSum f J 4]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
    columns 3 (by omega),columns 4 (by omega)]

private theorem image_four
    (q : Nat → Nat) (M L : Nat) (g : Nat → Nat) (room : 4≤L)
    (columns : ∀ k, k<L → nextColumns q M k=columnSum g L k) :
    wordPrefix (nextColumns q M) 4=wordPrefix (columnSum g L) 4 := by
  change [nextColumns q M 0,nextColumns q M 1,nextColumns q M 2,nextColumns q M 3]=
    [columnSum g L 0,columnSum g L 1,columnSum g L 2,columnSum g L 3]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
    columns 3 (by omega)]

theorem refine_supplied_upper_two_steps
    (t W : Nat) (d : Nat → Nat) (i : Fin 9)
    (e : Nat → Nat) (K : Nat) (f : Nat → Nat) (J : Nat)
    (selected : i.val∈[0,2,4])
    (history : SuppliedUpperTwoSteps t W d i e K f J) :
    FurtherOnSameUpperPair t W d i e K f J := by
  have wide := supplied_width_bound t W d i e K f J selected history
  have retained := history
  rcases history with ⟨_,_,_,_,_,_,_,_,previousF,_,_,_,_,memberF,_⟩
  obtain ⟨r,wordF⟩ := select_further_profile i selected (wordPrefix (columnSum f J) 5) memberF
  have positiveF := actual_width_four_positive ((t-1)-1) J f (by omega) previousF.1
  obtain ⟨g,L,canG,widthG,mapG⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns ((t-1)-1) J f positiveF previousF.1
  have boundG : nextWidth (columnSum g L) L≤L+1 := by
    unfold nextWidth
    split <;> omega
  have roomG : 5≤L := by omega
  have adG := canonical_admissible _ _ _ canG
  have imageG := image_five (columnSum g L) L J f (by omega) mapG
  have memberG := actual_mem_prefixPredecessors (columnSum g L) L 5 adG (by decide) roomG
  rw [imageG,wordF,saved_five_predecessors r] at memberG
  have wordG : wordPrefix (columnSum g L) 5=(furtherProfile r).first := by
    simpa only [List.mem_singleton] using memberG
  have heads := profile_heads r
  have headG := congrArg (fun xs : List Nat => xs.getD 0 0) wordG
  change columnSum g L 0=(furtherProfile r).first.getD 0 0 at headG
  have headGseven : columnSum g L 0=7 := headG.trans heads.1
  have modeG := NormalizationBridge.outer_small_no_overflow
    (columnSum g L) L adG (by omega)
  have sameL : L=J := by simpa [nextWidth,modeG] using widthG
  have previousG : PreviousColumnRow ((t-1)-1) J f g L 0 := ⟨canG,widthG,mapG,modeG⟩
  have positiveG := actual_width_four_positive (((t-1)-1)-1) L g (by omega) canG
  obtain ⟨h,M,canH,widthH,mapH⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (((t-1)-1)-1) L g positiveG canG
  have boundH : nextWidth (columnSum h M) M≤M+1 := by
    unfold nextWidth
    split <;> omega
  have roomH : 4≤M := by omega
  have adH := canonical_admissible _ _ _ canH
  have first4 := congrArg (fun xs : List Nat => xs.take 4) wordG
  change wordPrefix (columnSum g L) 4=(furtherProfile r).first.take 4 at first4
  have imageH := image_four (columnSum h M) M L g (by omega) mapH
  have memberH := actual_mem_prefixPredecessors (columnSum h M) M 4 adH (by decide) roomH
  rw [imageH,first4,new_four_predecessors r] at memberH
  have wordH : wordPrefix (columnSum h M) 4=(furtherProfile r).second := by
    simpa only [List.mem_singleton] using memberH
  have headH := congrArg (fun xs : List Nat => xs.getD 0 0) wordH
  change columnSum h M 0=(furtherProfile r).second.getD 0 0 at headH
  have headHthree : columnSum h M 0=3 := headH.trans heads.2
  have modeH := NormalizationBridge.outer_small_no_overflow
    (columnSum h M) M adH (by omega)
  have sameM : M=L := by simpa [nextWidth,modeH] using widthH
  have previousH : PreviousColumnRow (((t-1)-1)-1) L g h M 0 := ⟨canH,widthH,mapH,modeH⟩
  refine ⟨retained,wide.1,wide.2,r,g,L,h,M,wordF,previousG,adG,sameL,?_,
    wordG,previousH,adH,sameM,?_,?_,wordH⟩
  · omega
  · omega
  · omega

theorem upper_four_step_forget
    (t W : Nat) (d : Nat → Nat) (i : Fin 9)
    (history : UpperFourStepHistory t W d i) :
    UpperTwoStepHistory t W d i := by
  obtain ⟨e,K,f,J,whole⟩ := history
  exact ⟨e,K,f,J,whole.1⟩

theorem refine_upper_profile_history
    (t W : Nat) (d : Nat → Nat) (i : Fin 9)
    (history : i.val∈[0,2,4] ∧ UpperTwoStepHistory t W d i) :
    (i.val∈[0,2,4] ∧ UpperTwoStepHistory t W d i) ∧
      UpperFourStepHistory t W d i := by
  have retained := history
  obtain ⟨selected,e,K,f,J,fields⟩ := history
  exact ⟨retained,e,K,f,J,
    refine_supplied_upper_two_steps t W d i e K f J selected fields⟩

theorem actual_upper_four_step_history
    (t W : Nat) (d : Nat → Nat) (i : Fin 9)
    (room : 7≤W) (can : Canonical (orbit 196 t) d W)
    (wordEq : wordPrefix (columnSum d W) 6=(upperProfile i).input) :
    (i.val∈[0,2,4] ∧ UpperTwoStepHistory t W d i) ∧
      UpperFourStepHistory t W d i := by
  exact refine_upper_profile_history t W d i
    (actual_upper_profile_history t W d i room can wordEq)

#check furtherProfile
#check SuppliedUpperTwoSteps
#check FurtherOnSameUpperPair
#check UpperFourStepHistory
#print axioms refine_supplied_upper_two_steps
#print axioms upper_four_step_forget
#print axioms refine_upper_profile_history
#print axioms actual_upper_four_step_history
end P196.Actual196NongrowthAdjacency.HUpperFurtherHistory
