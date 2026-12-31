import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196TwoFourteenOuterDescent

/-! SOURCE_ONLY_UNCOMPILED.
A targeted obstruction for the a=b=1,c=0 source inside the reserved 14117
p=0 lane. Three original four-prefix equations give a finite actual descent.
No earlier accepted proof is rebuilt, and no claim is made about the other
fourteen fifth-prefix alternatives. -/
namespace P196.Actual196NongrowthAdjacency.TenThirteenFourteenThreeExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem row_ten_thirteen :
    prefixPredecessors [10,13,14,3]=[[5,6,17,1]] := by decide

private theorem row_five_six :
    prefixPredecessors [5,6,17,1]=[[2,13,8,0]] := by decide

private theorem row_two_thirteen :
    prefixPredecessors [2,13,8,0]=[] := by decide

private theorem nonsymmetric_room
    (t W a b c f : Nat) (d : Nat → Nat)
    (room : 4≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[a,b,c,f])
    (ends : a≠f) : 5≤W := by
  have ad := canonical_admissible _ _ _ can
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=a at first
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change columnSum d W 3=f at fourth
  by_cases equal : W=4
  · have mirror := ad.2.2.2.1 0 (by omega)
    rw [show W-1-0=3 by omega,first,fourth] at mirror
    exact False.elim (ends mirror)
  · omega

private theorem previous_four_member
    (t W : Nat) (d : Nat → Nat) (w : List Nat)
    (room : 5≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=w) :
    ∃ e K mode, PreviousColumnRow t W d e K mode ∧
      4≤K ∧ wordPrefix (columnSum e K) 4∈prefixPredecessors w := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,canE,width,columns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  have previous : PreviousColumnRow t W d e K
      (DecimalDigits.carry (columnSum e K) K) :=
    ⟨canE,width,columns,rfl⟩
  have sourceRoom : 4≤K := by
    unfold nextWidth at width
    split at width <;> omega
  have ad := canonical_admissible _ _ _ canE
  have member := actual_mem_prefixPredecessors (columnSum e K) K 4 ad
    (by decide) sourceRoom
  have image : wordPrefix (nextColumns (columnSum e K) K) 4 =
      wordPrefix (columnSum d W) 4 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3]=
      [columnSum d W 0,columnSum d W 1,columnSum d W 2,columnSum d W 3]
    rw [columns 0 (by omega),columns 1 (by omega),
      columns 2 (by omega),columns 3 (by omega)]
  rw [image,word] at member
  exact ⟨e,K,DecimalDigits.carry (columnSum e K) K,previous,sourceRoom,member⟩

theorem actual_two_thirteen_eight_zero_impossible
    (t W : Nat) (d : Nat → Nat)
    (room : 4≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[2,13,8,0]) : False := by
  have wide := nonsymmetric_room t W 2 13 8 0 d room can word (by decide)
  obtain ⟨_e,_K,_mode,_previous,_sourceRoom,member⟩ :=
    previous_four_member t W d [2,13,8,0] wide can word
  rw [row_two_thirteen] at member
  simp at member

#print axioms actual_two_thirteen_eight_zero_impossible

theorem actual_five_six_seventeen_one_impossible
    (t W : Nat) (d : Nat → Nat)
    (room : 4≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[5,6,17,1]) : False := by
  have wide := nonsymmetric_room t W 5 6 17 1 d room can word (by decide)
  obtain ⟨e,K,_mode,previous,sourceRoom,member⟩ :=
    previous_four_member t W d [5,6,17,1] wide can word
  rw [row_five_six] at member
  have source := List.mem_singleton.mp member
  exact actual_two_thirteen_eight_zero_impossible (t-1) K e sourceRoom previous.1 source

#print axioms actual_five_six_seventeen_one_impossible

theorem actual_ten_thirteen_fourteen_three_impossible
    (t W : Nat) (d : Nat → Nat)
    (room : 4≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[10,13,14,3]) : False := by
  have wide := nonsymmetric_room t W 10 13 14 3 d room can word (by decide)
  obtain ⟨e,K,_mode,previous,sourceRoom,member⟩ :=
    previous_four_member t W d [10,13,14,3] wide can word
  rw [row_ten_thirteen] at member
  have source := List.mem_singleton.mp member
  exact actual_five_six_seventeen_one_impossible (t-1) K e sourceRoom previous.1 source

#print axioms actual_ten_thirteen_fourteen_three_impossible
end P196.Actual196NongrowthAdjacency.TenThirteenFourteenThreeExclusion
