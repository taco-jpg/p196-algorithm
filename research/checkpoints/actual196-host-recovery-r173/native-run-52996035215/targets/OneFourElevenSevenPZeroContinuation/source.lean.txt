import P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory
import P196.Actual196NongrowthAdjacency.TenThirteenFourteenThreeExclusion

/-! SOURCE_ONLY_UNCOMPILED.
Three further actual predecessors of the SAME p=0 row [5,1,18,14,3].
The complete supplied row, its low/high carry vectors, and its width corner
remain attached. The two p=1 branches are outside this conditional result.
Exactly two of the sixteen growing fifth-prefix alternatives are excluded. -/
namespace P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory
open P196.Actual196NongrowthAdjacency.TenThirteenFourteenThreeExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def growingSourceWords : List (List Nat) :=
  [[10,4,5,3,2],[10,4,5,3,11],[10,4,5,12,2],[10,4,5,12,11],[10,4,14,3,2],[10,4,14,3,11],[10,4,14,12,2],[10,4,14,12,11],[10,13,5,3,2],[10,13,5,3,11],[10,13,5,12,2],[10,13,5,12,11],[10,13,14,3,2],[10,13,14,3,11],[10,13,14,12,2],[10,13,14,12,11]]

def retainedGrowingWords : List (List Nat) :=
  [[10,4,5,3,2],[10,4,5,3,11],[10,4,5,12,2],[10,4,5,12,11],[10,4,14,3,2],[10,4,14,3,11],[10,4,14,12,2],[10,4,14,12,11],[10,13,5,3,2],[10,13,5,3,11],[10,13,5,12,2],[10,13,5,12,11],[10,13,14,12,2],[10,13,14,12,11]]

def PZeroSourceHistory (t W : Nat) (d : Nat → Nat) (z : Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 5=[5,1,18,14,3] ∧ z<2 ∧ 10≤W ∧
  LowFive (columnSum d W)=[0,0,0,1,1,0] ∧
  HighFive (columnSum d W) W=[0,0,1,1,0,z] ∧ (W=10 → z=0) ∧
  ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
    wordPrefix (columnSum e K) 5=[2,10,18,16,11] ∧
  ∃ f L, PreviousColumnRow (t-1) K e f L 0 ∧ L=K ∧
    wordPrefix (columnSum f L) 5=[1,5,9,8,5] ∧
  ∃ g M, PreviousColumnRow ((t-1)-1) L f g M 1 ∧ M+1=L ∧ 9≤M ∧
    Canonical (orbit 196 (t-3)) g M ∧ 4≤t ∧
    wordPrefix (columnSum g M) 5∈retainedGrowingWords

def AttachedPZeroHistory
    (t K : Nat) (e h : Nat → Nat) (J mode z : Nat) : Prop :=
  EarlierIncomingHistory t K e h J mode 0 z ∧
  PZeroSourceHistory (t-1) J h z

private theorem row_five_one :
    prefixPredecessors [5,1,18,14,3]=[[2,10,18,16,11]] := by decide

private theorem row_two_ten :
    prefixPredecessors [2,10,18,16,11]=[[1,5,9,8,5]] := by decide

private theorem row_one_five :
    prefixPredecessors [1,5,9,8,5]=growingSourceWords := by decide

private theorem growing_head (q : Nat → Nat)
    (member : wordPrefix q 5∈growingSourceWords) : q 0=10 := by
  simp only [growingSourceWords,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h0
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h1
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h2
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h3
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h4
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h5
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h6
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h7
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h8
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h9
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h10
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h11
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h12
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h13
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h14
    change q 0=10 at first
    exact first
  · have first := congrArg (fun xs : List Nat => xs.getD 0 0) h15
    change q 0=10 at first
    exact first

private theorem retained_or_dead (w : List Nat)
    (member : w∈growingSourceWords) :
    w∈retainedGrowingWords ∨ w.take 4=[10,13,14,3] := by
  simp only [growingSourceWords,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  all_goals subst w
  all_goals decide

private theorem previous_five_member
    (t W : Nat) (d : Nat → Nat) (w : List Nat)
    (room : 6≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=w) :
    ∃ e K, PreviousColumnRow t W d e K
      (DecimalDigits.carry (columnSum e K) K) ∧
      5≤K ∧ wordPrefix (columnSum e K) 5∈prefixPredecessors w := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,canE,width,columns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  have previous : PreviousColumnRow t W d e K
      (DecimalDigits.carry (columnSum e K) K) :=
    ⟨canE,width,columns,rfl⟩
  have sourceRoom : 5≤K := by
    unfold nextWidth at width
    split at width <;> omega
  have ad := canonical_admissible _ _ _ canE
  have member := actual_mem_prefixPredecessors (columnSum e K) K 5 ad
    (by decide) sourceRoom
  have image : wordPrefix (nextColumns (columnSum e K) K) 5 =
      wordPrefix (columnSum d W) 5 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4]=
      [columnSum d W 0,columnSum d W 1,columnSum d W 2,columnSum d W 3,
      columnSum d W 4]
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega)]
  rw [image,word] at member
  exact ⟨e,K,previous,sourceRoom,member⟩

private theorem previous_width_zero
    (t W : Nat) (d e : Nat → Nat) (K : Nat)
    (previous : PreviousColumnRow t W d e K
      (DecimalDigits.carry (columnSum e K) K))
    (zero : DecimalDigits.carry (columnSum e K) K=0) : K=W := by
  have width := previous.2.1
  unfold nextWidth at width
  simp only [zero,ite_true] at width
  exact width

theorem actual_pzero_source_continuation
    (t W : Nat) (d : Nat → Nat) (z : Nat)
    (room : 10≤W) (hz : z<2) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[5,1,18,14,3])
    (low : LowFive (columnSum d W)=[0,0,0,1,1,0])
    (high : HighFive (columnSum d W) W=[0,0,1,1,0,z])
    (corner : W=10 → z=0) : PZeroSourceHistory t W d z := by
  obtain ⟨e,K,stepE,_roomE,memberE⟩ :=
    previous_five_member t W d [5,1,18,14,3] (by omega) can word
  rw [row_five_one] at memberE
  have wordE := List.mem_singleton.mp memberE
  have headE := congrArg (fun xs : List Nat => xs.getD 0 0) wordE
  change columnSum e K 0=2 at headE
  have adE := canonical_admissible _ _ _ stepE.1
  have zeroE := outer_small_no_overflow (columnSum e K) K adE (by omega)
  have widthE := previous_width_zero t W d e K stepE zeroE
  have stepEZero : PreviousColumnRow t W d e K 0 := by
    simpa only [zeroE] using stepE
  obtain ⟨f,L,stepF,_roomF,memberF⟩ :=
    previous_five_member (t-1) K e [2,10,18,16,11] (by omega) stepE.1 wordE
  rw [row_two_ten] at memberF
  have wordF := List.mem_singleton.mp memberF
  have headF := congrArg (fun xs : List Nat => xs.getD 0 0) wordF
  change columnSum f L 0=1 at headF
  have adF := canonical_admissible _ _ _ stepF.1
  have zeroF := outer_small_no_overflow (columnSum f L) L adF (by omega)
  have widthF := previous_width_zero (t-1) K e f L stepF zeroF
  have stepFZero : PreviousColumnRow (t-1) K e f L 0 := by
    simpa only [zeroF] using stepF
  obtain ⟨g,M,stepG,_roomG,memberG⟩ :=
    previous_five_member ((t-1)-1) L f [1,5,9,8,5] (by omega) stepF.1 wordF
  rw [row_one_five] at memberG
  have headG := growing_head (columnSum g M) memberG
  have adG := canonical_admissible _ _ _ stepG.1
  have oneG := OverflowNormalizationNine.outer_large_overflow
    (columnSum g M) M adG (by omega)
  have stepGOne : PreviousColumnRow ((t-1)-1) L f g M 1 := by
    simpa only [oneG] using stepG
  have widthG : M+1=L := by
    have width := stepG.2.1
    unfold nextWidth at width
    simpa only [oneG,Nat.one_ne_zero,ite_false] using width
  have roomG : 9≤M := by omega
  have retained : wordPrefix (columnSum g M) 5∈retainedGrowingWords := by
    rcases retained_or_dead (wordPrefix (columnSum g M) 5) memberG with live | dead
    · exact live
    · change wordPrefix (columnSum g M) 4=[10,13,14,3] at dead
      exact False.elim (actual_ten_thirteen_fourteen_three_impossible
        (((t-1)-1)-1) M g (by omega) stepG.1 dead)
  have clock : ((t-1)-1)-1=t-3 := by omega
  have canG : Canonical (orbit 196 (t-3)) g M := by
    rw [←clock]
    exact stepG.1
  have positiveG := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    (t-3) M g (by omega) canG
  have age : 4≤t := by omega
  exact ⟨can,word,hz,room,low,high,corner,e,K,stepEZero,widthE,wordE,
    f,L,stepFZero,widthF,wordF,g,M,stepGOne,widthG,roomG,canG,age,retained⟩

#print axioms actual_pzero_source_continuation

theorem supplied_pzero_earlier_continuation
    (t K : Nat) (e h : Nat → Nat) (J mode z : Nat)
    (hz : z<2) (history : EarlierIncomingHistory t K e h J mode 0 z) :
    AttachedPZeroHistory t K e h J mode z := by
  refine ⟨history,?_⟩
  rcases history.2.2.2.2 with first | second | third
  · obtain ⟨_p,word,low,high,room,corner⟩ := first
    exact actual_pzero_source_continuation (t-1) J h z room hz
      history.1.1 word low high corner
  · have bad := second.1
    omega
  · have bad := third.1
    omega

#print axioms supplied_pzero_earlier_continuation

theorem attached_pzero_forgets
    (t K : Nat) (e h : Nat → Nat) (J mode z : Nat)
    (history : AttachedPZeroHistory t K e h J mode z) :
    EarlierIncomingHistory t K e h J mode 0 z := by
  exact history.1

#print axioms attached_pzero_forgets
end P196.Actual196NongrowthAdjacency.OneFourElevenSevenPZeroContinuation
