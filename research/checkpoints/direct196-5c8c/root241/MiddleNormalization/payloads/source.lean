import P196.Direct196Overflow.COneAOneG47FirstLiveEighth

/-! SOURCE_ONLY_UNCOMPILED. The complete existing K/L/M raw rows
select one SAME actual M/N history. No earlier N record is assumed;
that ancestry remains OPEN. No new inverse or pruning calculation. -/
namespace Direct196Overflow.COneAOneG42MiddleKHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG42MiddleFactory[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneG47FirstLiveEighth
  let space := `Direct196Overflow.COneAOneG47FirstLiveEighth
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG42MiddleOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

set_option maxHeartbeats 0 in
private theorem raw_rows_checked :
    fastPrefixPredecessors [7,1,4,9,2,1,18] =
      [[3,10,11,14,0,10,18]] ∧
    fastPrefixPredecessors [3,10,11,14,0,10,18] =
      [[1,15,5,7,0,5,9],[12,7,4,9,10,18,18],[12,16,4,9,10,18,18]] ∧
    fastPrefixPredecessors [12,7,4,9,10,18,18] =
      [[6,3,12,4,5,9,9]] ∧
    fastPrefixPredecessors [12,16,4,9,10,18,18] = [] := by
  decide +kernel

private theorem room_of_head
    (n : Nat) (q : Nat → Nat) (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=[7,1,4,9,2,1,18]) : 10≤n := by
  by_cases large : 10≤n
  · exact large
  have q0 : q 0=7 := congrArg (fun w : List Nat => w.getD 0 0) head
  have q1 : q 1=1 := congrArg (fun w : List Nat => w.getD 1 0) head
  have q2 : q 2=4 := congrArg (fun w : List Nat => w.getD 2 0) head
  have q3 : q 3=9 := congrArg (fun w : List Nat => w.getD 3 0) head
  have q4 : q 4=2 := congrArg (fun w : List Nat => w.getD 4 0) head
  have q5 : q 5=1 := congrArg (fun w : List Nat => w.getD 5 0) head
  have q6 : q 6=18 := congrArg (fun w : List Nat => w.getD 6 0) head
  have small : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases small with hn | hn | hn | hn | hn | hn | hn
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=2 by omega,q0,q2] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=3 by omega,q0,q3] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=4 by omega,q0,q4] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=5 by omega,q0,q5] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=6 by omega,q0,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 1 (by omega)
    rw [show n-1-1=6 by omega,q1,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 2 (by omega)
    rw [show n-1-2=6 by omega,q2,q6] at symmetric
    omega


theorem actual_middle_k_ancestors
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,2,1,18]) :
    10≤n ∧ 13≤t ∧
    ∃ (l m v : Nat → Nat) (L M V : Nat),
      Canonical (orbit 196 (t-1)) l L ∧
      Canonical (orbit 196 (t-2)) m M ∧
      Canonical (orbit 196 (t-3)) v V ∧
      nextWidth (columnSum l L) L=n ∧
      nextWidth (columnSum m M) M=L ∧
      nextWidth (columnSum v V) V=M ∧
      (∀ i,i<n → nextColumns (columnSum l L) L i=columnSum d n i) ∧
      (∀ i,i<L → nextColumns (columnSum m M) M i=columnSum l L i) ∧
      (∀ i,i<M → nextColumns (columnSum v V) V i=columnSum m M i) ∧
      L=n ∧ M+1=L ∧ V=M ∧
      wordPrefix (columnSum l L) 7=[3,10,11,14,0,10,18] ∧
      wordPrefix (columnSum m M) 7=[12,7,4,9,10,18,18] ∧
      wordPrefix (columnSum v V) 7=[6,3,12,4,5,9,9] ∧
      carry (columnSum l L) L=0 ∧
      carry (columnSum m M) M=1 ∧
      carry (columnSum v V) V=0 := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canU
  have three : 3≤n := by omega
  have adD := canonical_admissible _ _ _ can
  have room : 10≤n := room_of_head n (columnSum d n) three adD head
  have clock : 13≤t := by omega
  obtain ⟨l,L,canL,nextL,mapL,upperL,memberL⟩ :=
    reuseG42MiddleFactory[previous_raw] t n d (by omega) (by omega) can
  obtain ⟨m,M,canM,nextM,mapM,upperM,memberM⟩ :=
    reuseG42MiddleFactory[previous_raw] (t-1) L l (by omega) (by omega) canL
  rw [show t-1-1=t-2 by omega] at canM
  obtain ⟨v,V,canV,nextV,mapV,upperV,memberV⟩ :=
    reuseG42MiddleFactory[previous_raw] (t-2) M m (by omega) (by omega) canM
  rw [show t-2-1=t-3 by omega] at canV
  rw [head,raw_rows_checked.1] at memberL
  have headL : wordPrefix (columnSum l L) 7=[3,10,11,14,0,10,18] := by
    simpa only [List.mem_singleton] using memberL
  rw [headL,raw_rows_checked.2.1] at memberM
  have choicesM :
      wordPrefix (columnSum m M) 7=[1,15,5,7,0,5,9] ∨
      wordPrefix (columnSum m M) 7=[12,7,4,9,10,18,18] ∨
      wordPrefix (columnSum m M) 7=[12,16,4,9,10,18,18] := by
    simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using memberM
  rcases choicesM with bad | headM | empty
  · have shortM := congrArg (fun w : List Nat => w.take 3) bad
    change (wordPrefix (columnSum m M) 7).take 3 = [1,15,5] at shortM
    rw [reuseG42MiddleOriginal[take_prefix] (columnSum m M) 7 3 (by decide)] at shortM
    have invariant :=
      (Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
        (t-2) M m canM (by omega)).2
    rw [shortM] at invariant
    exact False.elim (reuseG42MiddleFactory[one_fifteen_five_absent] invariant)
  · rw [headM,raw_rows_checked.2.2.1] at memberV
    have headV : wordPrefix (columnSum v V) 7=[6,3,12,4,5,9,9] := by
      simpa only [List.mem_singleton] using memberV
    have l0 : columnSum l L 0=3 :=
      congrArg (fun w : List Nat => w.getD 0 0) headL
    have m0 : columnSum m M 0=12 :=
      congrArg (fun w : List Nat => w.getD 0 0) headM
    have v0 : columnSum v V 0=6 :=
      congrArg (fun w : List Nat => w.getD 0 0) headV
    have adL := canonical_admissible _ _ _ canL
    have adM := canonical_admissible _ _ _ canM
    have adV := canonical_admissible _ _ _ canV
    have zeroL := outer_small_no_overflow (columnSum l L) L adL (by omega)
    have oneM := OverflowNormalizationNine.outer_large_overflow
      (columnSum m M) M adM (by omega)
    have zeroV := outer_small_no_overflow (columnSum v V) V adV (by omega)
    have exactL : L=n := by simpa only [nextWidth,zeroL,if_true] using nextL
    have exactM : M+1=L := by
      simpa only [nextWidth,oneM,show ¬(1:Nat)=0 by decide,if_false] using nextM
    have exactV : V=M := by simpa only [nextWidth,zeroV,if_true] using nextV
    exact ⟨room,clock,l,m,v,L,M,V,canL,canM,canV,nextL,nextM,nextV,
      mapL,mapM,mapV,exactL,exactM,exactV,headL,headM,headV,zeroL,oneM,zeroV⟩
  · rw [empty,raw_rows_checked.2.2.2] at memberV
    have impossible : False := by
      simpa only [List.not_mem_nil] using memberV
    exact False.elim impossible

#print axioms actual_middle_k_ancestors
end Direct196Overflow.COneAOneG42MiddleKHistory
