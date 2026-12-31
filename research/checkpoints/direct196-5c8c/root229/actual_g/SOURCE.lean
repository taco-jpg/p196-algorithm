import Lean
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.ActualPrefixFromTwo
import P196.Direct196Overflow.COneAOneLiveParentFinite

/-!
SOURCE_ONLY_UNCOMPILED.
Actual-history reduction for the still-live C1a1 growing parent.
The complete saved31-parent list is reduced to three heads using
three further SAME actual predecessors and the accepted clock-two
forward invariant. All five canonical rows, widths and full maps
remain in the conclusion. No strict return or whole cap exclusion
is asserted.
-/
namespace Direct196Overflow.COneAOneLiveParentActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneLiveParentFinite
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseLiveParentOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem room_of_head (n : Nat) (q : Nat → Nat)
    (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=[10,15,1,16,16,7,11]) : 14≤n := by
  by_cases large : 14≤n
  · exact large
  have h0 : q 0=10 := congrArg (fun w : List Nat => w.getD 0 0) head
  have h1 : q 1=15 := congrArg (fun w : List Nat => w.getD 1 0) head
  have h2 : q 2=1 := congrArg (fun w : List Nat => w.getD 2 0) head
  have h3 : q 3=16 := congrArg (fun w : List Nat => w.getD 3 0) head
  have h4 : q 4=16 := congrArg (fun w : List Nat => w.getD 4 0) head
  have h5 : q 5=7 := congrArg (fun w : List Nat => w.getD 5 0) head
  have h6 : q 6=11 := congrArg (fun w : List Nat => w.getD 6 0) head
  have small : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
  rcases small with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=2 by omega,h0,h2] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=3 by omega,h0,h3] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=4 by omega,h0,h4] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=5 by omega,h0,h5] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=6 by omega,h0,h6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 1 (by omega)
    rw [show n-1-1=6 by omega,h1,h6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 2 (by omega)
    rw [show n-1-2=6 by omega,h2,h6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 3 (by omega)
    rw [show n-1-3=6 by omega,h3,h6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 4 (by omega)
    rw [show n-1-4=6 by omega,h4,h6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 5 (by omega)
    rw [show n-1-5=6 by omega,h5,h6] at symmetric
    omega
  · have center := ad.2.2.2.2 6 (by omega) (by omega)
    rw [h6] at center
    omega

private theorem previous_filtered
    (t n : Nat) (d : Nat → Nat)
    (clock : 3≤t) (room : 8≤n)
    (can : Canonical (orbit 196 t) d n) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=n ∧
      (∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
      n≤K+1 ∧
      wordPrefix (columnSum e K) 7 ∈
        filteredPredecessors (wordPrefix (columnSum d n) 7) := by
  obtain ⟨e,K,canE,next,maps⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns
      t n d (by omega) can
  have adE := canonical_admissible _ _ _ canE
  have upper : n≤K+1 := by
    rw [←next]
    unfold nextWidth
    split <;> omega
  have original := actual_mem_prefixPredecessors (columnSum e K) K 7
    adE (by decide) (by omega)
  have projected :=
    reuseLiveParentOriginal[prefix_congr] (nextColumns (columnSum e K) K)
      (columnSum d n) n 7 (by omega) maps
  rw [projected] at original
  have raw := fastPrefixPredecessors_mem_iff.mpr original
  have invariant :=
    Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
      (t-1) K e canE (by omega)
  refine ⟨e,K,canE,next,maps,upper,?_⟩
  apply List.mem_filter.mpr
  refine ⟨raw,?_⟩
  change Agent124.Forward.Mem Agent124.FwdW3.fset
    ((wordPrefix (columnSum e K) 7).take 3)
  rw [reuseLiveParentOriginal[take_prefix] (columnSum e K) 7 3 (by decide)]
  exact invariant.2

/-- Every actual row with the stated G head has one SAME nongrowing
predecessor H, then one of exactly three SAME growing predecessors.
Three further actual ancestors are retained as the finite-filter witnesses.
No width or clock hypothesis is added to the caller. -/
theorem actual_ten_fifteen_one_live_parents
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[10,15,1,16,16,7,11]) :
    14≤n ∧ 21≤t ∧
    ∃ a A b B c C e E f F,
      Canonical (orbit 196 (t-1)) a A ∧
      Canonical (orbit 196 (t-2)) b B ∧
      Canonical (orbit 196 (t-3)) c C ∧
      Canonical (orbit 196 (t-4)) e E ∧
      Canonical (orbit 196 (t-5)) f F ∧
      nextWidth (columnSum a A) A=n ∧
      nextWidth (columnSum b B) B=A ∧
      nextWidth (columnSum c C) C=B ∧
      nextWidth (columnSum e E) E=C ∧
      nextWidth (columnSum f F) F=E ∧
      (∀ i,i<n → nextColumns (columnSum a A) A i=columnSum d n i) ∧
      (∀ i,i<A → nextColumns (columnSum b B) B i=columnSum a A i) ∧
      (∀ i,i<B → nextColumns (columnSum c C) C i=columnSum b B i) ∧
      (∀ i,i<C → nextColumns (columnSum e E) E i=columnSum c C i) ∧
      (∀ i,i<E → nextColumns (columnSum f F) F i=columnSum e E i) ∧
      wordPrefix (columnSum a A) 7=[5,7,10,17,17,13,5] ∧
      wordPrefix (columnSum b B) 7 ∈ LiveParentHeads ∧
      carry (columnSum a A) A=0 ∧ A=n ∧
      carry (columnSum b B) B=1 ∧ B+1=A ∧
      carry (columnSum a A) 7=0 ∧ carry (columnSum a A) (A-7)=0 := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canU
  have three : 3≤n := by omega
  have adG := canonical_admissible _ _ _ can
  have room := room_of_head n (columnSum d n) three adG head
  have clock : 21≤t := by omega
  obtain ⟨a,A,canA,nextA,mapA,upperA,memberA⟩ :=
    previous_filtered t n d (by omega) (by omega) can
  rw [head] at memberA
  have rawA := (List.mem_filter.mp memberA).1
  have headA := raw_growing_parent (wordPrefix (columnSum a A) 7) rawA
  obtain ⟨b,B,canB,nextB,mapB,upperB,memberB⟩ :=
    previous_filtered (t-1) A a (by omega) (by omega) canA
  rw [show (t-1)-1=t-2 by omega] at canB
  rw [headA] at memberB
  obtain ⟨c,C,canC,nextC,mapC,upperC,memberC⟩ :=
    previous_filtered (t-2) B b (by omega) (by omega) canB
  rw [show (t-2)-1=t-3 by omega] at canC
  obtain ⟨e,E,canE,nextE,mapE,upperE,memberE⟩ :=
    previous_filtered (t-3) C c (by omega) (by omega) canC
  rw [show (t-3)-1=t-4 by omega] at canE
  obtain ⟨f,F,canF,nextF,mapF,upperF,memberF⟩ :=
    previous_filtered (t-4) E e (by omega) (by omega) canE
  rw [show (t-4)-1=t-5 by omega] at canF
  have live := live_of_three_back
    (wordPrefix (columnSum b B) 7) (wordPrefix (columnSum c C) 7)
    (wordPrefix (columnSum e E) 7) (wordPrefix (columnSum f F) 7)
    memberB memberC memberE memberF
  have firstA : columnSum a A 0=5 :=
    congrArg (fun w : List Nat => w.getD 0 0) headA
  have zeroA := outer_small_no_overflow (columnSum a A) A
    (canonical_admissible _ _ _ canA) (by omega)
  have exactA : A=n := by simpa only [nextWidth,zeroA,if_true] using nextA
  have a1 : columnSum a A 1=7 := congrArg (fun w : List Nat => w.getD 1 0) headA
  have a2 : columnSum a A 2=10 := congrArg (fun w : List Nat => w.getD 2 0) headA
  have a3 : columnSum a A 3=17 := congrArg (fun w : List Nat => w.getD 3 0) headA
  have a4 : columnSum a A 4=17 := congrArg (fun w : List Nat => w.getD 4 0) headA
  have a5 : columnSum a A 5=13 := congrArg (fun w : List Nat => w.getD 5 0) headA
  have a6 : columnSum a A 6=5 := congrArg (fun w : List Nat => w.getD 6 0) headA
  have low6A : carry (columnSum a A) 6=1 := by
    simp only [DecimalDigits.carry,firstA,a1,a2,a3,a4,a5]
  have low7A : carry (columnSum a A) 7=0 := by
    change (columnSum a A 6+carry (columnSum a A) 6)/10=0
    rw [a6,low6A]
  have adA := canonical_admissible _ _ _ canA
  have g6 : columnSum d n 6=11 := congrArg (fun w : List Nat => w.getD 6 0) head
  have emitted := folded_emission_no_overflow (columnSum a A) A 6
    (by omega) adA.2.2.2.1 zeroA
  rw [mapA 6 (by omega),a6,low6A,g6] at emitted
  have bitA := carry_bounded (columnSum a A) A adA.2.2.1 (A-7) (by omega)
  have far7A : carry (columnSum a A) (A-7)=0 := by
    have sameIndex : A-1-6=A-7 := by omega
    rw [sameIndex] at emitted
    omega
  have firstB : columnSum b B 0=14 := by
    have alternatives := live
    simp only [LiveParentHeads,List.mem_cons,List.mem_singleton] at alternatives
    rcases alternatives with choice | choice | choice
    all_goals exact congrArg (fun w : List Nat => w.getD 0 0) choice
  have oneB := OverflowNormalizationNine.outer_large_overflow (columnSum b B) B
    (canonical_admissible _ _ _ canB) (by omega)
  have exactB : B+1=A := by
    simpa only [nextWidth,oneB,show ¬(1:Nat)=0 by decide,if_false] using nextB
  exact ⟨room,clock,a,A,b,B,c,C,e,E,f,F,
    canA,canB,canC,canE,canF,nextA,nextB,nextC,nextE,nextF,
    mapA,mapB,mapC,mapE,mapF,headA,live,zeroA,exactA,oneB,exactB,low7A,far7A⟩

#print axioms actual_ten_fifteen_one_live_parents
end Direct196Overflow.COneAOneLiveParentActual
