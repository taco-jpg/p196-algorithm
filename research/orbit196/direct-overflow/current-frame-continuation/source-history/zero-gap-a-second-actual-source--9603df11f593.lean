import Lean
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.ActualPrefixFromTwo
import P196.Direct196Overflow.COneAOneG17ParentFinite
import P196.Direct196Overflow.BNineSixteenTwelveFourCap

/-!
SOURCE_ONLY_UNCOMPILED.
The actual G17 head has a growing SAME predecessor in exactly seven
retained heads. Four additional SAME predecessors discharge the finite
certificate, and the separately accepted D-cap removes precisely one
of its eight alternatives. Width14 and clock21 are derived, including
the small-width exception via the original first_steps theorem.
-/
namespace Direct196Overflow.COneAOneG17ParentActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG17ParentFinite
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG17Original[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def SevenParentHeads : List (List Nat) :=
  [[9,16,12,4,3,4,7],
   [9,16,12,4,3,4,16],
   [9,16,12,4,3,13,7],
   [9,16,12,4,3,13,16],
   [9,16,12,4,12,4,7],
   [9,16,12,13,12,4,7],
   [9,16,12,13,12,13,16]]

private theorem actual_room_clock
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[10,6,10,7,7,7,11]) :
    14≤n ∧ 21≤t := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canU
  have three : 3≤n := by omega
  have lowerWidth : t+11≤4*n := by omega
  have upperWidth : 2*n≤t+7 := by omega
  have ad := canonical_admissible _ _ _ can
  have h0 : columnSum d n 0=10 :=
    congrArg (fun w : List Nat => w.getD 0 0) head
  have h1 : columnSum d n 1=6 :=
    congrArg (fun w : List Nat => w.getD 1 0) head
  have h2 : columnSum d n 2=10 :=
    congrArg (fun w : List Nat => w.getD 2 0) head
  have h3 : columnSum d n 3=7 :=
    congrArg (fun w : List Nat => w.getD 3 0) head
  have h4 : columnSum d n 4=7 :=
    congrArg (fun w : List Nat => w.getD 4 0) head
  have h5 : columnSum d n 5=7 :=
    congrArg (fun w : List Nat => w.getD 5 0) head
  have h6 : columnSum d n 6=11 :=
    congrArg (fun w : List Nat => w.getD 6 0) head
  have room : 14≤n := by
    by_cases large : 14≤n
    · exact large
    have small : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
    rcases small with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
    · have middle := h1
      rw [hn] at middle
      change d 1+d 1=6 at middle
      have digitZero : d 0≤9 := can.2.1 0 (by omega)
      have valueEq : value d 3=orbit 196 t := by
        simpa only [hn] using can.2.2.2
      change ((0+d 0*1)+d 1*10)+d 2*100=orbit 196 t at valueEq
      have early : t=0 ∨ t=1 := by omega
      rcases early with atZero | atOne
      · rw [atZero] at valueEq
        change ((0+d 0*1)+d 1*10)+d 2*100=196 at valueEq
        omega
      · rw [atOne,Lychrel196.first_steps.1] at valueEq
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
  exact ⟨room,by omega⟩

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
    reuseG17Original[prefix_congr] (nextColumns (columnSum e K) K)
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
  rw [reuseG17Original[take_prefix] (columnSum e K) 7 3 (by decide)]
  exact invariant.2

theorem actual_g17_seven_parents
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[10,6,10,7,7,7,11]) :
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
      wordPrefix (columnSum a A) 7 ∈ SevenParentHeads ∧
      carry (columnSum a A) A=1 ∧ A+1=n := by
  obtain ⟨room,clock⟩ := actual_room_clock t n d can head
  obtain ⟨a,A,canA,nextA,mapA,upperA,memberA⟩ :=
    previous_filtered t n d (by omega) (by omega) can
  rw [head] at memberA
  obtain ⟨b,B,canB,nextB,mapB,upperB,memberB⟩ :=
    previous_filtered (t-1) A a (by omega) (by omega) canA
  rw [show (t-1)-1=t-2 by omega] at canB
  obtain ⟨c,C,canC,nextC,mapC,upperC,memberC⟩ :=
    previous_filtered (t-2) B b (by omega) (by omega) canB
  rw [show (t-2)-1=t-3 by omega] at canC
  obtain ⟨e,E,canE,nextE,mapE,upperE,memberE⟩ :=
    previous_filtered (t-3) C c (by omega) (by omega) canC
  rw [show (t-3)-1=t-4 by omega] at canE
  obtain ⟨f,F,canF,nextF,mapF,upperF,memberF⟩ :=
    previous_filtered (t-4) E e (by omega) (by omega) canE
  rw [show (t-4)-1=t-5 by omega] at canF
  have eight := eight_of_four_back
    (wordPrefix (columnSum a A) 7) (wordPrefix (columnSum b B) 7)
    (wordPrefix (columnSum c C) 7) (wordPrefix (columnSum e E) 7)
    (wordPrefix (columnSum f F) 7) memberA memberB memberC memberE memberF
  have live : wordPrefix (columnSum a A) 7 ∈ SevenParentHeads := by
    have alternatives := eight
    simp only [EightParentHeads,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at alternatives
    rcases alternatives with choice | choice | choice | choice | choice | excluded | choice | choice
    · simp [SevenParentHeads,choice]
    · simp [SevenParentHeads,choice]
    · simp [SevenParentHeads,choice]
    · simp [SevenParentHeads,choice]
    · simp [SevenParentHeads,choice]
    · exact False.elim
        (Direct196Overflow.BNineSixteenTwelveFourCap.actual_nine_sixteen_twelve_four_impossible
          (t-1) A a canA excluded)
    · simp [SevenParentHeads,choice]
    · simp [SevenParentHeads,choice]
  have firstA : columnSum a A 0=9 := by
    have alternatives := live
    simp only [SevenParentHeads,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at alternatives
    rcases alternatives with choice | choice | choice | choice | choice | choice | choice
    all_goals exact congrArg (fun w : List Nat => w.getD 0 0) choice
  have adA := canonical_admissible _ _ _ canA
  have endBit := carry_bounded (columnSum a A) A adA.2.2.1 A (by omega)
  have oneA : carry (columnSum a A) A=1 := by
    by_cases zeroA : carry (columnSum a A) A=0
    · have emitted0 := folded_emission_no_overflow (columnSum a A) A 0
        (by omega) adA.2.2.2.1 zeroA
      have current0 : columnSum d n 0=10 :=
        congrArg (fun w : List Nat => w.getD 0 0) head
      rw [mapA 0 (by omega),current0,firstA] at emitted0
      change 10=9+(9+carry (columnSum a A) (A-1))%10 at emitted0
      have farBit := carry_bounded (columnSum a A) A adA.2.2.1 (A-1) (by omega)
      have farCases : carry (columnSum a A) (A-1)=0 ∨
          carry (columnSum a A) (A-1)=1 := by omega
      rcases farCases with far | far <;> rw [far] at emitted0 <;> omega
    · omega
  have exactA : A+1=n := by
    simpa only [nextWidth,oneA,show ¬(1:Nat)=0 by decide,if_false] using nextA
  exact ⟨room,clock,a,A,b,B,c,C,e,E,f,F,
    canA,canB,canC,canE,canF,nextA,nextB,nextC,nextE,nextF,
    mapA,mapB,mapC,mapE,mapF,live,oneA,exactA⟩

#print axioms SevenParentHeads
#print axioms actual_g17_seven_parents
end Direct196Overflow.COneAOneG17ParentActual
