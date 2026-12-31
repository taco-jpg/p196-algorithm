import Lean
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.ActualPrefixFromTwo
import P196.Direct196Overflow.EighthBoundaryLift

/-!
SOURCE_ONLY_UNCOMPILED.
Actual G46 eighth-coordinate bound from two SAME canonical predecessors.
The original raw inverse and original4194 Boolean filter are retained.
The saved eighth masks are not hypotheses, axioms or certificate inputs.
No future row, paired-nine condition or caller-supplied width/clock is used.
-/
namespace Direct196Overflow.COneAOneG46EighthBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG46Original[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG46Lift[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.EighthBoundaryLift
  let space := `Direct196Overflow.EighthBoundaryLift
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private def filteredPredecessors (w : List Nat) : List (List Nat) :=
  (fastPrefixPredecessors w).filter fun v =>
    (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (v.take 3))).isSome

set_option maxHeartbeats 0 in
private theorem raw_parent_checked :
    fastPrefixPredecessors [10,15,1,16,16,16,2] =
      [[5,7,10,17,17,17,10]] := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem grandparent_ports_checked :
    (filteredPredecessors [5,7,10,17,17,17,10]).all (fun w =>
      decide (w.getD 0 0=14 ∧ (w.getD 6 0=1 ∨ w.getD 6 0=10))) = true := by
  decide +kernel

private theorem raw_parent (w : List Nat)
    (member : w ∈ fastPrefixPredecessors [10,15,1,16,16,16,2]) :
    w=[5,7,10,17,17,17,10] := by
  rw [raw_parent_checked] at member
  simpa only [List.mem_singleton] using member

private theorem grandparent_ports (w : List Nat)
    (member : w ∈ filteredPredecessors [5,7,10,17,17,17,10]) :
    w.getD 0 0=14 ∧ (w.getD 6 0=1 ∨ w.getD 6 0=10) := by
  exact of_decide_eq_true ((List.all_eq_true.mp grandparent_ports_checked) w member)

private theorem room_of_head (n : Nat) (q : Nat → Nat)
    (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=[10,15,1,16,16,16,2]) : 13≤n := by
  by_cases large : 13≤n
  · exact large
  have h0 : q 0=10 := congrArg (fun w : List Nat => w.getD 0 0) head
  have h1 : q 1=15 := congrArg (fun w : List Nat => w.getD 1 0) head
  have h2 : q 2=1 := congrArg (fun w : List Nat => w.getD 2 0) head
  have h3 : q 3=16 := congrArg (fun w : List Nat => w.getD 3 0) head
  have h4 : q 4=16 := congrArg (fun w : List Nat => w.getD 4 0) head
  have h5 : q 5=16 := congrArg (fun w : List Nat => w.getD 5 0) head
  have h6 : q 6=2 := congrArg (fun w : List Nat => w.getD 6 0) head
  have small : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 := by omega
  rcases small with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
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
    reuseG46Original[prefix_congr] (nextColumns (columnSum e K) K)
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
  rw [reuseG46Original[take_prefix] (columnSum e K) 7 3 (by decide)]
  exact invariant.2

/-- The actual G46 head forces its eighth folded coefficient at most four.
The two predecessor rows come from the SAME original196 orbit history. -/
theorem actual_g46_eighth_bound
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,2]) :
    columnSum d n 7≤4 := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canU
  have three : 3≤n := by omega
  have adG := canonical_admissible _ _ _ can
  have room := room_of_head n (columnSum d n) three adG head
  have clock : 19≤t := by omega
  obtain ⟨a,A,canA,nextA,mapA,upperA,memberA⟩ :=
    previous_filtered t n d (by omega) (by omega) can
  rw [head] at memberA
  have headA := raw_parent (wordPrefix (columnSum a A) 7)
    (List.mem_filter.mp memberA).1
  have adA := canonical_admissible _ _ _ canA
  have firstA : columnSum a A 0=5 :=
    congrArg (fun w : List Nat => w.getD 0 0) headA
  have zeroA := outer_small_no_overflow (columnSum a A) A adA (by omega)
  have exactA : A=n := by simpa only [nextWidth,zeroA,if_true] using nextA
  obtain ⟨b,B,canB,nextB,mapB,upperB,memberB⟩ :=
    previous_filtered (t-1) A a (by omega) (by omega) canA
  rw [headA] at memberB
  have ports := grandparent_ports (wordPrefix (columnSum b B) 7) memberB
  have firstB : columnSum b B 0=14 := ports.1
  have tailB : columnSum b B 6=1 ∨ columnSum b B 6=10 := ports.2
  have adB := canonical_admissible _ _ _ canB
  have oneB := OverflowNormalizationNine.outer_large_overflow
    (columnSum b B) B adB (by omega)
  have exactB : B+1=A := by
    simpa only [nextWidth,oneB,show ¬(1:Nat)=0 by decide,if_false] using nextB
  have emittedB := reuseG46Lift[growing_emission]
    (columnSum b B) B 7 adB (by decide) (by omega) oneB
  rw [mapB 7 (by omega),show (7:Nat)-1=6 by decide] at emittedB
  have lowDigitB := Nat.mod_lt
    (columnSum b B 7+carry (columnSum b B) 7) (by decide : 0<10)
  have farBitB := carry_bounded (columnSum b B) B adB.2.2.1 (B-7) (by omega)
  have capA : columnSum a A 7≤11 := by
    rcases tailB with tailB | tailB
    · rw [tailB] at emittedB
      omega
    · rw [tailB] at emittedB
      omega
  have a1 : columnSum a A 1=7 := congrArg (fun w : List Nat => w.getD 1 0) headA
  have a2 : columnSum a A 2=10 := congrArg (fun w : List Nat => w.getD 2 0) headA
  have a3 : columnSum a A 3=17 := congrArg (fun w : List Nat => w.getD 3 0) headA
  have a4 : columnSum a A 4=17 := congrArg (fun w : List Nat => w.getD 4 0) headA
  have a5 : columnSum a A 5=17 := congrArg (fun w : List Nat => w.getD 5 0) headA
  have a6 : columnSum a A 6=10 := congrArg (fun w : List Nat => w.getD 6 0) headA
  have low6A : carry (columnSum a A) 6=1 := by
    simp only [DecimalDigits.carry,firstA,a1,a2,a3,a4,a5]
  have low7A : carry (columnSum a A) 7=1 := by
    change (columnSum a A 6+carry (columnSum a A) 6)/10=1
    rw [a6,low6A]
  have g6 : columnSum d n 6=2 := congrArg (fun w : List Nat => w.getD 6 0) head
  have emitted6 := folded_emission_no_overflow (columnSum a A) A 6
    (by omega) adA.2.2.2.1 zeroA
  rw [mapA 6 (by omega),a6,low6A,g6,
    show A-1-6=A-7 by omega] at emitted6
  have bit7A := carry_bounded (columnSum a A) A adA.2.2.1 (A-7) (by omega)
  have far7A : carry (columnSum a A) (A-7)=1 := by omega
  have reverse7 := (folded_carry_transition (columnSum a A) A 7
    (by omega) adA.2.2.2.1).2
  rw [far7A,show A-1-7=A-8 by omega] at reverse7
  have bit8A := carry_bounded (columnSum a A) A adA.2.2.1 (A-8) (by omega)
  have emitted7 := folded_emission_no_overflow (columnSum a A) A 7
    (by omega) adA.2.2.2.1 zeroA
  rw [mapA 7 (by omega),low7A,show A-1-7=A-8 by omega] at emitted7
  omega

#print axioms actual_g46_eighth_bound
end Direct196Overflow.COneAOneG46EighthBound
