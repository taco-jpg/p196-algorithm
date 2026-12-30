import P196.Agent104P620Witness.PrefixInverse

/-!
Exact finite predecessor certificate for the complete high-fourth E8 root.
Every source sum and both true incoming modes use the original executable
prefixPredecessors, including the exceptional growing head10/source9 case.
All 333 distinct rows violate width-six reflection. Each strict predecessor
has smaller graph rank; the longest path has nine edges before an empty row.
Every table identity is reduced by the Lean kernel. This module alone asserts
a finite local certificate; its actual-196 consequence is in the companion.
The executable inverse transducer and proof-table pattern are reused with
attribution, without new helper credit.
-/
namespace Actual196SourceNineE8HighFourthCertificate

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def BreaksSixReflection (p : List Nat) : Prop :=
  p.getD 0 0 ≠ p.getD 5 0 ∨ p.getD 1 0 ≠ p.getD 4 0 ∨
    p.getD 2 0 ≠ p.getD 3 0

inductive SixAncestorDead : List Nat → Prop
  | step {p : List Nat}
      (reflection : BreaksSixReflection p)
      (previous : ∀ s : List Nat, s ∈ prefixPredecessors p → SixAncestorDead s) :
      SixAncestorDead p

private theorem dead000 : SixAncestorDead [1,15,14,15,0,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,14,15,0,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead001 : SixAncestorDead [1,15,14,15,0,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,14,15,0,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead002 : SixAncestorDead [1,15,14,15,0,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,14,15,0,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead003 : SixAncestorDead [1,15,14,15,1,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,14,15,1,3] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead004 : SixAncestorDead [1,15,14,15,1,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,14,15,1,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead005 : SixAncestorDead [1,15,14,16,2,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,14,16,2,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead006 : SixAncestorDead [1,15,14,16,2,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,14,16,2,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead007 : SixAncestorDead [1,15,14,16,2,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,14,16,2,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead008 : SixAncestorDead [1,15,14,16,3,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,14,16,3,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead009 : SixAncestorDead [1,15,14,16,3,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,14,16,3,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead010 : SixAncestorDead [1,15,14,16,3,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,14,16,3,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead011 : SixAncestorDead [1,15,14,16,3,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,14,16,3,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead012 : SixAncestorDead [1,15,15,17,11,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,15,17,11,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead013 : SixAncestorDead [1,15,15,17,11,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,15,17,11,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead014 : SixAncestorDead [1,15,15,17,9,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,15,17,9,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead015 : SixAncestorDead [1,15,15,17,9,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,15,17,9,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead016 : SixAncestorDead [1,15,15,18,12,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,15,18,12,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead017 : SixAncestorDead [1,15,15,18,12,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,15,18,12,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead018 : SixAncestorDead [1,15,15,18,13,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,15,18,13,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead019 : SixAncestorDead [1,15,15,18,13,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,15,18,13,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead020 : SixAncestorDead [1,15,15,18,13,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,15,15,18,13,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead021 : SixAncestorDead [1,16,17,4,18,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,17,4,18,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead022 : SixAncestorDead [1,16,17,4,18,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,17,4,18,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead023 : SixAncestorDead [1,16,17,6,0,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,17,6,0,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead024 : SixAncestorDead [1,16,17,6,0,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,17,6,0,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead025 : SixAncestorDead [1,16,17,6,0,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,17,6,0,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead026 : SixAncestorDead [1,16,17,6,1,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,17,6,1,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead027 : SixAncestorDead [1,16,17,6,1,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,17,6,1,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead028 : SixAncestorDead [1,16,17,6,1,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,17,6,1,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead029 : SixAncestorDead [1,16,18,7,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,18,7,7,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead030 : SixAncestorDead [1,16,18,7,7,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,18,7,7,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead031 : SixAncestorDead [1,16,18,7,9,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,18,7,9,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead032 : SixAncestorDead [1,16,18,7,9,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,18,7,9,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead033 : SixAncestorDead [1,16,18,8,10,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,18,8,10,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead034 : SixAncestorDead [1,16,18,8,10,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,18,8,10,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead035 : SixAncestorDead [1,16,18,8,11,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,18,8,11,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead036 : SixAncestorDead [1,16,18,8,11,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,16,18,8,11,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead037 : SixAncestorDead [1,2,12,11,13,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,2,12,11,13,13] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead038 : SixAncestorDead [1,7,17,6,17,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,7,17,6,17,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead039 : SixAncestorDead [1,7,17,6,17,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,7,17,6,17,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead040 : SixAncestorDead [1,7,17,8,0,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,7,17,8,0,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead041 : SixAncestorDead [1,7,17,8,0,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,7,17,8,0,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead042 : SixAncestorDead [1,7,17,8,1,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,7,17,8,1,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead043 : SixAncestorDead [1,7,17,8,1,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,7,17,8,1,11] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead044 : SixAncestorDead [1,7,18,10,10,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,7,18,10,10,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead045 : SixAncestorDead [1,7,18,10,10,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,7,18,10,10,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead046 : SixAncestorDead [1,7,18,10,11,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,7,18,10,11,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead047 : SixAncestorDead [1,7,18,10,11,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,7,18,10,11,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead048 : SixAncestorDead [1,9,1,0,5,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,1,0,5,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead049 : SixAncestorDead [1,9,1,0,5,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,1,0,5,16] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead050 : SixAncestorDead [1,9,1,0,5,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,1,0,5,9] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead051 : SixAncestorDead [1,9,1,0,6,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,1,0,6,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead052 : SixAncestorDead [1,9,1,0,6,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,1,0,6,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead053 : SixAncestorDead [1,9,1,1,8,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,1,1,8,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead054 : SixAncestorDead [1,9,1,1,8,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,1,1,8,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead055 : SixAncestorDead [1,9,1,1,9,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,1,1,9,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead056 : SixAncestorDead [1,9,1,1,9,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,1,1,9,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead057 : SixAncestorDead [2,15,14,14,18,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,15,14,14,18,1] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead058 : SixAncestorDead [3,13,15,10,16,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,10,16,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead059 : SixAncestorDead [3,13,15,10,18,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,10,18,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead060 : SixAncestorDead [3,13,15,10,18,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,10,18,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead061 : SixAncestorDead [3,13,15,10,18,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,10,18,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead062 : SixAncestorDead [3,13,15,10,18,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,10,18,8] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead063 : SixAncestorDead [3,13,17,15,15,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,15,15,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead064 : SixAncestorDead [5,11,10,10,17,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,10,10,17,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead065 : SixAncestorDead [5,11,15,0,13,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,15,0,13,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead066 : SixAncestorDead [5,11,15,0,13,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,15,0,13,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead067 : SixAncestorDead [5,11,15,0,17,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,15,0,17,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead068 : SixAncestorDead [5,11,15,0,17,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,15,0,17,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead069 : SixAncestorDead [5,16,0,11,2,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,0,11,2,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead070 : SixAncestorDead [5,16,0,11,2,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,0,11,2,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead071 : SixAncestorDead [5,16,0,11,7,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,0,11,7,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead072 : SixAncestorDead [5,16,0,11,7,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,0,11,7,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead073 : SixAncestorDead [5,16,0,15,12,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,0,15,12,10] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead074 : SixAncestorDead [5,16,0,15,12,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,0,15,12,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead075 : SixAncestorDead [5,16,0,15,17,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,0,15,17,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead076 : SixAncestorDead [5,16,0,15,17,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,0,15,17,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead077 : SixAncestorDead [7,3,6,13,2,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,13,2,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead078 : SixAncestorDead [7,3,6,17,12,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,17,12,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead079 : SixAncestorDead [7,7,16,17,2,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,17,2,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem dead080 : SixAncestorDead [11,12,2,11,15,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,2,11,15,1] = [[5,16,0,15,17,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead075

private theorem dead081 : SixAncestorDead [11,12,2,11,15,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,2,11,15,10] = [[5,16,0,15,17,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead076

private theorem dead082 : SixAncestorDead [11,12,2,11,6,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,2,11,6,1] = [[5,16,0,15,12,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead073

private theorem dead083 : SixAncestorDead [11,12,2,11,6,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,2,11,6,10] = [[5,16,0,15,12,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead074

private theorem dead084 : SixAncestorDead [11,12,2,2,15,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,2,2,15,1] = [[5,16,0,11,7,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead071

private theorem dead085 : SixAncestorDead [11,12,2,2,15,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,2,2,15,10] = [[5,16,0,11,7,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead072

private theorem dead086 : SixAncestorDead [11,12,2,2,6,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,2,2,6,1] = [[5,16,0,11,2,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead069

private theorem dead087 : SixAncestorDead [11,12,2,2,6,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,2,2,6,10] = [[5,16,0,11,2,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead070

private theorem dead088 : SixAncestorDead [11,3,11,2,15,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,11,2,15,1] = [[5,11,15,0,17,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead067

private theorem dead089 : SixAncestorDead [11,3,11,2,15,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,11,2,15,10] = [[5,11,15,0,17,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead068

private theorem dead090 : SixAncestorDead [11,3,11,2,6,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,11,2,6,1] = [[5,11,15,0,13,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead065

private theorem dead091 : SixAncestorDead [11,3,11,2,6,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,11,2,6,10] = [[5,11,15,0,13,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead066

private theorem dead092 : SixAncestorDead [11,3,2,2,15,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,2,2,15,1] = [[5,11,10,10,17,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead064

private theorem dead093 : SixAncestorDead [14,15,13,15,6,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,15,6,17] = [[7,7,16,17,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead079

private theorem dead094 : SixAncestorDead [14,6,13,15,6,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,15,6,17] = [[7,3,6,17,12,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead078

private theorem dead095 : SixAncestorDead [14,6,13,6,6,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,6,6,17] = [[7,3,6,13,2,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead077

private theorem dead096 : SixAncestorDead [2,15,14,14,15,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,15,14,14,15,14] = [[1,7,17,6,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead038

private theorem dead097 : SixAncestorDead [2,15,14,14,15,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,15,14,14,15,16] = [[1,7,17,6,17,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead039

private theorem dead098 : SixAncestorDead [2,15,14,17,0,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,15,14,17,0,15] = [[1,7,17,8,0,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead040

private theorem dead099 : SixAncestorDead [2,15,14,17,0,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,15,14,17,0,17] = [[1,7,17,8,0,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead041

private theorem dead100 : SixAncestorDead [2,15,14,17,3,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,15,14,17,3,0] = [[1,7,17,8,1,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead042

private theorem dead101 : SixAncestorDead [2,15,14,17,3,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,15,14,17,3,2] = [[1,7,17,8,1,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead043

private theorem dead102 : SixAncestorDead [2,15,17,2,1,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,15,17,2,1,10] = [[1,7,18,10,10,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead044

private theorem dead103 : SixAncestorDead [2,15,17,2,1,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,15,17,2,1,12] = [[1,7,18,10,10,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead045

private theorem dead104 : SixAncestorDead [2,15,17,2,3,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,15,17,2,3,15] = [[1,7,18,10,11,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead046

private theorem dead105 : SixAncestorDead [2,15,17,2,3,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,15,17,2,3,17] = [[1,7,18,10,11,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead047

private theorem dead106 : SixAncestorDead [2,18,2,0,11,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,2,0,11,12] = [[1,9,1,0,5,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead049

private theorem dead107 : SixAncestorDead [2,18,2,0,11,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,2,0,11,9] = [[1,9,1,0,5,9],[1,9,1,0,5,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead050
    · exact dead048

private theorem dead108 : SixAncestorDead [2,18,2,0,13,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,2,0,13,14] = [[1,9,1,0,6,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead051

private theorem dead109 : SixAncestorDead [2,18,2,0,13,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,2,0,13,17] = [[1,9,1,0,6,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead052

private theorem dead110 : SixAncestorDead [2,18,2,2,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,2,2,16,11] = [[1,9,1,1,8,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead054

private theorem dead111 : SixAncestorDead [2,18,2,2,16,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,2,2,16,9] = [[1,9,1,1,8,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead053

private theorem dead112 : SixAncestorDead [2,18,2,2,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,2,2,18,14] = [[1,9,1,1,9,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead055

private theorem dead113 : SixAncestorDead [2,18,2,2,18,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,2,2,18,16] = [[1,9,1,1,9,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead056

private theorem dead114 : SixAncestorDead [3,11,10,11,1,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,11,1,1] = [[1,15,14,15,0,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead000

private theorem dead115 : SixAncestorDead [3,11,10,11,1,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,11,1,2] = [[1,15,14,15,0,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead001

private theorem dead116 : SixAncestorDead [3,11,10,11,1,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,11,1,3] = [[1,15,14,15,0,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead001

private theorem dead117 : SixAncestorDead [3,11,10,11,1,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,11,1,4] = [[1,15,14,15,0,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead002

private theorem dead118 : SixAncestorDead [3,11,10,11,3,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,11,3,6] = [[1,15,14,15,1,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead003

private theorem dead119 : SixAncestorDead [3,11,10,11,3,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,11,3,7] = [[1,15,14,15,1,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead003

private theorem dead120 : SixAncestorDead [3,11,10,11,3,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,11,3,8] = [[1,15,14,15,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead004

private theorem dead121 : SixAncestorDead [3,11,10,11,3,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,11,3,9] = [[1,15,14,15,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead004

private theorem dead122 : SixAncestorDead [3,11,10,13,6,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,13,6,0] = [[1,15,14,16,2,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead005

private theorem dead123 : SixAncestorDead [3,11,10,13,6,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,13,6,1] = [[1,15,14,16,2,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead005

private theorem dead124 : SixAncestorDead [3,11,10,13,6,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,13,6,3] = [[1,15,14,16,2,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead006

private theorem dead125 : SixAncestorDead [3,11,10,13,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,13,6,4] = [[1,15,14,16,2,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead007

private theorem dead126 : SixAncestorDead [3,11,10,13,8,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,13,8,5] = [[1,15,14,16,3,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead008

private theorem dead127 : SixAncestorDead [3,11,10,13,8,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,13,8,6] = [[1,15,14,16,3,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead009

private theorem dead128 : SixAncestorDead [3,11,10,13,8,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,13,8,8] = [[1,15,14,16,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead010

private theorem dead129 : SixAncestorDead [3,11,10,13,8,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,10,13,8,9] = [[1,15,14,16,3,9],[1,15,14,16,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead011
    · exact dead010

private theorem dead130 : SixAncestorDead [3,11,12,16,0,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,16,0,16] = [[1,15,15,17,9,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead014

private theorem dead131 : SixAncestorDead [3,11,12,16,0,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,16,0,17] = [[1,15,15,17,9,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead015

private theorem dead132 : SixAncestorDead [3,11,12,16,0,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,16,0,18] = [[1,15,15,17,9,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead015

private theorem dead133 : SixAncestorDead [3,11,12,16,3,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,16,3,1] = [[1,15,15,17,11,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead012

private theorem dead134 : SixAncestorDead [3,11,12,16,3,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,16,3,2] = [[1,15,15,17,11,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead012

private theorem dead135 : SixAncestorDead [3,11,12,16,3,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,16,3,3] = [[1,15,15,17,11,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead013

private theorem dead136 : SixAncestorDead [3,11,12,16,3,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,16,3,4] = [[1,15,15,17,11,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead013

private theorem dead137 : SixAncestorDead [3,11,12,18,5,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,18,5,15] = [[1,15,15,18,12,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead016

private theorem dead138 : SixAncestorDead [3,11,12,18,5,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,18,5,16] = [[1,15,15,18,12,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead016

private theorem dead139 : SixAncestorDead [3,11,12,18,5,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,18,5,18] = [[1,15,15,18,12,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead017

private theorem dead140 : SixAncestorDead [3,11,12,18,8,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,18,8,0] = [[1,15,15,18,13,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead020

private theorem dead141 : SixAncestorDead [3,11,12,18,8,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,18,8,1] = [[1,15,15,18,13,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead018

private theorem dead142 : SixAncestorDead [3,11,12,18,8,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,18,8,3] = [[1,15,15,18,13,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead019

private theorem dead143 : SixAncestorDead [3,11,12,18,8,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,11,12,18,8,4] = [[1,15,15,18,13,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead019

private theorem dead144 : SixAncestorDead [3,13,15,10,16,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,10,16,1] = [[1,16,17,4,18,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead021

private theorem dead145 : SixAncestorDead [3,13,15,10,16,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,10,16,2] = [[1,16,17,4,18,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead021

private theorem dead146 : SixAncestorDead [3,13,15,10,16,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,10,16,3] = [[1,16,17,4,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead022

private theorem dead147 : SixAncestorDead [3,13,15,13,1,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,13,1,1] = [[1,16,17,6,0,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead023

private theorem dead148 : SixAncestorDead [3,13,15,13,1,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,13,1,2] = [[1,16,17,6,0,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead024

private theorem dead149 : SixAncestorDead [3,13,15,13,1,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,13,1,3] = [[1,16,17,6,0,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead024

private theorem dead150 : SixAncestorDead [3,13,15,13,1,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,13,1,4] = [[1,16,17,6,0,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead025

private theorem dead151 : SixAncestorDead [3,13,15,13,3,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,13,3,6] = [[1,16,17,6,1,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead026

private theorem dead152 : SixAncestorDead [3,13,15,13,3,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,13,3,7] = [[1,16,17,6,1,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead026

private theorem dead153 : SixAncestorDead [3,13,15,13,3,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,13,3,8] = [[1,16,17,6,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead027

private theorem dead154 : SixAncestorDead [3,13,15,13,3,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,15,13,3,9] = [[1,16,17,6,1,9],[1,16,17,6,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead028
    · exact dead027

private theorem dead155 : SixAncestorDead [3,13,17,15,15,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,15,15,15] = [[1,16,18,7,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead029

private theorem dead156 : SixAncestorDead [3,13,17,15,15,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,15,15,16] = [[1,16,18,7,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead030

private theorem dead157 : SixAncestorDead [3,13,17,15,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,15,15,17] = [[1,16,18,7,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead030

private theorem dead158 : SixAncestorDead [3,13,17,15,18,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,15,18,0] = [[1,16,18,7,9,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead031

private theorem dead159 : SixAncestorDead [3,13,17,15,18,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,15,18,1] = [[1,16,18,7,9,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead031

private theorem dead160 : SixAncestorDead [3,13,17,15,18,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,15,18,2] = [[1,16,18,7,9,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead032

private theorem dead161 : SixAncestorDead [3,13,17,15,18,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,15,18,3] = [[1,16,18,7,9,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead032

private theorem dead162 : SixAncestorDead [3,13,17,18,0,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,18,0,16] = [[1,16,18,8,10,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead033

private theorem dead163 : SixAncestorDead [3,13,17,18,0,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,18,0,17] = [[1,16,18,8,10,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead034

private theorem dead164 : SixAncestorDead [3,13,17,18,0,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,18,0,18] = [[1,16,18,8,10,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead034

private theorem dead165 : SixAncestorDead [3,13,17,18,3,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,18,3,1] = [[1,16,18,8,11,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead035

private theorem dead166 : SixAncestorDead [3,13,17,18,3,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,18,3,2] = [[1,16,18,8,11,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead035

private theorem dead167 : SixAncestorDead [3,13,17,18,3,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,18,3,3] = [[1,16,18,8,11,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead036

private theorem dead168 : SixAncestorDead [3,13,17,18,3,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,13,17,18,3,4] = [[1,16,18,8,11,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead036

private theorem dead169 : SixAncestorDead [5,11,10,10,17,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,10,10,17,4] = [[2,15,14,14,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead057

private theorem dead170 : SixAncestorDead [7,7,12,2,13,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,2,13,1] = [[3,13,15,10,16,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead058

private theorem dead171 : SixAncestorDead [7,7,12,2,17,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,2,17,11] = [[3,13,15,10,18,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead059

private theorem dead172 : SixAncestorDead [7,7,12,2,17,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,2,17,13] = [[3,13,15,10,18,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead060

private theorem dead173 : SixAncestorDead [7,7,12,2,17,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,2,17,16] = [[3,13,15,10,18,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead061

private theorem dead174 : SixAncestorDead [7,7,12,2,17,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,2,17,18] = [[3,13,15,10,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead062

private theorem dead175 : SixAncestorDead [7,7,16,12,12,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,12,12,18] = [[3,13,17,15,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead063

private theorem dead176 : SixAncestorDead [11,3,2,2,15,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,2,2,15,10] = [[5,11,10,10,17,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead169

private theorem dead177 : SixAncestorDead [14,15,13,6,6,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,6,6,17] = [[7,7,16,12,12,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead175

private theorem dead178 : SixAncestorDead [14,15,4,6,15,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,6,15,13] = [[7,7,12,2,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead173

private theorem dead179 : SixAncestorDead [14,15,4,6,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,6,15,17] = [[7,7,12,2,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead174

private theorem dead180 : SixAncestorDead [14,15,4,6,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,6,15,4] = [[7,7,12,2,17,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead171

private theorem dead181 : SixAncestorDead [14,15,4,6,15,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,6,15,8] = [[7,7,12,2,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead172

private theorem dead182 : SixAncestorDead [14,15,4,6,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,6,6,4] = [[7,7,12,2,13,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead170

private theorem dead183 : SixAncestorDead [5,11,10,15,2,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,10,15,2,10] = [[2,15,14,17,0,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead098

private theorem dead184 : SixAncestorDead [5,11,10,15,2,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,10,15,2,15] = [[2,15,14,17,0,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead099

private theorem dead185 : SixAncestorDead [5,11,10,15,7,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,10,15,7,0] = [[2,15,14,17,3,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead100

private theorem dead186 : SixAncestorDead [5,11,10,15,7,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,10,15,7,5] = [[2,15,14,17,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead101

private theorem dead187 : SixAncestorDead [5,11,15,5,3,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,15,5,3,0] = [[2,15,17,2,1,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead102

private theorem dead188 : SixAncestorDead [5,11,15,5,3,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,15,5,3,5] = [[2,15,17,2,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead103

private theorem dead189 : SixAncestorDead [5,11,15,5,7,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,15,5,7,10] = [[2,15,17,2,3,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead104

private theorem dead190 : SixAncestorDead [5,11,15,5,7,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,15,5,7,15] = [[2,15,17,2,3,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead105

private theorem dead191 : SixAncestorDead [5,16,5,1,3,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,5,1,3,0] = [[2,18,2,0,11,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead107

private theorem dead192 : SixAncestorDead [5,16,5,1,3,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,5,1,3,5] = [[2,18,2,0,11,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead106

private theorem dead193 : SixAncestorDead [5,16,5,1,7,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,5,1,7,10] = [[2,18,2,0,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead108

private theorem dead194 : SixAncestorDead [5,16,5,1,7,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,5,1,7,15] = [[2,18,2,0,13,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead109

private theorem dead195 : SixAncestorDead [5,16,5,5,13,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,5,5,13,0] = [[2,18,2,2,16,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead111

private theorem dead196 : SixAncestorDead [5,16,5,5,13,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,5,5,13,4] = [[2,18,2,2,16,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead110

private theorem dead197 : SixAncestorDead [5,16,5,5,17,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,5,5,17,10] = [[2,18,2,2,18,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead112

private theorem dead198 : SixAncestorDead [5,16,5,5,17,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,16,5,5,17,14] = [[2,18,2,2,18,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead113

private theorem dead199 : SixAncestorDead [7,3,2,3,3,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,3,3,2] = [[3,11,10,11,1,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead114

private theorem dead200 : SixAncestorDead [7,3,2,3,3,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,3,3,4] = [[3,11,10,11,1,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead115

private theorem dead201 : SixAncestorDead [7,3,2,3,3,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,3,3,6] = [[3,11,10,11,1,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead116

private theorem dead202 : SixAncestorDead [7,3,2,3,3,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,3,3,8] = [[3,11,10,11,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead117

private theorem dead203 : SixAncestorDead [7,3,2,3,7,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,3,7,12] = [[3,11,10,11,3,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead118

private theorem dead204 : SixAncestorDead [7,3,2,3,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,3,7,14] = [[3,11,10,11,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead119

private theorem dead205 : SixAncestorDead [7,3,2,3,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,3,7,16] = [[3,11,10,11,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead120

private theorem dead206 : SixAncestorDead [7,3,2,3,7,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,3,7,18] = [[3,11,10,11,3,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead121

private theorem dead207 : SixAncestorDead [7,3,2,7,13,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,7,13,1] = [[3,11,10,13,6,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead122

private theorem dead208 : SixAncestorDead [7,3,2,7,13,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,7,13,3] = [[3,11,10,13,6,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead123

private theorem dead209 : SixAncestorDead [7,3,2,7,13,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,7,13,6] = [[3,11,10,13,6,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead124

private theorem dead210 : SixAncestorDead [7,3,2,7,13,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,7,13,8] = [[3,11,10,13,6,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead125

private theorem dead211 : SixAncestorDead [7,3,2,7,17,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,7,17,11] = [[3,11,10,13,8,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead126

private theorem dead212 : SixAncestorDead [7,3,2,7,17,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,7,17,13] = [[3,11,10,13,8,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead127

private theorem dead213 : SixAncestorDead [7,3,2,7,17,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,7,17,16] = [[3,11,10,13,8,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead128

private theorem dead214 : SixAncestorDead [7,3,2,7,17,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,2,7,17,18] = [[3,11,10,13,8,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead129

private theorem dead215 : SixAncestorDead [7,3,6,13,2,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,13,2,12] = [[3,11,12,16,0,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead130

private theorem dead216 : SixAncestorDead [7,3,6,13,2,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,13,2,14] = [[3,11,12,16,0,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead131

private theorem dead217 : SixAncestorDead [7,3,6,13,2,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,13,2,16] = [[3,11,12,16,0,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead132

private theorem dead218 : SixAncestorDead [7,3,6,13,7,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,13,7,2] = [[3,11,12,16,3,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead133

private theorem dead219 : SixAncestorDead [7,3,6,13,7,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,13,7,4] = [[3,11,12,16,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead134

private theorem dead220 : SixAncestorDead [7,3,6,13,7,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,13,7,6] = [[3,11,12,16,3,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead135

private theorem dead221 : SixAncestorDead [7,3,6,13,7,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,13,7,8] = [[3,11,12,16,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead136

private theorem dead222 : SixAncestorDead [7,3,6,17,12,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,17,12,11] = [[3,11,12,18,5,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead137

private theorem dead223 : SixAncestorDead [7,3,6,17,12,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,17,12,13] = [[3,11,12,18,5,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead138

private theorem dead224 : SixAncestorDead [7,3,6,17,12,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,17,12,16] = [[3,11,12,18,5,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead139

private theorem dead225 : SixAncestorDead [7,3,6,17,17,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,17,17,1] = [[3,11,12,18,8,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead140

private theorem dead226 : SixAncestorDead [7,3,6,17,17,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,17,17,3] = [[3,11,12,18,8,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead141

private theorem dead227 : SixAncestorDead [7,3,6,17,17,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,17,17,6] = [[3,11,12,18,8,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead142

private theorem dead228 : SixAncestorDead [7,3,6,17,17,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,3,6,17,17,8] = [[3,11,12,18,8,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead143

private theorem dead229 : SixAncestorDead [7,7,12,2,13,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,2,13,3] = [[3,13,15,10,16,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead144

private theorem dead230 : SixAncestorDead [7,7,12,2,13,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,2,13,6] = [[3,13,15,10,16,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead145

private theorem dead231 : SixAncestorDead [7,7,12,2,13,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,2,13,8] = [[3,13,15,10,16,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead146

private theorem dead232 : SixAncestorDead [7,7,12,7,3,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,7,3,2] = [[3,13,15,13,1,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead147

private theorem dead233 : SixAncestorDead [7,7,12,7,3,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,7,3,4] = [[3,13,15,13,1,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead148

private theorem dead234 : SixAncestorDead [7,7,12,7,3,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,7,3,6] = [[3,13,15,13,1,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead149

private theorem dead235 : SixAncestorDead [7,7,12,7,3,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,7,3,8] = [[3,13,15,13,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead150

private theorem dead236 : SixAncestorDead [7,7,12,7,7,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,7,7,12] = [[3,13,15,13,3,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead151

private theorem dead237 : SixAncestorDead [7,7,12,7,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,7,7,14] = [[3,13,15,13,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead152

private theorem dead238 : SixAncestorDead [7,7,12,7,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,7,7,16] = [[3,13,15,13,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead153

private theorem dead239 : SixAncestorDead [7,7,12,7,7,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,12,7,7,18] = [[3,13,15,13,3,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead154

private theorem dead240 : SixAncestorDead [7,7,16,12,12,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,12,12,11] = [[3,13,17,15,15,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead155

private theorem dead241 : SixAncestorDead [7,7,16,12,12,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,12,12,13] = [[3,13,17,15,15,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead156

private theorem dead242 : SixAncestorDead [7,7,16,12,12,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,12,12,16] = [[3,13,17,15,15,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead157

private theorem dead243 : SixAncestorDead [7,7,16,12,17,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,12,17,1] = [[3,13,17,15,18,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead158

private theorem dead244 : SixAncestorDead [7,7,16,12,17,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,12,17,3] = [[3,13,17,15,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead159

private theorem dead245 : SixAncestorDead [7,7,16,12,17,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,12,17,6] = [[3,13,17,15,18,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead160

private theorem dead246 : SixAncestorDead [7,7,16,12,17,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,12,17,8] = [[3,13,17,15,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead161

private theorem dead247 : SixAncestorDead [7,7,16,17,2,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,17,2,12] = [[3,13,17,18,0,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead162

private theorem dead248 : SixAncestorDead [7,7,16,17,2,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,17,2,14] = [[3,13,17,18,0,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead163

private theorem dead249 : SixAncestorDead [7,7,16,17,2,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,17,2,16] = [[3,13,17,18,0,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead164

private theorem dead250 : SixAncestorDead [7,7,16,17,7,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,17,7,2] = [[3,13,17,18,3,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead165

private theorem dead251 : SixAncestorDead [7,7,16,17,7,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,17,7,4] = [[3,13,17,18,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead166

private theorem dead252 : SixAncestorDead [7,7,16,17,7,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,17,7,6] = [[3,13,17,18,3,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead167

private theorem dead253 : SixAncestorDead [7,7,16,17,7,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,7,16,17,7,8] = [[3,13,17,18,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead168

private theorem dead254 : SixAncestorDead [11,12,11,11,15,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,11,11,15,1] = [[5,16,5,5,17,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead197

private theorem dead255 : SixAncestorDead [11,12,11,11,15,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,11,11,15,10] = [[5,16,5,5,17,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead198

private theorem dead256 : SixAncestorDead [11,12,11,11,6,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,11,11,6,1] = [[5,16,5,5,13,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead195

private theorem dead257 : SixAncestorDead [11,12,11,11,6,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,11,11,6,10] = [[5,16,5,5,13,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead196

private theorem dead258 : SixAncestorDead [11,12,11,2,15,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,11,2,15,1] = [[5,16,5,1,7,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead193

private theorem dead259 : SixAncestorDead [11,12,11,2,15,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,11,2,15,10] = [[5,16,5,1,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead194

private theorem dead260 : SixAncestorDead [11,12,11,2,6,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,11,2,6,1] = [[5,16,5,1,3,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead191

private theorem dead261 : SixAncestorDead [11,12,11,2,6,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,12,11,2,6,10] = [[5,16,5,1,3,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead192

private theorem dead262 : SixAncestorDead [11,3,11,11,15,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,11,11,15,1] = [[5,11,15,5,7,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead189

private theorem dead263 : SixAncestorDead [11,3,11,11,15,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,11,11,15,10] = [[5,11,15,5,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead190

private theorem dead264 : SixAncestorDead [11,3,11,11,6,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,11,11,6,1] = [[5,11,15,5,3,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead187

private theorem dead265 : SixAncestorDead [11,3,11,11,6,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,11,11,6,10] = [[5,11,15,5,3,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead188

private theorem dead266 : SixAncestorDead [11,3,2,11,15,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,2,11,15,1] = [[5,11,10,15,7,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead185

private theorem dead267 : SixAncestorDead [11,3,2,11,15,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,2,11,15,10] = [[5,11,10,15,7,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead186

private theorem dead268 : SixAncestorDead [11,3,2,11,6,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,2,11,6,1] = [[5,11,10,15,2,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead183

private theorem dead269 : SixAncestorDead [11,3,2,11,6,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,2,11,6,10] = [[5,11,10,15,2,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead184

private theorem dead270 : SixAncestorDead [14,15,13,15,15,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,15,15,13] = [[7,7,16,17,7,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead252

private theorem dead271 : SixAncestorDead [14,15,13,15,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,15,15,17] = [[7,7,16,17,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead253

private theorem dead272 : SixAncestorDead [14,15,13,15,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,15,15,4] = [[7,7,16,17,7,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead250

private theorem dead273 : SixAncestorDead [14,15,13,15,15,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,15,15,8] = [[7,7,16,17,7,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead251

private theorem dead274 : SixAncestorDead [14,15,13,15,6,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,15,6,13] = [[7,7,16,17,2,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead249

private theorem dead275 : SixAncestorDead [14,15,13,15,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,15,6,4] = [[7,7,16,17,2,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead247

private theorem dead276 : SixAncestorDead [14,15,13,15,6,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,15,6,8] = [[7,7,16,17,2,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead248

private theorem dead277 : SixAncestorDead [14,15,13,6,15,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,6,15,13] = [[7,7,16,12,17,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead245

private theorem dead278 : SixAncestorDead [14,15,13,6,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,6,15,17] = [[7,7,16,12,17,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead246

private theorem dead279 : SixAncestorDead [14,15,13,6,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,6,15,4] = [[7,7,16,12,17,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead243

private theorem dead280 : SixAncestorDead [14,15,13,6,15,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,6,15,8] = [[7,7,16,12,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead244

private theorem dead281 : SixAncestorDead [14,15,13,6,6,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,6,6,13] = [[7,7,16,12,12,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead242

private theorem dead282 : SixAncestorDead [14,15,13,6,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,6,6,4] = [[7,7,16,12,12,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead240

private theorem dead283 : SixAncestorDead [14,15,13,6,6,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,13,6,6,8] = [[7,7,16,12,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead241

private theorem dead284 : SixAncestorDead [14,15,4,15,15,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,15,15,13] = [[7,7,12,7,7,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead238

private theorem dead285 : SixAncestorDead [14,15,4,15,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,15,15,17] = [[7,7,12,7,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead239

private theorem dead286 : SixAncestorDead [14,15,4,15,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,15,15,4] = [[7,7,12,7,7,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead236

private theorem dead287 : SixAncestorDead [14,15,4,15,15,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,15,15,8] = [[7,7,12,7,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead237

private theorem dead288 : SixAncestorDead [14,15,4,15,6,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,15,6,13] = [[7,7,12,7,3,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead234

private theorem dead289 : SixAncestorDead [14,15,4,15,6,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,15,6,17] = [[7,7,12,7,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead235

private theorem dead290 : SixAncestorDead [14,15,4,15,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,15,6,4] = [[7,7,12,7,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead232

private theorem dead291 : SixAncestorDead [14,15,4,15,6,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,15,6,8] = [[7,7,12,7,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead233

private theorem dead292 : SixAncestorDead [14,15,4,6,6,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,6,6,13] = [[7,7,12,2,13,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead230

private theorem dead293 : SixAncestorDead [14,15,4,6,6,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,6,6,17] = [[7,7,12,2,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead231

private theorem dead294 : SixAncestorDead [14,15,4,6,6,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,15,4,6,6,8] = [[7,7,12,2,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead229

private theorem dead295 : SixAncestorDead [14,6,13,15,15,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,15,15,13] = [[7,3,6,17,17,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead227

private theorem dead296 : SixAncestorDead [14,6,13,15,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,15,15,17] = [[7,3,6,17,17,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead228

private theorem dead297 : SixAncestorDead [14,6,13,15,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,15,15,4] = [[7,3,6,17,17,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead225

private theorem dead298 : SixAncestorDead [14,6,13,15,15,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,15,15,8] = [[7,3,6,17,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead226

private theorem dead299 : SixAncestorDead [14,6,13,15,6,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,15,6,13] = [[7,3,6,17,12,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead224

private theorem dead300 : SixAncestorDead [14,6,13,15,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,15,6,4] = [[7,3,6,17,12,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead222

private theorem dead301 : SixAncestorDead [14,6,13,15,6,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,15,6,8] = [[7,3,6,17,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead223

private theorem dead302 : SixAncestorDead [14,6,13,6,15,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,6,15,13] = [[7,3,6,13,7,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead220

private theorem dead303 : SixAncestorDead [14,6,13,6,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,6,15,17] = [[7,3,6,13,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead221

private theorem dead304 : SixAncestorDead [14,6,13,6,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,6,15,4] = [[7,3,6,13,7,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead218

private theorem dead305 : SixAncestorDead [14,6,13,6,15,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,6,15,8] = [[7,3,6,13,7,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead219

private theorem dead306 : SixAncestorDead [14,6,13,6,6,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,6,6,13] = [[7,3,6,13,2,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead217

private theorem dead307 : SixAncestorDead [14,6,13,6,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,6,6,4] = [[7,3,6,13,2,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead215

private theorem dead308 : SixAncestorDead [14,6,13,6,6,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,13,6,6,8] = [[7,3,6,13,2,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead216

private theorem dead309 : SixAncestorDead [14,6,4,15,15,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,15,15,13] = [[7,3,2,7,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead213

private theorem dead310 : SixAncestorDead [14,6,4,15,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,15,15,17] = [[7,3,2,7,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead214

private theorem dead311 : SixAncestorDead [14,6,4,15,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,15,15,4] = [[7,3,2,7,17,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead211

private theorem dead312 : SixAncestorDead [14,6,4,15,15,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,15,15,8] = [[7,3,2,7,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead212

private theorem dead313 : SixAncestorDead [14,6,4,15,6,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,15,6,13] = [[7,3,2,7,13,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead209

private theorem dead314 : SixAncestorDead [14,6,4,15,6,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,15,6,17] = [[7,3,2,7,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead210

private theorem dead315 : SixAncestorDead [14,6,4,15,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,15,6,4] = [[7,3,2,7,13,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead207

private theorem dead316 : SixAncestorDead [14,6,4,15,6,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,15,6,8] = [[7,3,2,7,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead208

private theorem dead317 : SixAncestorDead [14,6,4,6,15,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,6,15,13] = [[7,3,2,3,7,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead205

private theorem dead318 : SixAncestorDead [14,6,4,6,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,6,15,17] = [[7,3,2,3,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead206

private theorem dead319 : SixAncestorDead [14,6,4,6,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,6,15,4] = [[7,3,2,3,7,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead203

private theorem dead320 : SixAncestorDead [14,6,4,6,15,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,6,15,8] = [[7,3,2,3,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead204

private theorem dead321 : SixAncestorDead [14,6,4,6,6,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,6,6,13] = [[7,3,2,3,3,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead201

private theorem dead322 : SixAncestorDead [14,6,4,6,6,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,6,6,17] = [[7,3,2,3,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead202

private theorem dead323 : SixAncestorDead [14,6,4,6,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,6,6,4] = [[7,3,2,3,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead199

private theorem dead324 : SixAncestorDead [14,6,4,6,6,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,6,4,6,6,8] = [[7,3,2,3,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead200

private theorem dead325 : SixAncestorDead [5,11,10,10,12,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,10,10,12,10] = [[2,15,14,14,15,14],[14,6,4,6,6,4],[14,6,4,6,6,13],[14,6,4,6,15,4],[14,6,4,6,15,13],[14,6,4,15,6,4],[14,6,4,15,6,13],[14,6,4,15,15,4],[14,6,4,15,15,13],[14,6,13,6,6,4],[14,6,13,6,6,13],[14,6,13,6,15,4],[14,6,13,6,15,13],[14,6,13,15,6,4],[14,6,13,15,6,13],[14,6,13,15,15,4],[14,6,13,15,15,13],[14,15,4,6,6,4],[14,15,4,6,6,13],[14,15,4,6,15,4],[14,15,4,6,15,13],[14,15,4,15,6,4],[14,15,4,15,6,13],[14,15,4,15,15,4],[14,15,4,15,15,13],[14,15,13,6,6,4],[14,15,13,6,6,13],[14,15,13,6,15,4],[14,15,13,6,15,13],[14,15,13,15,6,4],[14,15,13,15,6,13],[14,15,13,15,15,4],[14,15,13,15,15,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead096
    · exact dead323
    · exact dead321
    · exact dead319
    · exact dead317
    · exact dead315
    · exact dead313
    · exact dead311
    · exact dead309
    · exact dead307
    · exact dead306
    · exact dead304
    · exact dead302
    · exact dead300
    · exact dead299
    · exact dead297
    · exact dead295
    · exact dead182
    · exact dead292
    · exact dead180
    · exact dead178
    · exact dead290
    · exact dead288
    · exact dead286
    · exact dead284
    · exact dead282
    · exact dead281
    · exact dead279
    · exact dead277
    · exact dead275
    · exact dead274
    · exact dead272
    · exact dead270

private theorem dead326 : SixAncestorDead [5,11,10,10,12,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,11,10,10,12,14] = [[2,15,14,14,15,16],[14,6,4,6,6,8],[14,6,4,6,6,17],[14,6,4,6,15,8],[14,6,4,6,15,17],[14,6,4,15,6,8],[14,6,4,15,6,17],[14,6,4,15,15,8],[14,6,4,15,15,17],[14,6,13,6,6,8],[14,6,13,6,6,17],[14,6,13,6,15,8],[14,6,13,6,15,17],[14,6,13,15,6,8],[14,6,13,15,6,17],[14,6,13,15,15,8],[14,6,13,15,15,17],[14,15,4,6,6,8],[14,15,4,6,6,17],[14,15,4,6,15,8],[14,15,4,6,15,17],[14,15,4,15,6,8],[14,15,4,15,6,17],[14,15,4,15,15,8],[14,15,4,15,15,17],[14,15,13,6,6,8],[14,15,13,6,6,17],[14,15,13,6,15,8],[14,15,13,6,15,17],[14,15,13,15,6,8],[14,15,13,15,6,17],[14,15,13,15,15,8],[14,15,13,15,15,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead097
    · exact dead324
    · exact dead322
    · exact dead320
    · exact dead318
    · exact dead316
    · exact dead314
    · exact dead312
    · exact dead310
    · exact dead308
    · exact dead095
    · exact dead305
    · exact dead303
    · exact dead301
    · exact dead094
    · exact dead298
    · exact dead296
    · exact dead294
    · exact dead293
    · exact dead181
    · exact dead179
    · exact dead291
    · exact dead289
    · exact dead287
    · exact dead285
    · exact dead283
    · exact dead177
    · exact dead280
    · exact dead278
    · exact dead276
    · exact dead093
    · exact dead273
    · exact dead271

private theorem dead327 : SixAncestorDead [11,3,2,2,6,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,2,2,6,1] = [[5,11,10,10,12,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead325

private theorem dead328 : SixAncestorDead [11,3,2,2,6,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,3,2,2,6,10] = [[5,11,10,10,12,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead326

private theorem dead329 : SixAncestorDead [2,5,5,4,8,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,5,5,4,8,7] = [[1,2,12,11,13,13],[11,3,2,2,6,1],[11,3,2,2,6,10],[11,3,2,2,15,1],[11,3,2,2,15,10],[11,3,2,11,6,1],[11,3,2,11,6,10],[11,3,2,11,15,1],[11,3,2,11,15,10],[11,3,11,2,6,1],[11,3,11,2,6,10],[11,3,11,2,15,1],[11,3,11,2,15,10],[11,3,11,11,6,1],[11,3,11,11,6,10],[11,3,11,11,15,1],[11,3,11,11,15,10],[11,12,2,2,6,1],[11,12,2,2,6,10],[11,12,2,2,15,1],[11,12,2,2,15,10],[11,12,2,11,6,1],[11,12,2,11,6,10],[11,12,2,11,15,1],[11,12,2,11,15,10],[11,12,11,2,6,1],[11,12,11,2,6,10],[11,12,11,2,15,1],[11,12,11,2,15,10],[11,12,11,11,6,1],[11,12,11,11,6,10],[11,12,11,11,15,1],[11,12,11,11,15,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead037
    · exact dead327
    · exact dead328
    · exact dead092
    · exact dead176
    · exact dead268
    · exact dead269
    · exact dead266
    · exact dead267
    · exact dead090
    · exact dead091
    · exact dead088
    · exact dead089
    · exact dead264
    · exact dead265
    · exact dead262
    · exact dead263
    · exact dead086
    · exact dead087
    · exact dead084
    · exact dead085
    · exact dead082
    · exact dead083
    · exact dead080
    · exact dead081
    · exact dead260
    · exact dead261
    · exact dead258
    · exact dead259
    · exact dead256
    · exact dead257
    · exact dead254
    · exact dead255

private theorem dead330 : SixAncestorDead [4,10,10,8,16,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,10,10,8,16,14] = [[2,5,5,4,8,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead329

private theorem dead331 : SixAncestorDead [9,1,1,18,13,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,1,1,18,13,9] = [[4,10,10,8,16,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead330

private theorem dead332 : SixAncestorDead [18,2,3,17,8,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,2,3,17,8,0] = [[9,1,1,18,13,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead331

def highFourthRows : List (List Nat) :=
  [[1,15,14,15,0,0],
   [1,15,14,15,0,1],
   [1,15,14,15,0,2],
   [1,15,14,15,1,3],
   [1,15,14,15,1,4],
   [1,15,14,16,2,10],
   [1,15,14,16,2,11],
   [1,15,14,16,2,12],
   [1,15,14,16,3,12],
   [1,15,14,16,3,13],
   [1,15,14,16,3,14],
   [1,15,14,16,3,9],
   [1,15,15,17,11,0],
   [1,15,15,17,11,1],
   [1,15,15,17,9,17],
   [1,15,15,17,9,18],
   [1,15,15,18,12,7],
   [1,15,15,18,12,8],
   [1,15,15,18,13,10],
   [1,15,15,18,13,11],
   [1,15,15,18,13,9],
   [1,16,17,4,18,0],
   [1,16,17,4,18,1],
   [1,16,17,6,0,10],
   [1,16,17,6,0,11],
   [1,16,17,6,0,12],
   [1,16,17,6,1,13],
   [1,16,17,6,1,14],
   [1,16,17,6,1,9],
   [1,16,18,7,7,17],
   [1,16,18,7,7,18],
   [1,16,18,7,9,0],
   [1,16,18,7,9,1],
   [1,16,18,8,10,7],
   [1,16,18,8,10,8],
   [1,16,18,8,11,10],
   [1,16,18,8,11,11],
   [1,2,12,11,13,13],
   [1,7,17,6,17,16],
   [1,7,17,6,17,17],
   [1,7,17,8,0,7],
   [1,7,17,8,0,8],
   [1,7,17,8,1,10],
   [1,7,17,8,1,11],
   [1,7,18,10,10,4],
   [1,7,18,10,10,5],
   [1,7,18,10,11,7],
   [1,7,18,10,11,8],
   [1,9,1,0,5,14],
   [1,9,1,0,5,16],
   [1,9,1,0,5,9],
   [1,9,1,0,6,17],
   [1,9,1,0,6,18],
   [1,9,1,1,8,4],
   [1,9,1,1,8,5],
   [1,9,1,1,9,7],
   [1,9,1,1,9,8],
   [2,15,14,14,18,1],
   [3,13,15,10,16,0],
   [3,13,15,10,18,5],
   [3,13,15,10,18,6],
   [3,13,15,10,18,7],
   [3,13,15,10,18,8],
   [3,13,17,15,15,18],
   [5,11,10,10,17,0],
   [5,11,15,0,13,0],
   [5,11,15,0,13,4],
   [5,11,15,0,17,10],
   [5,11,15,0,17,14],
   [5,16,0,11,2,10],
   [5,16,0,11,2,15],
   [5,16,0,11,7,0],
   [5,16,0,11,7,5],
   [5,16,0,15,12,10],
   [5,16,0,15,12,14],
   [5,16,0,15,17,0],
   [5,16,0,15,17,4],
   [7,3,6,13,2,18],
   [7,3,6,17,12,18],
   [7,7,16,17,2,18],
   [11,12,2,11,15,1],
   [11,12,2,11,15,10],
   [11,12,2,11,6,1],
   [11,12,2,11,6,10],
   [11,12,2,2,15,1],
   [11,12,2,2,15,10],
   [11,12,2,2,6,1],
   [11,12,2,2,6,10],
   [11,3,11,2,15,1],
   [11,3,11,2,15,10],
   [11,3,11,2,6,1],
   [11,3,11,2,6,10],
   [11,3,2,2,15,1],
   [14,15,13,15,6,17],
   [14,6,13,15,6,17],
   [14,6,13,6,6,17],
   [2,15,14,14,15,14],
   [2,15,14,14,15,16],
   [2,15,14,17,0,15],
   [2,15,14,17,0,17],
   [2,15,14,17,3,0],
   [2,15,14,17,3,2],
   [2,15,17,2,1,10],
   [2,15,17,2,1,12],
   [2,15,17,2,3,15],
   [2,15,17,2,3,17],
   [2,18,2,0,11,12],
   [2,18,2,0,11,9],
   [2,18,2,0,13,14],
   [2,18,2,0,13,17],
   [2,18,2,2,16,11],
   [2,18,2,2,16,9],
   [2,18,2,2,18,14],
   [2,18,2,2,18,16],
   [3,11,10,11,1,1],
   [3,11,10,11,1,2],
   [3,11,10,11,1,3],
   [3,11,10,11,1,4],
   [3,11,10,11,3,6],
   [3,11,10,11,3,7],
   [3,11,10,11,3,8],
   [3,11,10,11,3,9],
   [3,11,10,13,6,0],
   [3,11,10,13,6,1],
   [3,11,10,13,6,3],
   [3,11,10,13,6,4],
   [3,11,10,13,8,5],
   [3,11,10,13,8,6],
   [3,11,10,13,8,8],
   [3,11,10,13,8,9],
   [3,11,12,16,0,16],
   [3,11,12,16,0,17],
   [3,11,12,16,0,18],
   [3,11,12,16,3,1],
   [3,11,12,16,3,2],
   [3,11,12,16,3,3],
   [3,11,12,16,3,4],
   [3,11,12,18,5,15],
   [3,11,12,18,5,16],
   [3,11,12,18,5,18],
   [3,11,12,18,8,0],
   [3,11,12,18,8,1],
   [3,11,12,18,8,3],
   [3,11,12,18,8,4],
   [3,13,15,10,16,1],
   [3,13,15,10,16,2],
   [3,13,15,10,16,3],
   [3,13,15,13,1,1],
   [3,13,15,13,1,2],
   [3,13,15,13,1,3],
   [3,13,15,13,1,4],
   [3,13,15,13,3,6],
   [3,13,15,13,3,7],
   [3,13,15,13,3,8],
   [3,13,15,13,3,9],
   [3,13,17,15,15,15],
   [3,13,17,15,15,16],
   [3,13,17,15,15,17],
   [3,13,17,15,18,0],
   [3,13,17,15,18,1],
   [3,13,17,15,18,2],
   [3,13,17,15,18,3],
   [3,13,17,18,0,16],
   [3,13,17,18,0,17],
   [3,13,17,18,0,18],
   [3,13,17,18,3,1],
   [3,13,17,18,3,2],
   [3,13,17,18,3,3],
   [3,13,17,18,3,4],
   [5,11,10,10,17,4],
   [7,7,12,2,13,1],
   [7,7,12,2,17,11],
   [7,7,12,2,17,13],
   [7,7,12,2,17,16],
   [7,7,12,2,17,18],
   [7,7,16,12,12,18],
   [11,3,2,2,15,10],
   [14,15,13,6,6,17],
   [14,15,4,6,15,13],
   [14,15,4,6,15,17],
   [14,15,4,6,15,4],
   [14,15,4,6,15,8],
   [14,15,4,6,6,4],
   [5,11,10,15,2,10],
   [5,11,10,15,2,15],
   [5,11,10,15,7,0],
   [5,11,10,15,7,5],
   [5,11,15,5,3,0],
   [5,11,15,5,3,5],
   [5,11,15,5,7,10],
   [5,11,15,5,7,15],
   [5,16,5,1,3,0],
   [5,16,5,1,3,5],
   [5,16,5,1,7,10],
   [5,16,5,1,7,15],
   [5,16,5,5,13,0],
   [5,16,5,5,13,4],
   [5,16,5,5,17,10],
   [5,16,5,5,17,14],
   [7,3,2,3,3,2],
   [7,3,2,3,3,4],
   [7,3,2,3,3,6],
   [7,3,2,3,3,8],
   [7,3,2,3,7,12],
   [7,3,2,3,7,14],
   [7,3,2,3,7,16],
   [7,3,2,3,7,18],
   [7,3,2,7,13,1],
   [7,3,2,7,13,3],
   [7,3,2,7,13,6],
   [7,3,2,7,13,8],
   [7,3,2,7,17,11],
   [7,3,2,7,17,13],
   [7,3,2,7,17,16],
   [7,3,2,7,17,18],
   [7,3,6,13,2,12],
   [7,3,6,13,2,14],
   [7,3,6,13,2,16],
   [7,3,6,13,7,2],
   [7,3,6,13,7,4],
   [7,3,6,13,7,6],
   [7,3,6,13,7,8],
   [7,3,6,17,12,11],
   [7,3,6,17,12,13],
   [7,3,6,17,12,16],
   [7,3,6,17,17,1],
   [7,3,6,17,17,3],
   [7,3,6,17,17,6],
   [7,3,6,17,17,8],
   [7,7,12,2,13,3],
   [7,7,12,2,13,6],
   [7,7,12,2,13,8],
   [7,7,12,7,3,2],
   [7,7,12,7,3,4],
   [7,7,12,7,3,6],
   [7,7,12,7,3,8],
   [7,7,12,7,7,12],
   [7,7,12,7,7,14],
   [7,7,12,7,7,16],
   [7,7,12,7,7,18],
   [7,7,16,12,12,11],
   [7,7,16,12,12,13],
   [7,7,16,12,12,16],
   [7,7,16,12,17,1],
   [7,7,16,12,17,3],
   [7,7,16,12,17,6],
   [7,7,16,12,17,8],
   [7,7,16,17,2,12],
   [7,7,16,17,2,14],
   [7,7,16,17,2,16],
   [7,7,16,17,7,2],
   [7,7,16,17,7,4],
   [7,7,16,17,7,6],
   [7,7,16,17,7,8],
   [11,12,11,11,15,1],
   [11,12,11,11,15,10],
   [11,12,11,11,6,1],
   [11,12,11,11,6,10],
   [11,12,11,2,15,1],
   [11,12,11,2,15,10],
   [11,12,11,2,6,1],
   [11,12,11,2,6,10],
   [11,3,11,11,15,1],
   [11,3,11,11,15,10],
   [11,3,11,11,6,1],
   [11,3,11,11,6,10],
   [11,3,2,11,15,1],
   [11,3,2,11,15,10],
   [11,3,2,11,6,1],
   [11,3,2,11,6,10],
   [14,15,13,15,15,13],
   [14,15,13,15,15,17],
   [14,15,13,15,15,4],
   [14,15,13,15,15,8],
   [14,15,13,15,6,13],
   [14,15,13,15,6,4],
   [14,15,13,15,6,8],
   [14,15,13,6,15,13],
   [14,15,13,6,15,17],
   [14,15,13,6,15,4],
   [14,15,13,6,15,8],
   [14,15,13,6,6,13],
   [14,15,13,6,6,4],
   [14,15,13,6,6,8],
   [14,15,4,15,15,13],
   [14,15,4,15,15,17],
   [14,15,4,15,15,4],
   [14,15,4,15,15,8],
   [14,15,4,15,6,13],
   [14,15,4,15,6,17],
   [14,15,4,15,6,4],
   [14,15,4,15,6,8],
   [14,15,4,6,6,13],
   [14,15,4,6,6,17],
   [14,15,4,6,6,8],
   [14,6,13,15,15,13],
   [14,6,13,15,15,17],
   [14,6,13,15,15,4],
   [14,6,13,15,15,8],
   [14,6,13,15,6,13],
   [14,6,13,15,6,4],
   [14,6,13,15,6,8],
   [14,6,13,6,15,13],
   [14,6,13,6,15,17],
   [14,6,13,6,15,4],
   [14,6,13,6,15,8],
   [14,6,13,6,6,13],
   [14,6,13,6,6,4],
   [14,6,13,6,6,8],
   [14,6,4,15,15,13],
   [14,6,4,15,15,17],
   [14,6,4,15,15,4],
   [14,6,4,15,15,8],
   [14,6,4,15,6,13],
   [14,6,4,15,6,17],
   [14,6,4,15,6,4],
   [14,6,4,15,6,8],
   [14,6,4,6,15,13],
   [14,6,4,6,15,17],
   [14,6,4,6,15,4],
   [14,6,4,6,15,8],
   [14,6,4,6,6,13],
   [14,6,4,6,6,17],
   [14,6,4,6,6,4],
   [14,6,4,6,6,8],
   [5,11,10,10,12,10],
   [5,11,10,10,12,14],
   [11,3,2,2,6,1],
   [11,3,2,2,6,10],
   [2,5,5,4,8,7],
   [4,10,10,8,16,14],
   [9,1,1,18,13,9],
   [18,2,3,17,8,0]]

theorem high_fourth_graph_dead :
    ∀ p : List Nat, p ∈ highFourthRows → SixAncestorDead p := by
  intro p hp
  simp only [highFourthRows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead000
  · exact dead001
  · exact dead002
  · exact dead003
  · exact dead004
  · exact dead005
  · exact dead006
  · exact dead007
  · exact dead008
  · exact dead009
  · exact dead010
  · exact dead011
  · exact dead012
  · exact dead013
  · exact dead014
  · exact dead015
  · exact dead016
  · exact dead017
  · exact dead018
  · exact dead019
  · exact dead020
  · exact dead021
  · exact dead022
  · exact dead023
  · exact dead024
  · exact dead025
  · exact dead026
  · exact dead027
  · exact dead028
  · exact dead029
  · exact dead030
  · exact dead031
  · exact dead032
  · exact dead033
  · exact dead034
  · exact dead035
  · exact dead036
  · exact dead037
  · exact dead038
  · exact dead039
  · exact dead040
  · exact dead041
  · exact dead042
  · exact dead043
  · exact dead044
  · exact dead045
  · exact dead046
  · exact dead047
  · exact dead048
  · exact dead049
  · exact dead050
  · exact dead051
  · exact dead052
  · exact dead053
  · exact dead054
  · exact dead055
  · exact dead056
  · exact dead057
  · exact dead058
  · exact dead059
  · exact dead060
  · exact dead061
  · exact dead062
  · exact dead063
  · exact dead064
  · exact dead065
  · exact dead066
  · exact dead067
  · exact dead068
  · exact dead069
  · exact dead070
  · exact dead071
  · exact dead072
  · exact dead073
  · exact dead074
  · exact dead075
  · exact dead076
  · exact dead077
  · exact dead078
  · exact dead079
  · exact dead080
  · exact dead081
  · exact dead082
  · exact dead083
  · exact dead084
  · exact dead085
  · exact dead086
  · exact dead087
  · exact dead088
  · exact dead089
  · exact dead090
  · exact dead091
  · exact dead092
  · exact dead093
  · exact dead094
  · exact dead095
  · exact dead096
  · exact dead097
  · exact dead098
  · exact dead099
  · exact dead100
  · exact dead101
  · exact dead102
  · exact dead103
  · exact dead104
  · exact dead105
  · exact dead106
  · exact dead107
  · exact dead108
  · exact dead109
  · exact dead110
  · exact dead111
  · exact dead112
  · exact dead113
  · exact dead114
  · exact dead115
  · exact dead116
  · exact dead117
  · exact dead118
  · exact dead119
  · exact dead120
  · exact dead121
  · exact dead122
  · exact dead123
  · exact dead124
  · exact dead125
  · exact dead126
  · exact dead127
  · exact dead128
  · exact dead129
  · exact dead130
  · exact dead131
  · exact dead132
  · exact dead133
  · exact dead134
  · exact dead135
  · exact dead136
  · exact dead137
  · exact dead138
  · exact dead139
  · exact dead140
  · exact dead141
  · exact dead142
  · exact dead143
  · exact dead144
  · exact dead145
  · exact dead146
  · exact dead147
  · exact dead148
  · exact dead149
  · exact dead150
  · exact dead151
  · exact dead152
  · exact dead153
  · exact dead154
  · exact dead155
  · exact dead156
  · exact dead157
  · exact dead158
  · exact dead159
  · exact dead160
  · exact dead161
  · exact dead162
  · exact dead163
  · exact dead164
  · exact dead165
  · exact dead166
  · exact dead167
  · exact dead168
  · exact dead169
  · exact dead170
  · exact dead171
  · exact dead172
  · exact dead173
  · exact dead174
  · exact dead175
  · exact dead176
  · exact dead177
  · exact dead178
  · exact dead179
  · exact dead180
  · exact dead181
  · exact dead182
  · exact dead183
  · exact dead184
  · exact dead185
  · exact dead186
  · exact dead187
  · exact dead188
  · exact dead189
  · exact dead190
  · exact dead191
  · exact dead192
  · exact dead193
  · exact dead194
  · exact dead195
  · exact dead196
  · exact dead197
  · exact dead198
  · exact dead199
  · exact dead200
  · exact dead201
  · exact dead202
  · exact dead203
  · exact dead204
  · exact dead205
  · exact dead206
  · exact dead207
  · exact dead208
  · exact dead209
  · exact dead210
  · exact dead211
  · exact dead212
  · exact dead213
  · exact dead214
  · exact dead215
  · exact dead216
  · exact dead217
  · exact dead218
  · exact dead219
  · exact dead220
  · exact dead221
  · exact dead222
  · exact dead223
  · exact dead224
  · exact dead225
  · exact dead226
  · exact dead227
  · exact dead228
  · exact dead229
  · exact dead230
  · exact dead231
  · exact dead232
  · exact dead233
  · exact dead234
  · exact dead235
  · exact dead236
  · exact dead237
  · exact dead238
  · exact dead239
  · exact dead240
  · exact dead241
  · exact dead242
  · exact dead243
  · exact dead244
  · exact dead245
  · exact dead246
  · exact dead247
  · exact dead248
  · exact dead249
  · exact dead250
  · exact dead251
  · exact dead252
  · exact dead253
  · exact dead254
  · exact dead255
  · exact dead256
  · exact dead257
  · exact dead258
  · exact dead259
  · exact dead260
  · exact dead261
  · exact dead262
  · exact dead263
  · exact dead264
  · exact dead265
  · exact dead266
  · exact dead267
  · exact dead268
  · exact dead269
  · exact dead270
  · exact dead271
  · exact dead272
  · exact dead273
  · exact dead274
  · exact dead275
  · exact dead276
  · exact dead277
  · exact dead278
  · exact dead279
  · exact dead280
  · exact dead281
  · exact dead282
  · exact dead283
  · exact dead284
  · exact dead285
  · exact dead286
  · exact dead287
  · exact dead288
  · exact dead289
  · exact dead290
  · exact dead291
  · exact dead292
  · exact dead293
  · exact dead294
  · exact dead295
  · exact dead296
  · exact dead297
  · exact dead298
  · exact dead299
  · exact dead300
  · exact dead301
  · exact dead302
  · exact dead303
  · exact dead304
  · exact dead305
  · exact dead306
  · exact dead307
  · exact dead308
  · exact dead309
  · exact dead310
  · exact dead311
  · exact dead312
  · exact dead313
  · exact dead314
  · exact dead315
  · exact dead316
  · exact dead317
  · exact dead318
  · exact dead319
  · exact dead320
  · exact dead321
  · exact dead322
  · exact dead323
  · exact dead324
  · exact dead325
  · exact dead326
  · exact dead327
  · exact dead328
  · exact dead329
  · exact dead330
  · exact dead331
  · exact dead332

theorem high_fourth_ancestor_certificate : SixAncestorDead [18,2,3,17,8,0] := by
  exact dead332

#print axioms high_fourth_graph_dead
#print axioms high_fourth_ancestor_certificate

end Actual196SourceNineE8HighFourthCertificate
