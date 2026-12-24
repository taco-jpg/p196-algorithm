import P196.UniformCapLeftTailDynamics.RootThirdRelation
import P196.UniformCapLeftTailDynamics.RootThirdLastDomains

/-! The unchanged actual root-pair(6,2) third-domain public endpoints.

Resource split of source8026530e after its compiler reached the1200-second
wall limit with no diagnostic. Statements and proof bodies are unchanged;
three former private helpers use RootThirdInternal for cross-module reuse.
Compilation and official replay of this split remain pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open RootThirdInternal

theorem returning_left_pair62_third_domain (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hw : 3≤(Q 0).length)
    (hz : tail1 (Q 0)=6) (hx : tail0 (Q 0)=2) :
    tail2 (Q 0)∈[6,8,9,15,17] ∧
    (tail2 (Q 0)=9 →
      exitCarry (prefix3 (Q 0)) (tableFrame 0).lowIn=1) := by
  have h0 := returning_left_two_tail 0 Q h hw 0 (by decide)
  change TwoTailStep true false 2
    (tail1 (Q 0)) (tail0 (Q 0)) (tail2 (Q 0))
    (exitCarry (prefix3 (Q 0)) (tableFrame 0).lowIn)
    (tail1 (Q 1)) (tail0 (Q 1)) at h0
  rw [hz,hx] at h0
  have h1 := returning_left_two_tail 0 Q h hw 1 (by decide)
  change TwoTailStep false false 4
    (tail1 (Q 1)) (tail0 (Q 1)) (tail2 (Q 1))
    (exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn)
    (tail1 (Q 2)) (tail0 (Q 2)) at h1
  have h2 := returning_left_two_tail 0 Q h hw 2 (by decide)
  change TwoTailStep true false 8
    (tail1 (Q 2)) (tail0 (Q 2)) (tail2 (Q 2))
    (exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn)
    (tail1 (Q 3)) (tail0 (Q 3)) at h2
  have hd := actual_opening_last_domains Q h
  exact opening_pair62_three_edges
    (tail2 (Q 0)) (exitCarry (prefix3 (Q 0)) (tableFrame 0).lowIn)
    (tail2 (Q 1)) (exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn)
    (tail2 (Q 2)) (exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn)
    (tail1 (Q 1)) (tail0 (Q 1)) (tail1 (Q 2)) (tail0 (Q 2))
    (tail1 (Q 3)) (tail0 (Q 3)) h0 h1 h2 hd.1 hd.2

theorem returning_left_suffix_w62_third_domain (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P : List Nat) (w : Nat)
    (hroot : Q 0=P++[w,6,2]) :
    w∈[6,8,9,15,17] ∧
    (w=9 → exitCarry P (tableFrame 0).lowIn=1) := by
  have hw : 3≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hz : tail1 (Q 0)=6 := by
    simp [hroot,tail1,List.dropLast_append_cons,List.getLastD_eq_getLast?]
  have hx : tail0 (Q 0)=2 := by
    simp [hroot,tail0,List.getLastD_eq_getLast?]
  have hd := returning_left_pair62_third_domain Q h hw hz hx
  simpa [hroot,tail2,prefix3,List.dropLast_append_cons,
    List.getLastD_eq_getLast?] using hd

theorem checked_left_pair62_third_domain (rows : List (List Nat))
    (h : leftRowsB 0 rows=true) (hw : 3≤(rowFn rows 0).length)
    (hz : tail1 (rowFn rows 0)=6) (hx : tail0 (rowFn rows 0)=2) :
    tail2 (rowFn rows 0)∈[6,8,9,15,17] ∧
    (tail2 (rowFn rows 0)=9 →
      exitCarry (prefix3 (rowFn rows 0)) (tableFrame 0).lowIn=1) := by
  exact returning_left_pair62_third_domain (rowFn rows)
    (returning_left_of_checked 0 rows h) hw hz hx

#print axioms returning_left_pair62_third_domain
#print axioms returning_left_suffix_w62_third_domain
#print axioms checked_left_pair62_third_domain
end UniformCapLeftTailDynamics
