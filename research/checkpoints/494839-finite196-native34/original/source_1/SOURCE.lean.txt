import P196.OriginalMotifNineLongCapEscape
import P196.OriginalMotifNineRightCore

/-!
Complete-return exclusion for the exact long-cap amplification family.
The qualified return theorem already forces every phase motif to be [9].
The exact two-clock or four-clock escape then contradicts literal return, including
periods shorter than the escape horizon by following the supplied edges
through the return seam. No bound on either cap is imposed.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifNineLongCapReturnedObstruction

open P196.OriginalMotifCertificate
open P196.OriginalMotifNineRightCore
open P196.OriginalMotifNineLongCapEscape

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem returned_all_nine
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9]) :
    ∀ j, j ≤ p → (f j).motif = [9] := by
  obtain ⟨v, hv, hframe, hports, hbudget⟩ :=
    returned_nine_right_core p hp f e hreturn hInitial
  intro j hj
  simpa only [rightNineCore] using (hframe j hj).2.1

theorem long_cap_third_no_full_return
    (n p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (hinput : f 0 =
      (⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] n, none⟩ : Frame)) :
    False := by
  have hi : (f 0).motif = [9] := by rw [hinput]
  have hm := returned_all_nine p hp f e hreturn hi
  by_cases h2 : 2 ≤ p
  · have he0 : MotifEdge (f 0) (f 1) := e 0 hp
    have he1 : MotifEdge (f 1) (f 2) := e 1 (by omega)
    rw [hinput] at he0
    have hn := long_cap_two_edges_lose_nine n he0 he1
    apply hn
    rw [hm 2 h2]
    simp
  · have hp1 : p = 1 := by omega
    subst p
    have he : MotifEdge (f 0) (f 1) := e 0 hp
    rw [hreturn, hinput] at he
    have hn := long_cap_two_edges_lose_nine n he he
    exact hn (by simp)

theorem long_cap_input_no_full_return
    (n p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (hinput : f 0 =
      (⟨[6,4], [9], 10 :: 0 :: motifPower [0] (n + 1), some 0⟩ : Frame)) :
    False := by
  have hi : (f 0).motif = [9] := by rw [hinput]
  have hm := returned_all_nine p hp f e hreturn hi
  by_cases h4 : 4 ≤ p
  · have he0 : MotifEdge (f 0) (f 1) := e 0 hp
    have he1 : MotifEdge (f 1) (f 2) := e 1 (by omega)
    have he2 : MotifEdge (f 2) (f 3) := e 2 (by omega)
    have he3 : MotifEdge (f 3) (f 4) := e 3 (by omega)
    rw [hinput] at he0
    have hn := long_cap_four_edges_lose_nine n he0 he1 he2 he3
    apply hn
    rw [hm 4 h4]
    simp
  · have hsmall : p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases hsmall with hp1 | hp2 | hp3
    · subst p
      have he : MotifEdge (f 0) (f 1) := e 0 hp
      rw [hreturn, hinput] at he
      have hn := long_cap_four_edges_lose_nine n he he he he
      exact hn (by simp)
    · subst p
      have he0 : MotifEdge (f 0) (f 1) := e 0 hp
      have he1 : MotifEdge (f 1) (f 2) := e 1 (by omega)
      rw [hinput] at he0
      rw [hreturn, hinput] at he1
      have hn := long_cap_four_edges_lose_nine n he0 he1 he0 he1
      exact hn (by simp)
    · subst p
      have he0 : MotifEdge (f 0) (f 1) := e 0 hp
      have he1 : MotifEdge (f 1) (f 2) := e 1 (by omega)
      have he2 : MotifEdge (f 2) (f 3) := e 2 (by omega)
      rw [hinput] at he0
      rw [hreturn, hinput] at he2
      have hn := long_cap_four_edges_lose_nine n he0 he1 he2 he0
      apply hn
      rw [hm 1 (by omega)]
      simp

#print axioms P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_third_no_full_return
#print axioms P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_input_no_full_return

end P196.OriginalMotifNineLongCapReturnedObstruction
