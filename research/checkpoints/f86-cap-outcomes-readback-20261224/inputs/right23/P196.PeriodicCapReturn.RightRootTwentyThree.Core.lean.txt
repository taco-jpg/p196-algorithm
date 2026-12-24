import P196.PeriodicCapReturn.RightRootTwentyThree.Cut0
import P196.PeriodicCapReturn.RightRootTwentyThree.Cut1
import P196.PeriodicCapReturn.RightRootTwentyThree.Cut2
import Lean

/-! Three free prefix cells through the original physical edges0..22.
The previous sixteen-edge domains are consumed unchanged. All actual row
identities, remaining-word carries, and the complete684 premise are retained. -/
namespace PeriodicCapReturn.RightRootTwentyThree
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-- Exact reuse of the prior transport theorem. Its full function type
avoids generating any new local-binder references inside the quotation. -/
private theorem old_backward :
    ∀ (s : Fin 3) (t : Fin 16) (Q Z : List Nat),
      2≤Q.length → 2≤Z.length →
      Accept (rightFrameAt t.val s.val) (word t.val s.val++Q)
        (word (t.val+1) s.val++Z) →
      Z.take (RightRootSixteen.inspectedWidth (t.val+1))∈
        RightRootSixteen.admissible s.val (t.val+1) →
      Q.take (RightRootSixteen.inspectedWidth t.val)∈
        RightRootSixteen.admissible s.val t.val := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.PeriodicCapReturn.RightRootSixteen.Core
      `PeriodicCapReturn.RightRootSixteen.actual_backward
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem old_prefixes (s : Fin 3) (R : Nat → List Nat)
    (hwidth : ∀ t, t≤23 → 3≤(R t).length)
    (hedges : ∀ t, t<23 → Accept (rightFrameAt t s.val) (word t s.val++R t)
      (word (t+1) s.val++R (t+1))) :
    ∀ t : Fin 16, (R t.val).take (RightRootSixteen.inspectedWidth t.val)∈
      RightRootSixteen.admissible s.val t.val := by
  have hw (t : Nat) (ht : t≤16) : 2≤(R t).length := by
    have hh := hwidth t (by omega)
    omega
  have a16 : (R 16).take (RightRootSixteen.inspectedWidth 16)∈
      RightRootSixteen.admissible s.val 16 := by
    simp [RightRootSixteen.inspectedWidth,RightRootSixteen.admissible]
  have a15 := old_backward s (15 : Fin 16) (R 15) (R 16)
    (hw 15 (by decide)) (hw 16 (by decide))
    (hedges 15 (by decide)) a16
  have a14 := old_backward s (14 : Fin 16) (R 14) (R 15)
    (hw 14 (by decide)) (hw 15 (by decide))
    (hedges 14 (by decide)) a15
  have a13 := old_backward s (13 : Fin 16) (R 13) (R 14)
    (hw 13 (by decide)) (hw 14 (by decide))
    (hedges 13 (by decide)) a14
  have a12 := old_backward s (12 : Fin 16) (R 12) (R 13)
    (hw 12 (by decide)) (hw 13 (by decide))
    (hedges 12 (by decide)) a13
  have a11 := old_backward s (11 : Fin 16) (R 11) (R 12)
    (hw 11 (by decide)) (hw 12 (by decide))
    (hedges 11 (by decide)) a12
  have a10 := old_backward s (10 : Fin 16) (R 10) (R 11)
    (hw 10 (by decide)) (hw 11 (by decide))
    (hedges 10 (by decide)) a11
  have a9 := old_backward s (9 : Fin 16) (R 9) (R 10)
    (hw 9 (by decide)) (hw 10 (by decide))
    (hedges 9 (by decide)) a10
  have a8 := old_backward s (8 : Fin 16) (R 8) (R 9)
    (hw 8 (by decide)) (hw 9 (by decide))
    (hedges 8 (by decide)) a9
  have a7 := old_backward s (7 : Fin 16) (R 7) (R 8)
    (hw 7 (by decide)) (hw 8 (by decide))
    (hedges 7 (by decide)) a8
  have a6 := old_backward s (6 : Fin 16) (R 6) (R 7)
    (hw 6 (by decide)) (hw 7 (by decide))
    (hedges 6 (by decide)) a7
  have a5 := old_backward s (5 : Fin 16) (R 5) (R 6)
    (hw 5 (by decide)) (hw 6 (by decide))
    (hedges 5 (by decide)) a6
  have a4 := old_backward s (4 : Fin 16) (R 4) (R 5)
    (hw 4 (by decide)) (hw 5 (by decide))
    (hedges 4 (by decide)) a5
  have a3 := old_backward s (3 : Fin 16) (R 3) (R 4)
    (hw 3 (by decide)) (hw 4 (by decide))
    (hedges 3 (by decide)) a4
  have a2 := old_backward s (2 : Fin 16) (R 2) (R 3)
    (hw 2 (by decide)) (hw 3 (by decide))
    (hedges 2 (by decide)) a3
  have a1 := old_backward s (1 : Fin 16) (R 1) (R 2)
    (hw 1 (by decide)) (hw 2 (by decide))
    (hedges 1 (by decide)) a2
  have a0 := old_backward s (0 : Fin 16) (R 0) (R 1)
    (hw 0 (by decide)) (hw 1 (by decide))
    (hedges 0 (by decide)) a1
  intro t
  have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 ∨ t.val=3 ∨ t.val=4 ∨ t.val=5 ∨ t.val=6 ∨ t.val=7 ∨ t.val=8 ∨ t.val=9 ∨ t.val=10 ∨ t.val=11 ∨ t.val=12 ∨ t.val=13 ∨ t.val=14 ∨ t.val=15 := by omega
  rcases ht with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht
  · rw [ht]; exact a0
  · rw [ht]; exact a1
  · rw [ht]; exact a2
  · rw [ht]; exact a3
  · rw [ht]; exact a4
  · rw [ht]; exact a5
  · rw [ht]; exact a6
  · rw [ht]; exact a7
  · rw [ht]; exact a8
  · rw [ht]; exact a9
  · rw [ht]; exact a10
  · rw [ht]; exact a11
  · rw [ht]; exact a12
  · rw [ht]; exact a13
  · rw [ht]; exact a14
  · rw [ht]; exact a15

private theorem inspectedWidth_le_three (t : Nat) : inspectedWidth t≤3 := by
  by_cases h8 : t<8
  · simp only [inspectedWidth,if_pos h8]
    omega
  · by_cases h16 : t<16
    · simp only [inspectedWidth,if_neg h8,if_pos h16]
      omega
    · by_cases h23 : t<23
      · simp only [inspectedWidth,if_neg h8,if_neg h16,if_pos h23]
        omega
      · simp only [inspectedWidth,if_neg h8,if_neg h16,if_neg h23]
        omega

private theorem prefix_geometry :
    ∀ s : Fin 3, ∀ t : Fin 23,
      (rightFrameAt t.val s.val).targetLeft.length+
        inspectedWidth (t.val+1)=inspectedWidth t.val := by
  decide +kernel

private theorem phase_checked (s : Fin 3) (t : Fin 23) :
    phaseCheck s.val t.val=true := by
  have hs : s.val=0 ∨ s.val=1 ∨ s.val=2 := by omega
  rcases hs with hs|hs|hs
  · rw [hs]; exact cut0_checked t
  · rw [hs]; exact cut1_checked t
  · rw [hs]; exact cut2_checked t

private theorem three_cells (Q : List Nat) (h : 3≤Q.length) :
    ∃ x y z T, Q=x::y::z::T := by
  cases Q with
  | nil => simp at h
  | cons x A =>
    cases A with
    | nil => simp at h
    | cons y B =>
      cases B with
      | nil => simp at h
      | cons z T => exact ⟨x,y,z,T,rfl⟩

private theorem source_prefix_mem (s : Fin 3) (t : Fin 23)
    (Q : List Nat) (hQ : 3≤Q.length) (hb : bounded Q)
    (hbase : t.val<16 →
      Q.take (RightRootSixteen.inspectedWidth t.val)∈
        RightRootSixteen.admissible s.val t.val) :
    Q.take (inspectedWidth t.val)∈sourcePrefixes s.val t.val := by
  obtain ⟨x,y,z,T,hform⟩ := three_cells Q hQ
  have hx : x≤18 := hb x (by rw [hform]; simp)
  have hy : y≤18 := hb y (by rw [hform]; simp)
  have hz : z≤18 := hb z (by rw [hform]; simp)
  by_cases ht16 : t.val<16
  · have ho := hbase ht16
    by_cases ht8 : t.val<8
    · have hn : inspectedWidth t.val=3 := by simp only [inspectedWidth,if_pos ht8]
      have hnold : RightRootSixteen.inspectedWidth t.val=2 := by
        simp only [RightRootSixteen.inspectedWidth,if_pos ht8]
      rw [hnold,hform] at ho
      rw [hn,hform]
      simp only [sourcePrefixes,if_pos ht16]
      apply List.mem_flatMap.mpr
      refine ⟨[x,y],ho,?_⟩
      exact List.mem_map.mpr ⟨z,List.mem_range.mpr (by omega),rfl⟩
    · have hn : inspectedWidth t.val=2 := by
        simp only [inspectedWidth,if_neg ht8,if_pos ht16]
      have hnold : RightRootSixteen.inspectedWidth t.val=1 := by
        simp only [RightRootSixteen.inspectedWidth,if_neg ht8,if_pos ht16]
      rw [hnold,hform] at ho
      rw [hn,hform]
      simp only [sourcePrefixes,if_pos ht16]
      apply List.mem_flatMap.mpr
      refine ⟨[x],ho,?_⟩
      exact List.mem_map.mpr ⟨y,List.mem_range.mpr (by omega),rfl⟩
  · have ht8 : ¬t.val<8 := by omega
    have hn : inspectedWidth t.val=1 := by
      simp only [inspectedWidth,if_neg ht8,if_neg ht16,if_pos t.isLt]
    rw [hn,hform]
    simp only [sourcePrefixes,if_neg ht16]
    exact List.mem_map.mpr ⟨x,List.mem_range.mpr (by omega),rfl⟩

private theorem actual_prefix_transport (s : Fin 3) (t : Fin 23)
    (Q Z : List Nat) (hQ : 3≤Q.length) (hZ : 3≤Z.length)
    (h : Accept (rightFrameAt t.val s.val) (word t.val s.val++Q)
      (word (t.val+1) s.val++Z)) :
    prefixFrame (rightFrameAt t.val s.val)
      (word t.val s.val++Q.take (inspectedWidth t.val))
      (exitCarry (Q.drop (inspectedWidth t.val)).reverse
        (rightFrameAt t.val s.val).highIn) =
      targetBulk s.val t.val++Z.take (inspectedWidth (t.val+1)) := by
  have hnQ : inspectedWidth t.val≤Q.length :=
    Nat.le_trans (inspectedWidth_le_three _) hQ
  have hnZ : inspectedWidth (t.val+1)≤Z.length :=
    Nat.le_trans (inspectedWidth_le_three _) hZ
  have hwQ : (word t.val s.val).length=3 := rfl
  have hwZ : (word (t.val+1) s.val).length=3 := rfl
  have hlen :
      (targetBulk s.val t.val++Z.take (inspectedWidth (t.val+1))).length =
      (word t.val s.val++Q.take (inspectedWidth t.val)).length := by
    simp only [targetBulk,RightRootSixteen.targetBulk,List.length_append,List.length_take,hwQ,hwZ,
      Nat.min_eq_left hnQ,Nat.min_eq_left hnZ]
    have hg := prefix_geometry s t
    omega
  have hsource :
      (word t.val s.val++Q.take (inspectedWidth t.val))++
        Q.drop (inspectedWidth t.val)=word t.val s.val++Q := by
    rw [List.append_assoc,List.take_append_drop]
  have htarget :
      (rightFrameAt t.val s.val).targetLeft++
        (word (t.val+1) s.val++Z)++(rightFrameAt t.val s.val).targetRight =
      (targetBulk s.val t.val++Z.take (inspectedWidth (t.val+1)))++
        (Z.drop (inspectedWidth (t.val+1))++(rightFrameAt t.val s.val).targetRight) := by
    calc
      _ = (rightFrameAt t.val s.val).targetLeft++
          (word (t.val+1) s.val++
            (Z.take (inspectedWidth (t.val+1))++Z.drop (inspectedWidth (t.val+1))))++
          (rightFrameAt t.val s.val).targetRight := by rw [List.take_append_drop]
      _ = _ := by simp only [targetBulk,RightRootSixteen.targetBulk,List.append_assoc]
  have hp := take_window_prefix (rightFrameAt t.val s.val)
    (word t.val s.val++Q.take (inspectedWidth t.val))
    (Q.drop (inspectedWidth t.val))
  rw [hsource,h.2.2.1,htarget,←hlen,List.take_left] at hp
  exact hp.symm

private theorem actual_backward (s : Fin 3) (t : Fin 23)
    (Q Z : List Nat) (hQ : 3≤Q.length) (hZ : 3≤Z.length)
    (h : Accept (rightFrameAt t.val s.val) (word t.val s.val++Q)
      (word (t.val+1) s.val++Z))
    (hbase : t.val<16 →
      Q.take (RightRootSixteen.inspectedWidth t.val)∈
        RightRootSixteen.admissible s.val t.val)
    (hnext : Z.take (inspectedWidth (t.val+1))∈admissible s.val (t.val+1)) :
    Q.take (inspectedWidth t.val)∈admissible s.val t.val := by
  let b := exitCarry (Q.drop (inspectedWidth t.val)).reverse
    (rightFrameAt t.val s.val).highIn
  have bounds : bounded Q := by
    intro x hx
    exact h.1 x (List.mem_append_right _ hx)
  have hdrop : bounded (Q.drop (inspectedWidth t.val)).reverse := by
    intro x hx
    have hm := List.mem_append_right (Q.take (inspectedWidth t.val))
      (List.mem_reverse.mp hx)
    rw [List.take_append_drop] at hm
    exact bounds x hm
  have hf : (rightFrameAt t.val s.val).highIn≤1 :=
    (Dynamics.right_shape (fun u=>tile u s.val) t.val).highIn
  have hb : b≤1 := exit_bound _ _ hf hdrop
  have he :
      prefixFrame (rightFrameAt t.val s.val)
        (word t.val s.val++Q.take (inspectedWidth t.val)) b =
      targetBulk s.val t.val++Z.take (inspectedWidth (t.val+1)) :=
    actual_prefix_transport s t Q Z hQ hZ h
  have hs : StepAdmissible s.val t.val (Q.take (inspectedWidth t.val)) b := by
    unfold StepAdmissible
    dsimp only
    rw [he]
    exact ⟨by rw [List.take_left],by simpa only [List.drop_left] using hnext⟩
  have hp := source_prefix_mem s t Q hQ bounds hbase
  have hc : ∀ P∈sourcePrefixes s.val t.val, ∀ b∈([0,1] : List Nat),
      StepAdmissible s.val t.val P b → P∈admissible s.val t.val := by
    simpa only [phaseCheck,List.all_eq_true,decide_eq_true_eq]
      using phase_checked s t
  have hbmem : b∈([0,1] : List Nat) := by
    have hcases : b=0 ∨ b=1 := by omega
    rcases hcases with he|he <;> simp [he]
  exact hc _ hp b hbmem hs

/-- The same successive physical rows satisfy the new prefix restriction.
The old sixteen-edge facts enter only through their checked transport lemma. -/
theorem root_triple_of_twenty_three_edges (s : Fin 3) (R : Nat → List Nat)
    (hwidth : ∀ t, t≤23 → 3≤(R t).length)
    (hedges : ∀ t, t<23 → Accept (rightFrameAt t s.val) (word t s.val++R t)
      (word (t+1) s.val++R (t+1))) :
    (R 0).take 3∈rootTriples s.val := by
  have hb := old_prefixes s R hwidth hedges
  have a23 : (R 23).take (inspectedWidth 23)∈admissible s.val 23 := by
    simp [inspectedWidth,admissible]
  have a22 := actual_backward s (22 : Fin 23) (R 22) (R 23)
    (hwidth 22 (by decide)) (hwidth 23 (by decide))
    (hedges 22 (by decide)) (fun ht=>hb ⟨22,ht⟩) a23
  have a21 := actual_backward s (21 : Fin 23) (R 21) (R 22)
    (hwidth 21 (by decide)) (hwidth 22 (by decide))
    (hedges 21 (by decide)) (fun ht=>hb ⟨21,ht⟩) a22
  have a20 := actual_backward s (20 : Fin 23) (R 20) (R 21)
    (hwidth 20 (by decide)) (hwidth 21 (by decide))
    (hedges 20 (by decide)) (fun ht=>hb ⟨20,ht⟩) a21
  have a19 := actual_backward s (19 : Fin 23) (R 19) (R 20)
    (hwidth 19 (by decide)) (hwidth 20 (by decide))
    (hedges 19 (by decide)) (fun ht=>hb ⟨19,ht⟩) a20
  have a18 := actual_backward s (18 : Fin 23) (R 18) (R 19)
    (hwidth 18 (by decide)) (hwidth 19 (by decide))
    (hedges 18 (by decide)) (fun ht=>hb ⟨18,ht⟩) a19
  have a17 := actual_backward s (17 : Fin 23) (R 17) (R 18)
    (hwidth 17 (by decide)) (hwidth 18 (by decide))
    (hedges 17 (by decide)) (fun ht=>hb ⟨17,ht⟩) a18
  have a16 := actual_backward s (16 : Fin 23) (R 16) (R 17)
    (hwidth 16 (by decide)) (hwidth 17 (by decide))
    (hedges 16 (by decide)) (fun ht=>hb ⟨16,ht⟩) a17
  have a15 := actual_backward s (15 : Fin 23) (R 15) (R 16)
    (hwidth 15 (by decide)) (hwidth 16 (by decide))
    (hedges 15 (by decide)) (fun ht=>hb ⟨15,ht⟩) a16
  have a14 := actual_backward s (14 : Fin 23) (R 14) (R 15)
    (hwidth 14 (by decide)) (hwidth 15 (by decide))
    (hedges 14 (by decide)) (fun ht=>hb ⟨14,ht⟩) a15
  have a13 := actual_backward s (13 : Fin 23) (R 13) (R 14)
    (hwidth 13 (by decide)) (hwidth 14 (by decide))
    (hedges 13 (by decide)) (fun ht=>hb ⟨13,ht⟩) a14
  have a12 := actual_backward s (12 : Fin 23) (R 12) (R 13)
    (hwidth 12 (by decide)) (hwidth 13 (by decide))
    (hedges 12 (by decide)) (fun ht=>hb ⟨12,ht⟩) a13
  have a11 := actual_backward s (11 : Fin 23) (R 11) (R 12)
    (hwidth 11 (by decide)) (hwidth 12 (by decide))
    (hedges 11 (by decide)) (fun ht=>hb ⟨11,ht⟩) a12
  have a10 := actual_backward s (10 : Fin 23) (R 10) (R 11)
    (hwidth 10 (by decide)) (hwidth 11 (by decide))
    (hedges 10 (by decide)) (fun ht=>hb ⟨10,ht⟩) a11
  have a9 := actual_backward s (9 : Fin 23) (R 9) (R 10)
    (hwidth 9 (by decide)) (hwidth 10 (by decide))
    (hedges 9 (by decide)) (fun ht=>hb ⟨9,ht⟩) a10
  have a8 := actual_backward s (8 : Fin 23) (R 8) (R 9)
    (hwidth 8 (by decide)) (hwidth 9 (by decide))
    (hedges 8 (by decide)) (fun ht=>hb ⟨8,ht⟩) a9
  have a7 := actual_backward s (7 : Fin 23) (R 7) (R 8)
    (hwidth 7 (by decide)) (hwidth 8 (by decide))
    (hedges 7 (by decide)) (fun ht=>hb ⟨7,ht⟩) a8
  have a6 := actual_backward s (6 : Fin 23) (R 6) (R 7)
    (hwidth 6 (by decide)) (hwidth 7 (by decide))
    (hedges 6 (by decide)) (fun ht=>hb ⟨6,ht⟩) a7
  have a5 := actual_backward s (5 : Fin 23) (R 5) (R 6)
    (hwidth 5 (by decide)) (hwidth 6 (by decide))
    (hedges 5 (by decide)) (fun ht=>hb ⟨5,ht⟩) a6
  have a4 := actual_backward s (4 : Fin 23) (R 4) (R 5)
    (hwidth 4 (by decide)) (hwidth 5 (by decide))
    (hedges 4 (by decide)) (fun ht=>hb ⟨4,ht⟩) a5
  have a3 := actual_backward s (3 : Fin 23) (R 3) (R 4)
    (hwidth 3 (by decide)) (hwidth 4 (by decide))
    (hedges 3 (by decide)) (fun ht=>hb ⟨3,ht⟩) a4
  have a2 := actual_backward s (2 : Fin 23) (R 2) (R 3)
    (hwidth 2 (by decide)) (hwidth 3 (by decide))
    (hedges 2 (by decide)) (fun ht=>hb ⟨2,ht⟩) a3
  have a1 := actual_backward s (1 : Fin 23) (R 1) (R 2)
    (hwidth 1 (by decide)) (hwidth 2 (by decide))
    (hedges 1 (by decide)) (fun ht=>hb ⟨1,ht⟩) a2
  have a0 := actual_backward s (0 : Fin 23) (R 0) (R 1)
    (hwidth 0 (by decide)) (hwidth 1 (by decide))
    (hedges 0 (by decide)) (fun ht=>hb ⟨0,ht⟩) a1
  change (R 0).take 3∈rootTriples s.val at a0
  exact a0

/-- Original complete684 cap implication, at every spatial cut and every
root width at least three. No additional width or temporal premise is supplied. -/
theorem returning_right_root_triple684 (s : Fin 3) (R : Nat → List Nat)
    (x y z : Nat) (T : List Nat) (hz : R 0=x::y::z::T)
    (h : RightCaps 684 (fun t=>tile t s.val) R) :
    [x,y,z]∈rootTriples s.val := by
  have hw : ∀ t, t≤23 → 3≤(R t).length := by
    intro t ht
    have he := Dynamics.right_caps_constant_width 684 (fun u=>tile u s.val)
      (fun _=>rfl) R h t (by omega)
    rw [he,hz]
    simp
  have he : ∀ t, t<23 → Accept (rightFrameAt t s.val) (word t s.val++R t)
      (word (t+1) s.val++R (t+1)) := by
    intro t ht
    have ha := h t (by omega)
    have hm : (t+1)%684=t+1 := Nat.mod_eq_of_lt (by omega)
    change Accept (rightFrameAt t s.val) (word t s.val++R t)
      (word (t+1) s.val++R ((t+1)%684)) at ha
    simpa only [hm] using ha
  have hr := root_triple_of_twenty_three_edges s R hw he
  rw [hz] at hr
  exact hr

/-- At cut1, two three-residue families contain every possible root prefix. -/
theorem returning_cut1_root_triple684 (R : Nat → List Nat)
    (x y z : Nat) (T : List Nat) (hz : R 0=x::y::z::T)
    (h : RightCaps 684 (fun t=>tile t 1) R) :
    ((x=4 ∨ x=13) ∧ (y=3 ∨ y=12) ∧ (z=2 ∨ z=11)) ∨
      ((x=8 ∨ x=17) ∧ (y=4 ∨ y=13) ∧ (z=6 ∨ z=15)) := by
  have hr := returning_right_root_triple684 (1 : Fin 3) R x y z T hz h
  change [x,y,z]∈[[4,3,2],[4,3,11],[4,12,2],[4,12,11],[8,4,6],[8,4,15],[8,13,6],[8,13,15],[13,3,2],[13,3,11],[13,12,2],[13,12,11],[17,4,6],[17,4,15],[17,13,6],[17,13,15]] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,
    and_true] at hr
  omega

theorem checked_right_root_triple684 (s : Fin 3) (left right : List (List Nat))
    (h : capsB 684 (fun t=>tile t s.val) left right=true)
    (x y z : Nat) (T : List Nat) (hz : right.getD 0 []=x::y::z::T) :
    [x,y,z]∈rootTriples s.val :=
  returning_right_root_triple684 s (fun t=>right.getD t []) x y z T hz
    (capsB_sound 684 (fun t=>tile t s.val) left right h).2

#print axioms prefix_geometry
#print axioms root_triple_of_twenty_three_edges
#print axioms returning_right_root_triple684
#print axioms returning_cut1_root_triple684
#print axioms checked_right_root_triple684
end PeriodicCapReturn.RightRootTwentyThree
