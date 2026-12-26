import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightRootSixteen.Cut0
import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightRootSixteen.Cut1
import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightRootSixteen.Cut2

/-! Necessary first-two-cell domains for complete spatial-three RIGHT caps.
All sixteen physical edges share their actual successive rows. The remaining
word is arbitrary and supplies its own reverse carry at each edge. Root width
at least two is explicit; all later widths follow from the accepted theorem.
No shorter row period, freely chosen carry, or full-root census is assumed. -/
namespace PeriodicCapReturn.RightRootSixteen
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228SpatialThreeBulk

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

private theorem inspectedWidth_le_two (t : Nat) : inspectedWidth t≤2 := by
  by_cases h8 : t<8
  · simp only [inspectedWidth,if_pos h8]
    omega
  · by_cases h16 : t<16
    · simp only [inspectedWidth,if_neg h8,if_pos h16]
      omega
    · simp only [inspectedWidth,if_neg h8,if_neg h16]
      omega

/- Actual target-prefix lengths consume one inspected cell at edges7,15. -/
private theorem prefix_geometry :
    ∀ s : Fin 3, ∀ t : Fin 16,
      (rightFrameAt t.val s.val).targetLeft.length+
        inspectedWidth (t.val+1)=inspectedWidth t.val := by
  decide +kernel

private theorem backward_checked (s : Fin 3) (t : Fin 16) :
    Backward s.val t.val := by
  have hs : s.val=0 ∨ s.val=1 ∨ s.val=2 := by omega
  rcases hs with hs|hs|hs
  · rw [hs]; exact cut0_checked t
  · rw [hs]; exact cut1_checked t
  · rw [hs]; exact cut2_checked t

private theorem two_cells (Q : List Nat) (h : 2≤Q.length) :
    ∃ x y T, Q=x::y::T := by
  cases Q with
  | nil => simp at h
  | cons x A =>
    cases A with
    | nil => simp at h
    | cons y T => exact ⟨x,y,T,rfl⟩

/-- Exact transport of the inspected prefix, with the original target-side
border and the actual reverse carry of the unenumerated suffix. -/
private theorem actual_prefix_transport (s : Fin 3) (t : Fin 16)
    (Q Z : List Nat) (hQ : 2≤Q.length) (hZ : 2≤Z.length)
    (h : Accept (rightFrameAt t.val s.val) (word t.val s.val++Q)
      (word (t.val+1) s.val++Z)) :
    prefixFrame (rightFrameAt t.val s.val)
      (word t.val s.val++Q.take (inspectedWidth t.val))
      (exitCarry (Q.drop (inspectedWidth t.val)).reverse
        (rightFrameAt t.val s.val).highIn) =
      targetBulk s.val t.val++Z.take (inspectedWidth (t.val+1)) := by
  have hnQ : inspectedWidth t.val≤Q.length :=
    Nat.le_trans (inspectedWidth_le_two _) hQ
  have hnZ : inspectedWidth (t.val+1)≤Z.length :=
    Nat.le_trans (inspectedWidth_le_two _) hZ
  have hwQ : (word t.val s.val).length=3 := rfl
  have hwZ : (word (t.val+1) s.val).length=3 := rfl
  have hlen :
      (targetBulk s.val t.val++Z.take (inspectedWidth (t.val+1))).length =
      (word t.val s.val++Q.take (inspectedWidth t.val)).length := by
    simp only [targetBulk,List.length_append,List.length_take,hwQ,hwZ,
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
      _ = _ := by simp only [targetBulk,List.append_assoc]
  have hp := take_window_prefix (rightFrameAt t.val s.val)
    (word t.val s.val++Q.take (inspectedWidth t.val))
    (Q.drop (inspectedWidth t.val))
  rw [hsource,h.2.2.1,htarget,←hlen,List.take_left] at hp
  exact hp.symm

private theorem actual_backward (s : Fin 3) (t : Fin 16)
    (Q Z : List Nat) (hQ : 2≤Q.length) (hZ : 2≤Z.length)
    (h : Accept (rightFrameAt t.val s.val) (word t.val s.val++Q)
      (word (t.val+1) s.val++Z))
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
  obtain ⟨x,y,T,hform⟩ := two_cells Q hQ
  have hx : x≤18 := bounds x (by rw [hform]; simp)
  have hy : y≤18 := bounds y (by rw [hform]; simp)
  have hc := backward_checked s t
  by_cases ht : t.val<8
  · have hn : inspectedWidth t.val=2 := by simp only [inspectedWidth,if_pos ht]
    have htake : Q.take (inspectedWidth t.val)=[x,y] := by rw [hn,hform]; rfl
    rw [htake] at hs ⊢
    simp only [Backward,if_pos ht] at hc
    exact hc ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨b,by omega⟩ hs
  · have hn : inspectedWidth t.val=1 := by
      simp only [inspectedWidth,if_neg ht,if_pos t.isLt]
    have htake : Q.take (inspectedWidth t.val)=[x] := by rw [hn,hform]; rfl
    rw [htake] at hs ⊢
    simp only [Backward,if_neg ht] at hc
    exact hc ⟨x,by omega⟩ ⟨b,by omega⟩ hs

/-- The first sixteen actual edges imply the listed root pair. Only the
unexamined suffix is abstracted, by its own bounded reverse carry. -/
theorem root_pair_of_sixteen_edges (s : Fin 3) (R : Nat → List Nat)
    (hwidth : ∀ t, t≤16 → 2≤(R t).length)
    (hedges : ∀ t, t<16 → Accept (rightFrameAt t s.val) (word t s.val++R t)
      (word (t+1) s.val++R (t+1))) :
    (R 0).take 2∈rootPairs s.val := by
  have a16 : (R 16).take (inspectedWidth 16)∈admissible s.val 16 := by
    simp [inspectedWidth,admissible]
  have a15 := actual_backward s (15 : Fin 16) (R 15) (R 16)
    (hwidth 15 (by decide)) (hwidth 16 (by decide))
    (hedges 15 (by decide)) a16
  have a14 := actual_backward s (14 : Fin 16) (R 14) (R 15)
    (hwidth 14 (by decide)) (hwidth 15 (by decide))
    (hedges 14 (by decide)) a15
  have a13 := actual_backward s (13 : Fin 16) (R 13) (R 14)
    (hwidth 13 (by decide)) (hwidth 14 (by decide))
    (hedges 13 (by decide)) a14
  have a12 := actual_backward s (12 : Fin 16) (R 12) (R 13)
    (hwidth 12 (by decide)) (hwidth 13 (by decide))
    (hedges 12 (by decide)) a13
  have a11 := actual_backward s (11 : Fin 16) (R 11) (R 12)
    (hwidth 11 (by decide)) (hwidth 12 (by decide))
    (hedges 11 (by decide)) a12
  have a10 := actual_backward s (10 : Fin 16) (R 10) (R 11)
    (hwidth 10 (by decide)) (hwidth 11 (by decide))
    (hedges 10 (by decide)) a11
  have a9 := actual_backward s (9 : Fin 16) (R 9) (R 10)
    (hwidth 9 (by decide)) (hwidth 10 (by decide))
    (hedges 9 (by decide)) a10
  have a8 := actual_backward s (8 : Fin 16) (R 8) (R 9)
    (hwidth 8 (by decide)) (hwidth 9 (by decide))
    (hedges 8 (by decide)) a9
  have a7 := actual_backward s (7 : Fin 16) (R 7) (R 8)
    (hwidth 7 (by decide)) (hwidth 8 (by decide))
    (hedges 7 (by decide)) a8
  have a6 := actual_backward s (6 : Fin 16) (R 6) (R 7)
    (hwidth 6 (by decide)) (hwidth 7 (by decide))
    (hedges 6 (by decide)) a7
  have a5 := actual_backward s (5 : Fin 16) (R 5) (R 6)
    (hwidth 5 (by decide)) (hwidth 6 (by decide))
    (hedges 5 (by decide)) a6
  have a4 := actual_backward s (4 : Fin 16) (R 4) (R 5)
    (hwidth 4 (by decide)) (hwidth 5 (by decide))
    (hedges 4 (by decide)) a5
  have a3 := actual_backward s (3 : Fin 16) (R 3) (R 4)
    (hwidth 3 (by decide)) (hwidth 4 (by decide))
    (hedges 3 (by decide)) a4
  have a2 := actual_backward s (2 : Fin 16) (R 2) (R 3)
    (hwidth 2 (by decide)) (hwidth 3 (by decide))
    (hedges 2 (by decide)) a3
  have a1 := actual_backward s (1 : Fin 16) (R 1) (R 2)
    (hwidth 1 (by decide)) (hwidth 2 (by decide))
    (hedges 1 (by decide)) a2
  have a0 := actual_backward s (0 : Fin 16) (R 0) (R 1)
    (hwidth 0 (by decide)) (hwidth 1 (by decide))
    (hedges 0 (by decide)) a1
  change (R 0).take 2∈rootPairs s.val at a0
  exact a0

/-- Necessary two-cell domain for the original complete684 cap predicate.
There is no supplied constant-width premise: the accepted width theorem
derives every needed row length from the displayed two-cell root. -/
theorem returning_right_root_pair684 (s : Fin 3) (R : Nat → List Nat)
    (x y : Nat) (T : List Nat) (hz : R 0=x::y::T)
    (h : RightCaps 684 (fun t=>tile t s.val) R) :
    [x,y]∈rootPairs s.val := by
  have hw : ∀ t, t≤16 → 2≤(R t).length := by
    intro t ht
    have he := Dynamics.right_caps_constant_width 684 (fun u=>tile u s.val)
      (fun _=>rfl) R h t (by omega)
    rw [he,hz]
    simp
  have he : ∀ t, t<16 → Accept (rightFrameAt t s.val) (word t s.val++R t)
      (word (t+1) s.val++R (t+1)) := by
    intro t ht
    have ha := h t (by omega)
    have hm : (t+1)%684=t+1 := Nat.mod_eq_of_lt (by omega)
    change Accept (rightFrameAt t s.val) (word t s.val++R t)
      (word (t+1) s.val++R ((t+1)%684)) at ha
    simpa only [hm] using ha
  have hr := root_pair_of_sixteen_edges s R hw he
  rw [hz] at hr
  exact hr

/-- At spatial cut2 only four pairs remain, independently of all later
coefficients or of any proposed shorter return period. -/
theorem returning_cut2_root_pair684 (R : Nat → List Nat)
    (x y : Nat) (T : List Nat) (hz : R 0=x::y::T)
    (h : RightCaps 684 (fun t=>tile t 2) R) :
    (x=4 ∨ x=13) ∧ (y=6 ∨ y=15) := by
  have hr := returning_right_root_pair684 (2 : Fin 3) R x y T hz h
  change [x,y]∈[[4,6],[4,15],[13,6],[13,15]] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,
    and_true] at hr
  omega

theorem checked_right_root_pair684 (s : Fin 3) (left right : List (List Nat))
    (h : capsB 684 (fun t=>tile t s.val) left right=true)
    (x y : Nat) (T : List Nat) (hz : right.getD 0 []=x::y::T) :
    [x,y]∈rootPairs s.val :=
  returning_right_root_pair684 s (fun t=>right.getD t []) x y T hz
    (capsB_sound 684 (fun t=>tile t s.val) left right h).2

#print axioms prefix_geometry
#print axioms root_pair_of_sixteen_edges
#print axioms returning_right_root_pair684
#print axioms returning_cut2_root_pair684
#print axioms checked_right_root_pair684
end PeriodicCapReturn.RightRootSixteen
