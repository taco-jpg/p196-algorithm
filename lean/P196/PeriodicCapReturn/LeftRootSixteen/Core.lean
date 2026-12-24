import P196.PeriodicCapReturn.LeftRootSixteen.Certificate

/-! Physical soundness of the sixteen-edge LEFT prefix table.
Every omitted inlet below is the reverse-normalization exit of the same
actual remaining word, including the prescribed bulk. The original prefix
guard and target-left crop are retained. Width is derived for complete caps. -/
namespace PeriodicCapReturn.LeftRootSixteen
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge PeriodicCapGluing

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

private theorem prefix_geometry :
    ∀ t : Fin 16,
      (tableFrame (t.val%76)).targetLeft.length+
        inspectedWidth (t.val+1)=inspectedWidth t.val := by
  decide +kernel

private theorem two_cells (Q : List Nat) (h : 2≤Q.length) :
    ∃ x y T, Q=x::y::T := by
  cases Q with
  | nil => simp at h
  | cons x A =>
    cases A with
    | nil => simp at h
    | cons y T => exact ⟨x,y,T,rfl⟩

/-- The actual guard and exact leading window depend on the free suffix
through its actual reverse exit, with the prescribed bulk still inside it. -/
private theorem actual_prefix_data (W : Nat → ResetTile) (t : Fin 16)
    (Q Z : List Nat) (hQ : 2≤Q.length) (hZ : 2≤Z.length)
    (h : Accept (ResetTiles.leftFrameAt W t.val) (Q++(W t.val).word)
      (Z++(W (t.val+1)).word)) :
    let b := exitCarry (Q.drop (inspectedWidth t.val)++(W t.val).word).reverse
      (ResetTiles.leftFrameAt W t.val).highIn
    (if exitCarry (Q.take (inspectedWidth t.val)).reverse b=0
      then (tableFrame (t.val%76)).prefix0
      else (tableFrame (t.val%76)).prefix1)=true ∧
    prefixFrame (tableFrame (t.val%76)) (Q.take (inspectedWidth t.val)) b =
      (tableFrame (t.val%76)).targetLeft++
        Z.take (inspectedWidth (t.val+1)) := by
  dsimp only
  have hnQ : inspectedWidth t.val≤Q.length :=
    Nat.le_trans (inspectedWidth_le_two _) hQ
  have hnZ : inspectedWidth (t.val+1)≤Z.length :=
    Nat.le_trans (inspectedWidth_le_two _) hZ
  have hsource :
      Q.take (inspectedWidth t.val)++
        (Q.drop (inspectedWidth t.val)++(W t.val).word)=Q++(W t.val).word := by
    rw [←List.append_assoc,List.take_append_drop]
  have hg := h.2.1
  rw [←hsource,List.reverse_append,exit_append] at hg
  have hlen :
      ((ResetTiles.leftFrameAt W t.val).targetLeft++
        Z.take (inspectedWidth (t.val+1))).length =
      (Q.take (inspectedWidth t.val)).length := by
    simp only [List.length_append,List.length_take,Nat.min_eq_left hnQ,
      Nat.min_eq_left hnZ]
    exact prefix_geometry t
  have htarget :
      (ResetTiles.leftFrameAt W t.val).targetLeft++
        (Z++(W (t.val+1)).word)++(ResetTiles.leftFrameAt W t.val).targetRight =
      ((ResetTiles.leftFrameAt W t.val).targetLeft++
        Z.take (inspectedWidth (t.val+1)))++
        ((Z.drop (inspectedWidth (t.val+1))++(W (t.val+1)).word)++
          (ResetTiles.leftFrameAt W t.val).targetRight) := by
    calc
      _ = (ResetTiles.leftFrameAt W t.val).targetLeft++
          ((Z.take (inspectedWidth (t.val+1))++
            Z.drop (inspectedWidth (t.val+1)))++(W (t.val+1)).word)++
          (ResetTiles.leftFrameAt W t.val).targetRight := by
            rw [List.take_append_drop]
      _ = _ := by simp only [List.append_assoc]
  have hp := take_window_prefix (ResetTiles.leftFrameAt W t.val)
    (Q.take (inspectedWidth t.val))
    (Q.drop (inspectedWidth t.val)++(W t.val).word)
  rw [hsource,h.2.2.1,htarget,←hlen,List.take_left] at hp
  exact ⟨hg,hp.symm⟩

private theorem actual_backward (W : Nat → ResetTile) (t : Fin 16)
    (Q Z : List Nat) (hQ : 2≤Q.length) (hZ : 2≤Z.length)
    (h : Accept (ResetTiles.leftFrameAt W t.val) (Q++(W t.val).word)
      (Z++(W (t.val+1)).word))
    (hnext : Z.take (inspectedWidth (t.val+1))∈admissible (t.val+1)) :
    Q.take (inspectedWidth t.val)∈admissible t.val := by
  let b := exitCarry (Q.drop (inspectedWidth t.val)++(W t.val).word).reverse
    (ResetTiles.leftFrameAt W t.val).highIn
  have bounds : bounded Q := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hsource :
      Q.take (inspectedWidth t.val)++
        (Q.drop (inspectedWidth t.val)++(W t.val).word)=Q++(W t.val).word := by
    rw [←List.append_assoc,List.take_append_drop]
  have hdrop : bounded (Q.drop (inspectedWidth t.val)++(W t.val).word).reverse := by
    intro x hx
    have hm := List.mem_append_right (Q.take (inspectedWidth t.val))
      (List.mem_reverse.mp hx)
    rw [hsource] at hm
    exact h.1 x hm
  have hf : (ResetTiles.leftFrameAt W t.val).highIn≤1 :=
    (Dynamics.left_shape W t.val).highIn
  have hb : b≤1 := exit_bound _ _ hf hdrop
  have hp := actual_prefix_data W t Q Z hQ hZ h
  have hs : StepAdmissible t.val (Q.take (inspectedWidth t.val)) b := by
    unfold StepAdmissible
    dsimp only
    refine ⟨hp.1,?_,?_⟩
    · rw [hp.2,List.take_left]
    · rw [hp.2,List.drop_left]
      exact hnext
  obtain ⟨x,y,T,hform⟩ := two_cells Q hQ
  have hx : x≤18 := bounds x (by rw [hform]; simp)
  have hy : y≤18 := bounds y (by rw [hform]; simp)
  have hc := backward_checked t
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

/-- Necessary leading pair for sixteen consecutive full physical LEFT
edges. The final empty inspected prefix adds no artificial terminal test. -/
theorem root_pair_of_sixteen_edges (W : Nat → ResetTile) (P : Nat → List Nat)
    (hwidth : ∀ t, t≤16 → 2≤(P t).length)
    (hedges : ∀ t, t<16 → Accept (ResetTiles.leftFrameAt W t) (P t++(W t).word)
      (P (t+1)++(W (t+1)).word)) :
    (P 0).take 2∈rootPairs := by
  have a16 : (P 16).take (inspectedWidth 16)∈admissible 16 := by
    simp [inspectedWidth,admissible]
  have a15 := actual_backward W (15 : Fin 16) (P 15) (P 16)
    (hwidth 15 (by decide)) (hwidth 16 (by decide))
    (hedges 15 (by decide)) a16
  have a14 := actual_backward W (14 : Fin 16) (P 14) (P 15)
    (hwidth 14 (by decide)) (hwidth 15 (by decide))
    (hedges 14 (by decide)) a15
  have a13 := actual_backward W (13 : Fin 16) (P 13) (P 14)
    (hwidth 13 (by decide)) (hwidth 14 (by decide))
    (hedges 13 (by decide)) a14
  have a12 := actual_backward W (12 : Fin 16) (P 12) (P 13)
    (hwidth 12 (by decide)) (hwidth 13 (by decide))
    (hedges 12 (by decide)) a13
  have a11 := actual_backward W (11 : Fin 16) (P 11) (P 12)
    (hwidth 11 (by decide)) (hwidth 12 (by decide))
    (hedges 11 (by decide)) a12
  have a10 := actual_backward W (10 : Fin 16) (P 10) (P 11)
    (hwidth 10 (by decide)) (hwidth 11 (by decide))
    (hedges 10 (by decide)) a11
  have a9 := actual_backward W (9 : Fin 16) (P 9) (P 10)
    (hwidth 9 (by decide)) (hwidth 10 (by decide))
    (hedges 9 (by decide)) a10
  have a8 := actual_backward W (8 : Fin 16) (P 8) (P 9)
    (hwidth 8 (by decide)) (hwidth 9 (by decide))
    (hedges 8 (by decide)) a9
  have a7 := actual_backward W (7 : Fin 16) (P 7) (P 8)
    (hwidth 7 (by decide)) (hwidth 8 (by decide))
    (hedges 7 (by decide)) a8
  have a6 := actual_backward W (6 : Fin 16) (P 6) (P 7)
    (hwidth 6 (by decide)) (hwidth 7 (by decide))
    (hedges 6 (by decide)) a7
  have a5 := actual_backward W (5 : Fin 16) (P 5) (P 6)
    (hwidth 5 (by decide)) (hwidth 6 (by decide))
    (hedges 5 (by decide)) a6
  have a4 := actual_backward W (4 : Fin 16) (P 4) (P 5)
    (hwidth 4 (by decide)) (hwidth 5 (by decide))
    (hedges 4 (by decide)) a5
  have a3 := actual_backward W (3 : Fin 16) (P 3) (P 4)
    (hwidth 3 (by decide)) (hwidth 4 (by decide))
    (hedges 3 (by decide)) a4
  have a2 := actual_backward W (2 : Fin 16) (P 2) (P 3)
    (hwidth 2 (by decide)) (hwidth 3 (by decide))
    (hedges 2 (by decide)) a3
  have a1 := actual_backward W (1 : Fin 16) (P 1) (P 2)
    (hwidth 1 (by decide)) (hwidth 2 (by decide))
    (hedges 1 (by decide)) a2
  have a0 := actual_backward W (0 : Fin 16) (P 0) (P 1)
    (hwidth 0 (by decide)) (hwidth 1 (by decide))
    (hedges 0 (by decide)) a1
  change (P 0).take 2∈rootPairs at a0
  exact a0

/-- Complete original caps supply all sixteen edges. Constant free width
is a consequence of the accepted width theorem, not an extra cap premise. -/
theorem returning_left_root_pair (period : Nat) (hp : 16<period)
    (W : Nat → ResetTile)
    (hW : ∀ t, (W t).word.length=(W (t+1)).word.length)
    (P : Nat → List Nat) (h : LeftCaps period W P)
    (hroot : 2≤(P 0).length) :
    (P 0).take 2∈rootPairs := by
  have hw : ∀ t, t≤16 → 2≤(P t).length := by
    intro t ht
    have he := Dynamics.left_caps_constant_width period W hW P h t (by omega)
    rw [he]
    exact hroot
  have he : ∀ t, t<16 → Accept (ResetTiles.leftFrameAt W t) (P t++(W t).word)
      (P (t+1)++(W (t+1)).word) := by
    intro t ht
    have ha := h t (by omega)
    have hm : (t+1)%period=t+1 := Nat.mod_eq_of_lt (by omega)
    simpa only [hm] using ha
  exact root_pair_of_sixteen_edges W P hw he

#print axioms root_pair_of_sixteen_edges
#print axioms returning_left_root_pair
end PeriodicCapReturn.LeftRootSixteen
