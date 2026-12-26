import P196.Boundaries.UniformCaps.UniformCapGluing.RightPeriodSplit
import P196.Boundaries.Seam228.RootSuffixCarry.RootTwoGate
import P196.Boundaries.Seam76.LiteralBridge.TerminalRightEnd

/-! Uniform-six consumers of the existing physical terminal and suffix proofs.
TerminalRightEnd supplies the old terminal4-or13 alternative; the actual
227-to0 window removes13. RootTwoGate.check0/check1/check2 and the public
Bridge.even_step/odd_step supply the penultimate alphabet without new finite
tables. Frame extraction follows the already checked neutral/spatial-three
adapters, keeping the present actual collars and independent binary inlets.
No neutral-nine assumption, constant width or cap-only exit equality is used. -/
namespace N76RightTerminalSuffix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def fullRow (R : Nat → List Nat) (rotation t : Nat) : List Nat :=
  [sixValue rotation t,sixValue rotation t]++R t

private theorem carry_binary (rotation t : Nat) : sixCarry rotation t≤1 := by
  have hb := six_bound rotation t
  unfold sixCarry
  omega

private theorem opening_edge (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (t : Nat) (ht : t<3) :
    Accept (rightFrame (tableFrame t) (sixCarry rotation t)
      (sixDigit rotation t) (sixValue rotation (t+1)))
      (fullRow R rotation t) (fullRow R rotation (t+1)) := by
  have h76 : t<76 := by omega
  have hn : t+1<228 := by omega
  simpa only [fullRow,Nat.mod_eq_of_lt h76,Nat.mod_eq_of_lt hn] using
    h t (by omega)

private theorem even_window (t c d v : Nat) (X Z : List Nat)
    (ht : t=0 ∨ t=2) (hc : c≤1)
    (ha : Accept (rightFrame (tableFrame t) c d v) X Z) :
    window X c 1 [exitCarry X c] [d] [] =
      Z++[if t=0 then 5 else 2] := by
  have hb := exit_bound X c hc ha.1
  have he : exitCarry X c=0 ∨ exitCarry X c=1 := by omega
  rcases ht with rfl|rfl <;> rcases he with he|he
  all_goals simpa [frameWindow,rightFrame,frame0_eq,frame2_eq,f0,f2,he]
    using ha.2.2.1

private theorem odd_window_one (c d v : Nat) (X Z : List Nat)
    (hc : c≤1)
    (ha : Accept (rightFrame (tableFrame 1) c d v) X Z) :
    window X c 0 [5+exitCarry X c] [] [5] = Z++[10] := by
  have hb := exit_bound X c hc ha.1
  have he : exitCarry X c=0 ∨ exitCarry X c=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,rightFrame,frame1_eq,f1,he] using ha.2.2.1

private def closingFrame (c v : Nat) : CapFrame :=
  ⟨c,0,1,[2],[],[2],true,true,[3],[],[2],true,true,[v],[]⟩

private theorem closing_frame_eq (c d v : Nat) :
    rightFrame (tableFrame 75) c d v=closingFrame c v := by
  rfl

private theorem opening_terminal_fields (c d v : Nat) (hc : c≤1) :
    TerminalRightEnd.Fields (rightFrame (tableFrame 0) c d v) d d := by
  exact ⟨hc,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The actual terminal root cell is4. The additional exit conclusion is
for the complete preceding source including its real two-cell collar. -/
theorem right228_root_terminal_four (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (P : List Nat) (a : Nat)
    (hroot : R 0=P++[a]) :
    a=4 ∧ exitCarry
      ([sixValue rotation 227,sixValue rotation 227]++R 227)
      (sixCarry rotation 227)=0 := by
  let X := fullRow R rotation 227
  let u := sixValue rotation 0
  have hs := h 227 (by decide)
  change Accept (rightFrame (tableFrame 75) (sixCarry rotation 227)
    (sixDigit rotation 227) u) X (fullRow R rotation 0) at hs
  rw [closing_frame_eq] at hs
  have hb := exit_bound X (sixCarry rotation 227) (carry_binary rotation 227) hs.1
  have he : exitCarry X (sixCarry rotation 227)=0 ∨
      exitCarry X (sixCarry rotation 227)=1 := by omega
  have hw : window X (sixCarry rotation 227) 0
      [2+exitCarry X (sixCarry rotation 227)] [] [2] =
      ([u,u,u]++P)++[a] := by
    have hw := hs.2.2.1
    rcases he with he|he
    all_goals simpa [frameWindow,closingFrame,fullRow,hroot,u,he,List.append_assoc]
      using hw
  rw [odd_window] at hw
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw
  simp only [List.getLastD_concat] at hlast
  have h0 : Accept (rightFrame (tableFrame 0) (sixCarry rotation 0)
      (sixDigit rotation 0) (sixValue rotation 1))
      (([u,u]++P)++[a]) (fullRow R rotation 1) := by
    simpa only [fullRow,hroot,u,List.append_assoc] using
      opening_edge R rotation h 0 (by decide)
  have ht := TerminalRightEnd.last_coefficient _
    (sixDigit rotation 0) (sixDigit rotation 0)
    (opening_terminal_fields _ _ _ (carry_binary rotation 0))
    ([u,u]++P) (fullRow R rotation 1) a h0
  constructor
  · rcases ht with ht|ht <;> omega
  · change exitCarry X (sixCarry rotation 227)=0
    rcases ht with ht|ht <;> omega

/-- Reuse the three accepted suffix certificates with the actual first
three full windows. Each row retains its own collar, inlet and prefix exit. -/
theorem right228_root_penultimate_options (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (P : List Nat) (x a : Nat)
    (hroot : R 0=P++[x,a]) : x=1 ∨ x=10 := by
  by_cases hgood : x=1 ∨ x=10
  · exact hgood
  apply False.elim
  have h0 := opening_edge R rotation h 0 (by decide)
  have h1 := opening_edge R rotation h 1 (by decide)
  have h2 := opening_edge R rotation h 2 (by decide)
  have hx : x≤18 := h0.1 x (by simp [fullRow,hroot])
  let xf : Fin 19 := ⟨x,by omega⟩
  have ha4 := (right228_root_terminal_four R rotation h (P++[x]) a
    (by simpa only [List.append_assoc,List.singleton_append] using hroot)).1
  subst a
  have hp0 : fullRow R rotation 0 =
      ([sixValue rotation 0,sixValue rotation 0]++P)++[x,4] := by
    simp only [fullRow,hroot,List.append_assoc]
  have hw0 := even_window 0 (sixCarry rotation 0) (sixDigit rotation 0)
    (sixValue rotation 1) (fullRow R rotation 0) (fullRow R rotation 1)
    (Or.inl rfl) (carry_binary rotation 0) h0
  rw [hp0] at hw0
  have hb0 : bounded (([sixValue rotation 0,sixValue rotation 0]++P)++[x,4]) := by
    rw [←hp0]
    exact h0.1
  have ht1 := even_step ([sixValue rotation 0,sixValue rotation 0]++P)
    [x,4] (fullRow R rotation 1) (sixCarry rotation 0) 1 0 (sixDigit rotation 0) 5
    (carry_binary rotation 0) hb0 (by simp)
    (by simpa only [Nat.zero_add,ite_true] using hw0)
    RootTwoGate.bad1 (fun c => RootTwoGate.check0 xf c hgood)
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hc1 := RootTwoGate.check1 S hS
  have hw1 := odd_window_one (sixCarry rotation 1) (sixDigit rotation 1)
    (sixValue rotation 2) (fullRow R rotation 1) (fullRow R rotation 2)
    (carry_binary rotation 1) h1
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by rw [←hX1]; exact h1.1
  have ht2 := odd_step P1 S (fullRow R rotation 2) (sixCarry rotation 1) 5
    (carry_binary rotation 1) hb1 hw1 RootTwoGate.bad2 hc1.2
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := RootTwoGate.check2 S hS
  have hw2 := even_window 2 (sixCarry rotation 2) (sixDigit rotation 2)
    (sixValue rotation 3) (fullRow R rotation 2) (fullRow R rotation 3)
    (Or.inr rfl) (carry_binary rotation 2) h2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by rw [←hX2]; exact h2.1
  have ht3 := even_step P2 S (fullRow R rotation 3) (sixCarry rotation 2) 1 0
    (sixDigit rotation 2) 2 (carry_binary rotation 2) hb2 hc2.1
    (by simpa only [Nat.zero_add,ite_false] using hw2) RootTwoGate.bad3 hc2.2
  obtain ⟨S,hS,_,_⟩ := ht3
  exact List.not_mem_nil hS

#print axioms right228_root_terminal_four
#print axioms right228_root_penultimate_options
end N76RightTerminalSuffix
