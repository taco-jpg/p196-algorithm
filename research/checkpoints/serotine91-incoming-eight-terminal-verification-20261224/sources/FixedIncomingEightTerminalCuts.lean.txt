import Lean
import P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts

/-! Width-eight terminal refinements of eight retained incoming histories.
Accepted advance/walk definitions and forward-prefix theorem are reused. -/
namespace P196.Direct196Nongrowth.FixedIncomingEightTerminalCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
open FixedIncomingSevenLiftCuts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def extensionsEight (p : Word) : List Word :=
  (List.range 19).flatMap (fun a =>
    (List.range 19).map (fun b => p ++ [a,b]))

def liftedEight : List Word → List Word
  | [] => []
  | p :: ps => walk (extensionsEight p) ps

local macro "r91AcceptedAdvance" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts.advance_contains)).raw⟩

private theorem advance_contains
    (states : List Word) (s q p : Word)
    (hs : s ∈ states) (hf : ForwardAdmitted s q) (hp : q.take 6 = p) :
    q ∈ advance states p :=
  r91AcceptedAdvance states s q p hs hf hp

private theorem prefix_in_extensionsEight
    (q : Nat → Nat) (h6 : q 6 < 19) (h7 : q 7 < 19) :
    wordPrefix q 8 ∈ extensionsEight (wordPrefix q 6) := by
  apply List.mem_flatMap.mpr
  refine ⟨q 6,List.mem_range.mpr h6,?_⟩
  apply List.mem_map.mpr
  refine ⟨q 7,List.mem_range.mpr h7,?_⟩
  rfl

private theorem numeric_forward_admitted
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L)
    (hW : 8 ≤ W) (hL : 8 ≤ L) :
    ForwardAdmitted (wordPrefix (columnSum e W) 8)
      (wordPrefix (columnSum d L) 8) := by
  let q : Nat → Nat := columnSum e W
  have ha : Admissible W q := NormalizationBridge.canonical_admissible n e W he
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf hd
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix :
      wordPrefix (nextColumns q W) 8 = wordPrefix (columnSum d L) 8 := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
        nextColumns q W 3,nextColumns q W 4,nextColumns q W 5,
        nextColumns q W 6,nextColumns q W 7] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6,columnSum d L 7]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega),hagree 5 (by omega),
      hagree 6 (by omega),hagree 7 (by omega)]
  rw [← hprefix]
  exact actual_forward_admitted q W 8 ha hW

private theorem walk_contains_numeric
    (ps : List Word) (states : List Word) (n t : Nat)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ ps.length → 8 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      wordPrefix (columnSum (d (i+1)) (W (i+1))) 6 = ps[i]!)
    (hs : wordPrefix (columnSum (d 0) (W 0)) 8 ∈ states) :
    wordPrefix (columnSum (d ps.length) (W ps.length)) 8 ∈ walk states ps := by
  induction ps generalizing states t d W with
  | nil =>
      simpa only [List.length_nil,walk] using hs
  | cons p ps ih =>
      have hc0 := hc 0 (by simp)
      have hc1 := hc 1 (by simp)
      have hforward := numeric_forward_admitted
        (orbit n t) (d 0) (d 1) (W 0) (W 1)
        hc0 hc1 (hw 0 (by simp)) (hw 1 (by simp))
      have hprefix : (wordPrefix (columnSum (d 1) (W 1)) 8).take 6 = p := by
        change wordPrefix (columnSum (d 1) (W 1)) 6 = p
        simpa using hp 0 (by simp)
      have hs1 := advance_contains states
        (wordPrefix (columnSum (d 0) (W 0)) 8)
        (wordPrefix (columnSum (d 1) (W 1)) 8) p hs hforward hprefix
      have hcs : ∀ i : Nat, i ≤ ps.length →
          Canonical (orbit n ((t+1)+i)) (d (i+1)) (W (i+1)) := by
        intro i hi
        have hh := hc (i+1) (by simp only [List.length_cons]; omega)
        have heq : t+(i+1) = (t+1)+i := by omega
        simpa only [heq] using hh
      have hws : ∀ i : Nat, i ≤ ps.length → 8 ≤ W (i+1) := by
        intro i hi
        exact hw (i+1) (by simp only [List.length_cons]; omega)
      have hps : ∀ i : Nat, i < ps.length →
          wordPrefix (columnSum (d ((i+1)+1)) (W ((i+1)+1))) 6 = ps[i]! := by
        intro i hi
        simpa using hp (i+1) (by simp only [List.length_cons]; omega)
      have hh := ih (states := advance states p) (t := t+1)
        (d := fun i => d (i+1)) (W := fun i => W (i+1)) hcs hws hps hs1
      simpa only [List.length_cons,walk] using hh

theorem numeric_terminal_membership8
    (n t : Nat) (ps : List Word) (hne : ps ≠ [])
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i < ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i < ps.length → 8 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      wordPrefix (columnSum (d i) (W i)) 6 = ps[i]!) :
    wordPrefix (columnSum (d (ps.length-1)) (W (ps.length-1))) 8 ∈ liftedEight ps := by
  cases ps with
  | nil => exact False.elim (hne rfl)
  | cons p ps =>
      have hc0 := hc 0 (by simp)
      have hw0 := hw 0 (by simp)
      have ha := NormalizationBridge.canonical_admissible
        (orbit n (t+0)) (d 0) (W 0) hc0
      have hbound := ha.2.2.1 6 (by omega)
      have hbound7 := ha.2.2.1 7 (by omega)
      have hfirst : wordPrefix (columnSum (d 0) (W 0)) 6 = p := by
        simpa using hp 0 (by simp)
      have hs := prefix_in_extensionsEight (columnSum (d 0) (W 0)) (by omega) (by omega)
      rw [hfirst] at hs
      have hcs : ∀ i : Nat, i ≤ ps.length →
          Canonical (orbit n (t+i)) (d i) (W i) := by
        intro i hi
        exact hc i (by simp only [List.length_cons]; omega)
      have hws : ∀ i : Nat, i ≤ ps.length → 8 ≤ W i := by
        intro i hi
        exact hw i (by simp only [List.length_cons]; omega)
      have hps : ∀ i : Nat, i < ps.length →
          wordPrefix (columnSum (d (i+1)) (W (i+1))) 6 = ps[i]! := by
        intro i hi
        simpa using hp (i+1) (by simp only [List.length_cons]; omega)
      change wordPrefix (columnSum (d ps.length) (W ps.length)) 8 ∈
        walk (extensionsEight p) ps
      exact walk_contains_numeric ps (extensionsEight p) n t d W hcs hws hps hs


def terminalCases : List (List Word × List Nat) := [([[10,2,8,5,5,8],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9]),([[10,2,8,5,5,17],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9]),([[10,11,8,5,5,8],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9]),([[10,11,8,5,5,17],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9]),([[10,11,8,5,14,8],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9]),([[10,11,8,5,14,17],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9]),([[10,11,8,5,6,3],[1,3,10,13,11,9],[2,7,1,8,4,0],[4,14,2,16,8,0],[9,8,6,12,17,1],[18,16,13,5,15,4],[9,16,11,9,11,10],[10,6,9,2,2,3],[1,7,15,11,4,5]],[8,9,10,11,12,13]),([[10,11,8,5,15,3],[1,3,10,13,11,9],[2,7,1,8,4,0],[4,14,2,16,8,0],[9,8,6,12,17,1],[18,16,13,5,15,4],[9,16,11,9,11,10],[10,6,9,2,2,3],[1,7,15,11,4,5]],[8,9,10,11,12,13])]

def checkCase (row : List Word × List Nat) : Bool :=
  decide (row.1 ≠ [] ∧ row.1 ∈ FixedIncomingSevenLiftCuts.retainedHistories) &&
  (liftedEight row.1).all (fun w =>
    decide (w.length = 8 ∧ w[6]! ∈ row.2))

private theorem checked_history_0 :
    checkCase (([[10,2,8,5,5,8],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9])) = true := by
  decide

private theorem checked_history_1 :
    checkCase (([[10,2,8,5,5,17],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9])) = true := by
  decide

private theorem checked_history_2 :
    checkCase (([[10,11,8,5,5,8],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9])) = true := by
  decide

private theorem checked_history_3 :
    checkCase (([[10,11,8,5,5,17],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9])) = true := by
  decide

private theorem checked_history_4 :
    checkCase (([[10,11,8,5,14,8],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9])) = true := by
  decide

private theorem checked_history_5 :
    checkCase (([[10,11,8,5,14,17],[1,3,10,13,10,13],[2,7,1,8,2,8],[4,14,2,16,4,17],[9,8,6,12,10,14],[18,16,13,5,2,9],[9,16,11,9,7,12],[10,6,9,1,17,10],[1,7,15,10,9,9]],[0,1,2,3,4,6,7,8,9])) = true := by
  decide

private theorem checked_history_6 :
    checkCase (([[10,11,8,5,6,3],[1,3,10,13,11,9],[2,7,1,8,4,0],[4,14,2,16,8,0],[9,8,6,12,17,1],[18,16,13,5,15,4],[9,16,11,9,11,10],[10,6,9,2,2,3],[1,7,15,11,4,5]],[8,9,10,11,12,13])) = true := by
  decide

private theorem checked_history_7 :
    checkCase (([[10,11,8,5,15,3],[1,3,10,13,11,9],[2,7,1,8,4,0],[4,14,2,16,8,0],[9,8,6,12,17,1],[18,16,13,5,15,4],[9,16,11,9,11,10],[10,6,9,2,2,3],[1,7,15,11,4,5]],[8,9,10,11,12,13])) = true := by
  decide

theorem checked_terminal_cases :
    terminalCases.all checkCase = true := by
  simp only [terminalCases,List.all_cons,List.all_nil,checked_history_0,checked_history_1,checked_history_2,checked_history_3,checked_history_4,checked_history_5,checked_history_6,checked_history_7,Bool.true_and]

theorem numeric_tightened_terminal_sum
    (n t : Nat) (ps : List Word) (allowed : List Nat)
    (hcase : (ps,allowed) ∈ terminalCases)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i < ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i < ps.length → 8 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      wordPrefix (columnSum (d i) (W i)) 6 = ps[i]!) :
    columnSum (d (ps.length-1)) (W (ps.length-1)) 6 ∈ allowed := by
  have hchecked := (List.all_eq_true.mp checked_terminal_cases) (ps,allowed) hcase
  have hparts := Bool.and_eq_true_iff.mp hchecked
  have hvalid := of_decide_eq_true hparts.1
  have hterminal := numeric_terminal_membership8 n t ps hvalid.1 d W hc hw hp
  have hvalue := of_decide_eq_true
    ((List.all_eq_true.mp hparts.2)
      (wordPrefix (columnSum (d (ps.length-1)) (W (ps.length-1))) 8) hterminal)
  exact hvalue.2

#print axioms numeric_terminal_membership8
#print axioms checked_terminal_cases
#print axioms numeric_tightened_terminal_sum
end P196.Direct196Nongrowth.FixedIncomingEightTerminalCuts
