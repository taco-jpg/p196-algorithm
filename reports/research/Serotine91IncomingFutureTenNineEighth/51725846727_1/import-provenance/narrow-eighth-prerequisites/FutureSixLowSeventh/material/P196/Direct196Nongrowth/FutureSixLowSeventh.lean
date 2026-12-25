import Lean
import P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts

/-! Necessary seventh-coordinate values when six further steps reach a low
paired-column prefix. No growth schedule is assumed in this module. -/
namespace P196.Direct196Nongrowth.FutureSixLowSeventh
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
open FixedIncomingSevenLiftCuts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def nextStates (states : List Word) : List Word :=
  states.flatMap (fun s => [forwardPrefix s 0,forwardPrefix s 1])

def futureWalk : List Word → Nat → List Word
  | states, 0 => states
  | states, k+1 => futureWalk (nextStates states) k

def lowWord (w : Word) : Bool := w.all (fun a => decide (a ≤ 9))

local macro "r91AcceptedFutureAdvance" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts.advance_contains)).raw⟩
local macro "r91AcceptedNumericForward" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts.numeric_forward_admitted)).raw⟩

private theorem accepted_advance
    (states : List Word) (s q p : Word)
    (hs : s ∈ states) (hf : ForwardAdmitted s q) (hp : q.take 6 = p) :
    q ∈ advance states p :=
  r91AcceptedFutureAdvance states s q p hs hf hp

private theorem numeric_forward_admitted
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L)
    (hW : 7 ≤ W) (hL : 7 ≤ L) :
    ForwardAdmitted (wordPrefix (columnSum e W) 7)
      (wordPrefix (columnSum d L) 7) :=
  r91AcceptedNumericForward n e d W L he hd hW hL

private theorem next_contains
    (states : List Word) (s q : Word) (hs : s ∈ states)
    (hf : ForwardAdmitted s q) : q ∈ nextStates states := by
  have h := accepted_advance states s q (q.take 6) hs hf rfl
  exact (List.mem_filter.mp h).1

private theorem future_contains_numeric
    (count : Nat) (states : List Word) (n t : Nat)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ count →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ count → 7 ≤ W i)
    (hs : wordPrefix (columnSum (d 0) (W 0)) 7 ∈ states) :
    wordPrefix (columnSum (d count) (W count)) 7 ∈ futureWalk states count := by
  induction count generalizing states t d W with
  | zero => simpa only [futureWalk] using hs
  | succ count ih =>
      have hc0 := hc 0 (by omega)
      have hc1 := hc 1 (by omega)
      have hforward := numeric_forward_admitted
        (orbit n t) (d 0) (d 1) (W 0) (W 1)
        hc0 hc1 (hw 0 (by omega)) (hw 1 (by omega))
      have hs1 := next_contains states
        (wordPrefix (columnSum (d 0) (W 0)) 7)
        (wordPrefix (columnSum (d 1) (W 1)) 7) hs hforward
      have hcs : ∀ i : Nat, i ≤ count →
          Canonical (orbit n ((t+1)+i)) (d (i+1)) (W (i+1)) := by
        intro i hi
        have hh := hc (i+1) (by omega)
        have heq : t+(i+1) = (t+1)+i := by omega
        simpa only [heq] using hh
      have hws : ∀ i : Nat, i ≤ count → 7 ≤ W (i+1) := by
        intro i hi
        exact hw (i+1) (by omega)
      have hh := ih (states := nextStates states) (t := t+1)
        (d := fun i => d (i+1)) (W := fun i => W (i+1)) hcs hws hs1
      simpa only [futureWalk] using hh

private theorem prefix_low
    (q : Nat → Nat) (h : ∀ i : Nat, i < 7 → q i ≤ 9) :
    lowWord (wordPrefix q 7) = true := by
  simp only [lowWord,wordPrefix,segment,List.all_cons,List.all_nil,
    Bool.and_true,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide)⟩

def futureCases : List (Word × List Nat) := [([1,7,15,10,9,8],[3,4,5,6,7,8,9,14,15,16,17,18]),([1,7,15,10,9,9],[0,1,4,6,8,9]),([1,7,15,11,4,5],[0,1,2,3,4,5,6,7,9,12,13,14,15,16,17,18]),([1,7,15,11,4,6],[2,3,4,5,6,7,8,9,14,15,16,17,18]),([1,7,15,11,4,7],[0,1])]

def checkCase (row : Word × List Nat) : Bool :=
  (List.range 19).all (fun x =>
    (futureWalk [row.1 ++ [x]] 6).all (fun q =>
      decide (lowWord q = true → x ∈ row.2)))

private theorem checked_future_case_0 :
    checkCase (([1,7,15,10,9,8],[3,4,5,6,7,8,9,14,15,16,17,18])) = true := by
  decide

private theorem checked_future_case_1 :
    checkCase (([1,7,15,10,9,9],[0,1,4,6,8,9])) = true := by
  decide

private theorem checked_future_case_2 :
    checkCase (([1,7,15,11,4,5],[0,1,2,3,4,5,6,7,9,12,13,14,15,16,17,18])) = true := by
  decide

private theorem checked_future_case_3 :
    checkCase (([1,7,15,11,4,6],[2,3,4,5,6,7,8,9,14,15,16,17,18])) = true := by
  decide

private theorem checked_future_case_4 :
    checkCase (([1,7,15,11,4,7],[0,1])) = true := by
  decide

theorem checked_future_cases :
    futureCases.all checkCase = true := by
  simp only [futureCases,List.all_cons,List.all_nil,checked_future_case_0,checked_future_case_1,checked_future_case_2,checked_future_case_3,checked_future_case_4,Bool.true_and]

theorem numeric_future_seventh_allowed
    (n t : Nat) (p allowed : List Nat)
    (hcase : (p,allowed) ∈ futureCases)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ 6 → 7 ≤ W i)
    (hp : wordPrefix (columnSum (d 0) (W 0)) 6 = p)
    (hlow : ∀ i : Nat, i < 7 → columnSum (d 6) (W 6) i ≤ 9) :
    columnSum (d 0) (W 0) 6 ∈ allowed := by
  have ha := NormalizationBridge.canonical_admissible
    (orbit n (t+0)) (d 0) (W 0) (hc 0 (by decide))
  have hw0 := hw 0 (by decide)
  have hb := ha.2.2.1 6 (by omega)
  have hbound : columnSum (d 0) (W 0) 6 < 19 := by omega
  have hstart : wordPrefix (columnSum (d 0) (W 0)) 7 =
      p ++ [columnSum (d 0) (W 0) 6] := by
    change wordPrefix (columnSum (d 0) (W 0)) 6 ++
      [columnSum (d 0) (W 0) 6] = p ++ [columnSum (d 0) (W 0) 6]
    rw [hp]
  have hterminal := future_contains_numeric 6
    [p ++ [columnSum (d 0) (W 0) 6]] n t d W hc hw (by rw [hstart]; simp)
  have hcasecheck := (List.all_eq_true.mp checked_future_cases) (p,allowed) hcase
  have hx := (List.all_eq_true.mp hcasecheck) (columnSum (d 0) (W 0) 6)
    (List.mem_range.mpr hbound)
  have hlast := (List.all_eq_true.mp hx)
    (wordPrefix (columnSum (d 6) (W 6)) 7) hterminal
  exact (of_decide_eq_true hlast) (prefix_low (columnSum (d 6) (W 6)) hlow)

#print axioms checked_future_cases
#print axioms numeric_future_seventh_allowed
end P196.Direct196Nongrowth.FutureSixLowSeventh
