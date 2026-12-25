import Lean
import P196.Direct196Nongrowth.FixedIncomingEightTransport
import P196.Direct196Nongrowth.FutureSixLowSeventh

/-! One incoming step and six outgoing steps exclude seventh paired-column
values 5 and 6 in the current prefix [1,7,15,10,9,9].
The canonical rows in the numeric theorem are supplied unchanged. -/
namespace P196.Direct196Nongrowth.IncomingFutureTenNineEighth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
open FixedIncomingSevenLiftCuts FixedIncomingEightTransport
open FutureSixLowSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def previousPrefix : Word := [10,6,9,1,17,10]
def currentPrefix : Word := [1,7,15,10,9,9]

def incomingCheck : Bool :=
  (liftedEight [previousPrefix,currentPrefix]).all
    (fun w => decide (w[6]! = 6 → w[7]! ≤ 15))

theorem checked_incoming_pair : incomingCheck = true := by decide

def futureCheck (b : Nat) : Bool :=
  (futureWalk [currentPrefix ++ [6,b]] 6).all
    (fun q => decide (lowWord q = true → b ∈ [17,18]))

private theorem checked_future_0 : futureCheck 0 = true := by decide
private theorem checked_future_1 : futureCheck 1 = true := by decide
private theorem checked_future_2 : futureCheck 2 = true := by decide
private theorem checked_future_3 : futureCheck 3 = true := by decide
private theorem checked_future_4 : futureCheck 4 = true := by decide
private theorem checked_future_5 : futureCheck 5 = true := by decide
private theorem checked_future_6 : futureCheck 6 = true := by decide
private theorem checked_future_7 : futureCheck 7 = true := by decide
private theorem checked_future_8 : futureCheck 8 = true := by decide
private theorem checked_future_9 : futureCheck 9 = true := by decide
private theorem checked_future_10 : futureCheck 10 = true := by decide
private theorem checked_future_11 : futureCheck 11 = true := by decide
private theorem checked_future_12 : futureCheck 12 = true := by decide
private theorem checked_future_13 : futureCheck 13 = true := by decide
private theorem checked_future_14 : futureCheck 14 = true := by decide
private theorem checked_future_15 : futureCheck 15 = true := by decide
private theorem checked_future_16 : futureCheck 16 = true := by decide
private theorem checked_future_17 : futureCheck 17 = true := by decide
private theorem checked_future_18 : futureCheck 18 = true := by decide

theorem checked_future_pairs :
    (List.range 19).all futureCheck = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18].all futureCheck = true
  simp only [List.all_cons,List.all_nil,checked_future_0,checked_future_1,checked_future_2,checked_future_3,checked_future_4,checked_future_5,checked_future_6,checked_future_7,checked_future_8,checked_future_9,checked_future_10,checked_future_11,checked_future_12,checked_future_13,checked_future_14,checked_future_15,checked_future_16,checked_future_17,checked_future_18,Bool.true_and]

local macro "r91AcceptedFutureNext" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FutureSixLowSeventh
    `P196.Direct196Nongrowth.FutureSixLowSeventh.next_contains)).raw⟩
local macro "r91AcceptedNumericEight" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingEightTransport
    `P196.Direct196Nongrowth.FixedIncomingEightTransport.numeric_forward_admitted)).raw⟩

private theorem next_contains
    (states : List Word) (s q : Word) (hs : s ∈ states)
    (hf : ForwardAdmitted s q) : q ∈ nextStates states :=
  r91AcceptedFutureNext states s q hs hf

private theorem numeric_forward_admitted8
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L)
    (hW : 8 ≤ W) (hL : 8 ≤ L) :
    ForwardAdmitted (wordPrefix (columnSum e W) 8)
      (wordPrefix (columnSum d L) 8) :=
  r91AcceptedNumericEight n e d W L he hd hW hL

private theorem future_contains_chain
    (count : Nat) (states : List Word) (f : Nat → Word)
    (hf : ∀ i : Nat, i < count → ForwardAdmitted (f i) (f (i+1)))
    (hs : f 0 ∈ states) :
    f count ∈ futureWalk states count := by
  induction count generalizing states f with
  | zero => simpa only [futureWalk] using hs
  | succ count ih =>
      have hs1 := next_contains states (f 0) (f 1) hs (hf 0 (by omega))
      have hfs : ∀ i : Nat, i < count →
          ForwardAdmitted (f (i+1)) (f ((i+1)+1)) := by
        intro i hi
        exact hf (i+1) (by omega)
      have hh := ih (states := nextStates states)
        (f := fun i => f (i+1)) hfs hs1
      simpa only [futureWalk] using hh

private theorem prefix_low8
    (q : Nat → Nat) (h : ∀ i : Nat, i < 8 → q i ≤ 9) :
    lowWord (wordPrefix q 8) = true := by
  simp only [lowWord,wordPrefix,segment,List.all_cons,List.all_nil,
    Bool.and_true,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)⟩

local macro "r91EightInitial" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingEightTransport
    `P196.Direct196Nongrowth.FixedIncomingEightTransport.prefix_in_extensionsEight)).raw⟩
local macro "r91IncomingAdvance" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts.advance_contains)).raw⟩

theorem numeric_no_five_six
    (n t : Nat) (e : Nat → Nat) (V : Nat)
    (he : Canonical (orbit n t) e V) (hV : 8 ≤ V)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n ((t+1)+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ 6 → 8 ≤ W i)
    (hprev : wordPrefix (columnSum e V) 6 = previousPrefix)
    (hcurrent : wordPrefix (columnSum (d 0) (W 0)) 6 = currentPrefix)
    (hsmall : columnSum (d 0) (W 0) 6 ∈ [5,6])
    (hlow : ∀ i : Nat, i < 8 → columnSum (d 6) (W 6) i ≤ 9) :
    False := by
  have hw7 : ∀ i : Nat, i ≤ 6 → 7 ≤ W i := by
    intro i hi
    have h := hw i hi
    omega
  have hlow7 : ∀ i : Nat, i < 7 → columnSum (d 6) (W 6) i ≤ 9 := by
    intro i hi
    exact hlow i (by omega)
  have hallowed := FutureSixLowSeventh.numeric_future_seventh_allowed
    n (t+1) currentPrefix [0,1,4,6,8,9] (by decide)
    d W hc hw7 hcurrent hlow7
  have hsix : columnSum (d 0) (W 0) 6 = 6 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hsmall hallowed
    omega
  have hae := NormalizationBridge.canonical_admissible (orbit n t) e V he
  have hbe6 := hae.2.2.1 6 (by omega)
  have hbe7 := hae.2.2.1 7 (by omega)
  have hinitial := r91EightInitial (columnSum e V) (by omega) (by omega)
  rw [hprev] at hinitial
  have hforward := numeric_forward_admitted8 (orbit n t) e (d 0) V (W 0)
    he (hc 0 (by decide)) hV (hw 0 (by decide))
  have htake : (wordPrefix (columnSum (d 0) (W 0)) 8).take 6 = currentPrefix := by
    change wordPrefix (columnSum (d 0) (W 0)) 6 = currentPrefix
    exact hcurrent
  have hincoming := r91IncomingAdvance (extensionsEight previousPrefix)
    (wordPrefix (columnSum e V) 8)
    (wordPrefix (columnSum (d 0) (W 0)) 8)
    currentPrefix hinitial hforward htake
  have hterminal :
      wordPrefix (columnSum (d 0) (W 0)) 8 ∈
        liftedEight [previousPrefix,currentPrefix] := hincoming
  have hcheck := of_decide_eq_true
    ((List.all_eq_true.mp checked_incoming_pair)
      (wordPrefix (columnSum (d 0) (W 0)) 8) hterminal)
  change columnSum (d 0) (W 0) 6 = 6 →
    columnSum (d 0) (W 0) 7 ≤ 15 at hcheck
  have hupper := hcheck hsix
  have ha := NormalizationBridge.canonical_admissible
    (orbit n ((t+1)+0)) (d 0) (W 0) (hc 0 (by decide))
  have hw0 := hw 0 (by decide)
  have hbound := ha.2.2.1 7 (by omega)
  have hb : columnSum (d 0) (W 0) 7 < 19 := by omega
  have hstart : wordPrefix (columnSum (d 0) (W 0)) 8 =
      currentPrefix ++ [6,columnSum (d 0) (W 0) 7] := by
    change wordPrefix (columnSum (d 0) (W 0)) 6 ++
      [columnSum (d 0) (W 0) 6,columnSum (d 0) (W 0) 7] =
      currentPrefix ++ [6,columnSum (d 0) (W 0) 7]
    rw [hcurrent,hsix]
  have hf : ∀ i : Nat, i < 6 →
      ForwardAdmitted
        (wordPrefix (columnSum (d i) (W i)) 8)
        (wordPrefix (columnSum (d (i+1)) (W (i+1))) 8) := by
    intro i hi
    exact numeric_forward_admitted8 (orbit n ((t+1)+i))
      (d i) (d (i+1)) (W i) (W (i+1))
      (hc i (by omega)) (hc (i+1) (by omega))
      (hw i (by omega)) (hw (i+1) (by omega))
  have hfinal := future_contains_chain 6
    [currentPrefix ++ [6,columnSum (d 0) (W 0) 7]]
    (fun i => wordPrefix (columnSum (d i) (W i)) 8)
    hf (by
      change wordPrefix (columnSum (d 0) (W 0)) 8 ∈
        [currentPrefix ++ [6,columnSum (d 0) (W 0) 7]]
      exact List.mem_singleton.mpr hstart)
  have hfuture := (List.all_eq_true.mp checked_future_pairs)
    (columnSum (d 0) (W 0) 7) (List.mem_range.mpr hb)
  have hout := (of_decide_eq_true
    ((List.all_eq_true.mp hfuture)
      (wordPrefix (columnSum (d 6) (W 6)) 8) hfinal))
    (prefix_low8 (columnSum (d 6) (W 6)) hlow)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hout
  omega

#print axioms checked_incoming_pair
#print axioms checked_future_pairs
#print axioms numeric_no_five_six
end P196.Direct196Nongrowth.IncomingFutureTenNineEighth
