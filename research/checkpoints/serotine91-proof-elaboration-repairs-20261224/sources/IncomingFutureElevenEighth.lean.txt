import Lean
import P196.Direct196Nongrowth.IncomingFutureTenNineEighth

/-! Two additional conflicts between one incoming step and six outgoing
steps ending with a low8 prefix. All supplied canonical rows are retained. -/
namespace P196.Direct196Nongrowth.IncomingFutureElevenEighth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
open FixedIncomingSevenLiftCuts FixedIncomingEightTransport FutureSixLowSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def incomingCheck (previous current : Word) (a lo hi : Nat) : Bool :=
  (liftedEight [previous,current]).all
    (fun w => decide (w[6]! = a → lo ≤ w[7]! ∧ w[7]! ≤ hi))

def futureCheck (current : Word) (a : Nat) (outgoing : List Nat) (b : Nat) : Bool :=
  (futureWalk [current ++ [a,b]] 6).all
    (fun q => decide (lowWord q = true → b ∈ outgoing))

private theorem incoming_seven :
    incomingCheck [10,6,9,2,2,3] [1,7,15,11,4,5] 7 3 14 = true := by decide

private theorem future_seven_0 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 0 = true := by decide
private theorem future_seven_1 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 1 = true := by decide
private theorem future_seven_2 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 2 = true := by decide
private theorem future_seven_3 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 3 = true := by decide
private theorem future_seven_4 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 4 = true := by decide
private theorem future_seven_5 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 5 = true := by decide
private theorem future_seven_6 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 6 = true := by decide
private theorem future_seven_7 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 7 = true := by decide
private theorem future_seven_8 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 8 = true := by decide
private theorem future_seven_9 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 9 = true := by decide
private theorem future_seven_10 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 10 = true := by decide
private theorem future_seven_11 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 11 = true := by decide
private theorem future_seven_12 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 12 = true := by decide
private theorem future_seven_13 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 13 = true := by decide
private theorem future_seven_14 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 14 = true := by decide
private theorem future_seven_15 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 15 = true := by decide
private theorem future_seven_16 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 16 = true := by decide
private theorem future_seven_17 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 17 = true := by decide
private theorem future_seven_18 :
    futureCheck [1,7,15,11,4,5] 7 [0,1] 18 = true := by decide

private theorem future_seven :
    (List.range 19).all (futureCheck [1,7,15,11,4,5] 7 [0,1]) = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18].all
    (futureCheck [1,7,15,11,4,5] 7 [0,1]) = true
  simp only [List.all_cons,List.all_nil,future_seven_0,future_seven_1,future_seven_2,future_seven_3,future_seven_4,future_seven_5,future_seven_6,future_seven_7,future_seven_8,future_seven_9,future_seven_10,future_seven_11,future_seven_12,future_seven_13,future_seven_14,future_seven_15,future_seven_16,future_seven_17,future_seven_18,Bool.true_and]

private theorem incoming_fourteen :
    incomingCheck [10,6,9,2,2,4] [1,7,15,11,4,6] 14 0 9 = true := by decide

private theorem future_fourteen_0 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 0 = true := by decide
private theorem future_fourteen_1 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 1 = true := by decide
private theorem future_fourteen_2 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 2 = true := by decide
private theorem future_fourteen_3 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 3 = true := by decide
private theorem future_fourteen_4 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 4 = true := by decide
private theorem future_fourteen_5 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 5 = true := by decide
private theorem future_fourteen_6 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 6 = true := by decide
private theorem future_fourteen_7 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 7 = true := by decide
private theorem future_fourteen_8 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 8 = true := by decide
private theorem future_fourteen_9 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 9 = true := by decide
private theorem future_fourteen_10 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 10 = true := by decide
private theorem future_fourteen_11 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 11 = true := by decide
private theorem future_fourteen_12 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 12 = true := by decide
private theorem future_fourteen_13 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 13 = true := by decide
private theorem future_fourteen_14 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 14 = true := by decide
private theorem future_fourteen_15 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 15 = true := by decide
private theorem future_fourteen_16 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 16 = true := by decide
private theorem future_fourteen_17 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 17 = true := by decide
private theorem future_fourteen_18 :
    futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18] 18 = true := by decide

private theorem future_fourteen :
    (List.range 19).all (futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18]) = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18].all
    (futureCheck [1,7,15,11,4,6] 14 [14,15,16,17,18]) = true
  simp only [List.all_cons,List.all_nil,future_fourteen_0,future_fourteen_1,future_fourteen_2,future_fourteen_3,future_fourteen_4,future_fourteen_5,future_fourteen_6,future_fourteen_7,future_fourteen_8,future_fourteen_9,future_fourteen_10,future_fourteen_11,future_fourteen_12,future_fourteen_13,future_fourteen_14,future_fourteen_15,future_fourteen_16,future_fourteen_17,future_fourteen_18,Bool.true_and]

local macro "r91EightForward" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingEightTransport
    `P196.Direct196Nongrowth.FixedIncomingEightTransport.numeric_forward_admitted)).raw⟩
local macro "r91EightInitial" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingEightTransport
    `P196.Direct196Nongrowth.FixedIncomingEightTransport.prefix_in_extensionsEight)).raw⟩
local macro "r91IncomingAdvance" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts.advance_contains)).raw⟩
local macro "r91FutureChain" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.IncomingFutureTenNineEighth
    `P196.Direct196Nongrowth.IncomingFutureTenNineEighth.future_contains_chain)).raw⟩
local macro "r91PrefixLowEight" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.IncomingFutureTenNineEighth
    `P196.Direct196Nongrowth.IncomingFutureTenNineEighth.prefix_low8)).raw⟩

private theorem numeric_conflict
    (previous current : Word) (a lo hi : Nat) (outgoing : List Nat)
    (hincheck : incomingCheck previous current a lo hi = true)
    (houtcheck : (List.range 19).all (futureCheck current a outgoing) = true)
    (hdis : ∀ b : Nat, b ∈ outgoing → ¬ (lo ≤ b ∧ b ≤ hi))
    (n t : Nat) (e : Nat → Nat) (V : Nat)
    (he : Canonical (orbit n t) e V) (hV : 8 ≤ V)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n ((t+1)+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ 6 → 8 ≤ W i)
    (hprev : wordPrefix (columnSum e V) 6 = previous)
    (hcurrent : wordPrefix (columnSum (d 0) (W 0)) 6 = current)
    (hs : columnSum (d 0) (W 0) 6 = a)
    (hlow : ∀ i : Nat, i < 8 → columnSum (d 6) (W 6) i ≤ 9) :
    False := by
  have hae := NormalizationBridge.canonical_admissible (orbit n t) e V he
  have hbe6 := hae.2.2.1 6 (by omega)
  have hbe7 := hae.2.2.1 7 (by omega)
  have hinitial := r91EightInitial (columnSum e V) (by omega) (by omega)
  rw [hprev] at hinitial
  have hforward := r91EightForward (orbit n t) e (d 0) V (W 0)
    he (hc 0 (by decide)) hV (hw 0 (by decide))
  have htake : (wordPrefix (columnSum (d 0) (W 0)) 8).take 6 = current := by
    change wordPrefix (columnSum (d 0) (W 0)) 6 = current
    exact hcurrent
  have hincoming := r91IncomingAdvance (extensionsEight previous)
    (wordPrefix (columnSum e V) 8)
    (wordPrefix (columnSum (d 0) (W 0)) 8)
    current hinitial hforward htake
  have hterminal :
      wordPrefix (columnSum (d 0) (W 0)) 8 ∈ liftedEight [previous,current] :=
    hincoming
  have hcheck := of_decide_eq_true
    ((List.all_eq_true.mp hincheck)
      (wordPrefix (columnSum (d 0) (W 0)) 8) hterminal)
  change columnSum (d 0) (W 0) 6 = a →
    lo ≤ columnSum (d 0) (W 0) 7 ∧ columnSum (d 0) (W 0) 7 ≤ hi at hcheck
  have hbounds := hcheck hs
  have ha := NormalizationBridge.canonical_admissible
    (orbit n ((t+1)+0)) (d 0) (W 0) (hc 0 (by decide))
  have hw0 := hw 0 (by decide)
  have hbound := ha.2.2.1 7 (by omega)
  have hb : columnSum (d 0) (W 0) 7 < 19 := by omega
  have hstart : wordPrefix (columnSum (d 0) (W 0)) 8 =
      current ++ [a,columnSum (d 0) (W 0) 7] := by
    change wordPrefix (columnSum (d 0) (W 0)) 6 ++
      [columnSum (d 0) (W 0) 6,columnSum (d 0) (W 0) 7] =
      current ++ [a,columnSum (d 0) (W 0) 7]
    rw [hcurrent,hs]
  have hf : ∀ i : Nat, i < 6 →
      ForwardAdmitted
        (wordPrefix (columnSum (d i) (W i)) 8)
        (wordPrefix (columnSum (d (i+1)) (W (i+1))) 8) := by
    intro i hi'
    exact r91EightForward (orbit n ((t+1)+i))
      (d i) (d (i+1)) (W i) (W (i+1))
      (hc i (by omega)) (hc (i+1) (by omega))
      (hw i (by omega)) (hw (i+1) (by omega))
  have hfinal := r91FutureChain 6
    [current ++ [a,columnSum (d 0) (W 0) 7]]
    (fun i => wordPrefix (columnSum (d i) (W i)) 8)
    hf (by
      change wordPrefix (columnSum (d 0) (W 0)) 8 ∈
        [current ++ [a,columnSum (d 0) (W 0) 7]]
      exact List.mem_singleton.mpr hstart)
  have hfuture := (List.all_eq_true.mp houtcheck)
    (columnSum (d 0) (W 0) 7) (List.mem_range.mpr hb)
  have hout := (of_decide_eq_true
    ((List.all_eq_true.mp hfuture)
      (wordPrefix (columnSum (d 6) (W 6)) 8) hfinal))
    (r91PrefixLowEight (columnSum (d 6) (W 6)) hlow)
  exact hdis _ hout hbounds

theorem numeric_no_seven
    (n t : Nat) (e : Nat → Nat) (V : Nat)
    (he : Canonical (orbit n t) e V) (hV : 8 ≤ V)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n ((t+1)+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ 6 → 8 ≤ W i)
    (hprev : wordPrefix (columnSum e V) 6 = [10,6,9,2,2,3])
    (hcurrent : wordPrefix (columnSum (d 0) (W 0)) 6 = [1,7,15,11,4,5])
    (hs : columnSum (d 0) (W 0) 6 = 7)
    (hlow : ∀ i : Nat, i < 8 → columnSum (d 6) (W 6) i ≤ 9) :
    False := by
  exact numeric_conflict [10,6,9,2,2,3] [1,7,15,11,4,5]
    7 3 14 [0,1] incoming_seven future_seven
    (by intro b hb; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb; omega)
    n t e V he hV d W hc hw hprev hcurrent hs hlow

theorem numeric_no_fourteen
    (n t : Nat) (e : Nat → Nat) (V : Nat)
    (he : Canonical (orbit n t) e V) (hV : 8 ≤ V)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n ((t+1)+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ 6 → 8 ≤ W i)
    (hprev : wordPrefix (columnSum e V) 6 = [10,6,9,2,2,4])
    (hcurrent : wordPrefix (columnSum (d 0) (W 0)) 6 = [1,7,15,11,4,6])
    (hs : columnSum (d 0) (W 0) 6 = 14)
    (hlow : ∀ i : Nat, i < 8 → columnSum (d 6) (W 6) i ≤ 9) :
    False := by
  exact numeric_conflict [10,6,9,2,2,4] [1,7,15,11,4,6]
    14 0 9 [14,15,16,17,18] incoming_fourteen future_fourteen
    (by intro b hb; simp only [List.mem_cons,List.not_mem_nil,or_false] at hb; omega)
    n t e V he hV d W hc hw hprev hcurrent hs hlow

#print axioms P196.Direct196Nongrowth.IncomingFutureElevenEighth.numeric_no_seven
#print axioms P196.Direct196Nongrowth.IncomingFutureElevenEighth.numeric_no_fourteen
end P196.Direct196Nongrowth.IncomingFutureElevenEighth
