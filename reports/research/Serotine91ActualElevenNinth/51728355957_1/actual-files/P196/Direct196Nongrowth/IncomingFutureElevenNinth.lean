import Lean
import P196.Direct196Nongrowth.FixedIncomingEightTransport
import P196.Direct196Nongrowth.FutureSixLowSeventh

/-!
Two ninth-coordinate obstructions on the SAME supplied canonical predecessor
and six-step future family. The finite rows are restricted to the two saved
empty current8 cases; no complete inverse enumeration is introduced here.

The width-eight source transport is reused by a fully typed alias of its
accepted private theorem. The width-nine source transport below is a new proof
from the accepted dimension-generic actual_forward_admitted theorem.
-/
namespace P196.Direct196Nongrowth.IncomingFutureElevenNinth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
open FixedIncomingSevenLiftCuts FixedIncomingEightTransport FutureSixLowSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private def previousA : Word := [10,6,9,2,2,3]
private def currentA : Word := [1,7,15,11,4,5,13,6]
private def previousB : Word := [10,6,9,2,2,4]
private def currentB : Word := [1,7,15,11,4,6,6,4]
private def optionsA : List Word := [[10,6,9,2,2,3,9,16]]
private def optionsB : List Word :=
  [[10,6,9,2,2,4,2,11],[10,6,9,2,2,4,11,11],
   [10,6,9,2,2,4,2,2],[10,6,9,2,2,4,11,2]]

private def sourceEightCheck (previous current : Word) (options : List Word) : Bool :=
  (extensionsEight previous).all (fun s =>
    [0,1].all (fun boundary =>
      decide (forwardPrefix s boundary = current → s ∈ options)))

private theorem checked_source_a :
    sourceEightCheck previousA currentA optionsA = true := by decide
private theorem checked_source_b :
    sourceEightCheck previousB currentB optionsB = true := by decide

private def incomingNinthCheck (s current : Word) (lower upper : Nat) : Bool :=
  (List.range 19).all (fun c =>
    [0,1].all (fun boundary =>
      decide ((forwardPrefix (s ++ [c]) boundary).take 8 = current →
        lower ≤ (forwardPrefix (s ++ [c]) boundary)[8]! ∧
        (forwardPrefix (s ++ [c]) boundary)[8]! ≤ upper)))

private theorem checked_incoming_a :
    optionsA.all (fun s => incomingNinthCheck s currentA 6 16) = true := by decide

private theorem checked_incoming_b0 :
    incomingNinthCheck [10,6,9,2,2,4,2,11] currentB 1 12 = true := by decide
private theorem checked_incoming_b1 :
    incomingNinthCheck [10,6,9,2,2,4,11,11] currentB 1 12 = true := by decide
private theorem checked_incoming_b2 :
    incomingNinthCheck [10,6,9,2,2,4,2,2] currentB 1 12 = true := by decide
private theorem checked_incoming_b3 :
    incomingNinthCheck [10,6,9,2,2,4,11,2] currentB 1 12 = true := by decide

private theorem checked_incoming_b :
    optionsB.all (fun s => incomingNinthCheck s currentB 1 12) = true := by
  change [[10,6,9,2,2,4,2,11],[10,6,9,2,2,4,11,11],
    [10,6,9,2,2,4,2,2],[10,6,9,2,2,4,11,2]].all
      (fun s => incomingNinthCheck s currentB 1 12) = true
  simp only [List.all_cons,List.all_nil,checked_incoming_b0,
    checked_incoming_b1,checked_incoming_b2,checked_incoming_b3,Bool.true_and]

private def futureNinthCheck (current : Word) (allowed : List Nat) (c : Nat) : Bool :=
  (futureWalk [current ++ [c]] 6).all
    (fun q => decide (lowWord q = true → c ∈ allowed))

private theorem checked_future_a_0 :
    futureNinthCheck currentA [17,18] 0 = true := by decide
private theorem checked_future_a_1 :
    futureNinthCheck currentA [17,18] 1 = true := by decide
private theorem checked_future_a_2 :
    futureNinthCheck currentA [17,18] 2 = true := by decide
private theorem checked_future_a_3 :
    futureNinthCheck currentA [17,18] 3 = true := by decide
private theorem checked_future_a_4 :
    futureNinthCheck currentA [17,18] 4 = true := by decide
private theorem checked_future_a_5 :
    futureNinthCheck currentA [17,18] 5 = true := by decide
private theorem checked_future_a_6 :
    futureNinthCheck currentA [17,18] 6 = true := by decide
private theorem checked_future_a_7 :
    futureNinthCheck currentA [17,18] 7 = true := by decide
private theorem checked_future_a_8 :
    futureNinthCheck currentA [17,18] 8 = true := by decide
private theorem checked_future_a_9 :
    futureNinthCheck currentA [17,18] 9 = true := by decide
private theorem checked_future_a_10 :
    futureNinthCheck currentA [17,18] 10 = true := by decide
private theorem checked_future_a_11 :
    futureNinthCheck currentA [17,18] 11 = true := by decide
private theorem checked_future_a_12 :
    futureNinthCheck currentA [17,18] 12 = true := by decide
private theorem checked_future_a_13 :
    futureNinthCheck currentA [17,18] 13 = true := by decide
private theorem checked_future_a_14 :
    futureNinthCheck currentA [17,18] 14 = true := by decide
private theorem checked_future_a_15 :
    futureNinthCheck currentA [17,18] 15 = true := by decide
private theorem checked_future_a_16 :
    futureNinthCheck currentA [17,18] 16 = true := by decide
private theorem checked_future_a_17 :
    futureNinthCheck currentA [17,18] 17 = true := by decide
private theorem checked_future_a_18 :
    futureNinthCheck currentA [17,18] 18 = true := by decide

private theorem checked_future_a :
    (List.range 19).all (futureNinthCheck currentA [17,18]) = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18].all
    (futureNinthCheck currentA [17,18]) = true
  simp only [List.all_cons,List.all_nil,
    checked_future_a_0,checked_future_a_1,checked_future_a_2,checked_future_a_3,checked_future_a_4,checked_future_a_5,checked_future_a_6,checked_future_a_7,checked_future_a_8,checked_future_a_9,checked_future_a_10,checked_future_a_11,checked_future_a_12,checked_future_a_13,checked_future_a_14,checked_future_a_15,checked_future_a_16,checked_future_a_17,checked_future_a_18,Bool.true_and]

private theorem checked_future_b_0 :
    futureNinthCheck currentB [18] 0 = true := by decide
private theorem checked_future_b_1 :
    futureNinthCheck currentB [18] 1 = true := by decide
private theorem checked_future_b_2 :
    futureNinthCheck currentB [18] 2 = true := by decide
private theorem checked_future_b_3 :
    futureNinthCheck currentB [18] 3 = true := by decide
private theorem checked_future_b_4 :
    futureNinthCheck currentB [18] 4 = true := by decide
private theorem checked_future_b_5 :
    futureNinthCheck currentB [18] 5 = true := by decide
private theorem checked_future_b_6 :
    futureNinthCheck currentB [18] 6 = true := by decide
private theorem checked_future_b_7 :
    futureNinthCheck currentB [18] 7 = true := by decide
private theorem checked_future_b_8 :
    futureNinthCheck currentB [18] 8 = true := by decide
private theorem checked_future_b_9 :
    futureNinthCheck currentB [18] 9 = true := by decide
private theorem checked_future_b_10 :
    futureNinthCheck currentB [18] 10 = true := by decide
private theorem checked_future_b_11 :
    futureNinthCheck currentB [18] 11 = true := by decide
private theorem checked_future_b_12 :
    futureNinthCheck currentB [18] 12 = true := by decide
private theorem checked_future_b_13 :
    futureNinthCheck currentB [18] 13 = true := by decide
private theorem checked_future_b_14 :
    futureNinthCheck currentB [18] 14 = true := by decide
private theorem checked_future_b_15 :
    futureNinthCheck currentB [18] 15 = true := by decide
private theorem checked_future_b_16 :
    futureNinthCheck currentB [18] 16 = true := by decide
private theorem checked_future_b_17 :
    futureNinthCheck currentB [18] 17 = true := by decide
private theorem checked_future_b_18 :
    futureNinthCheck currentB [18] 18 = true := by decide

private theorem checked_future_b :
    (List.range 19).all (futureNinthCheck currentB [18]) = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18].all
    (futureNinthCheck currentB [18]) = true
  simp only [List.all_cons,List.all_nil,
    checked_future_b_0,checked_future_b_1,checked_future_b_2,checked_future_b_3,checked_future_b_4,checked_future_b_5,checked_future_b_6,checked_future_b_7,checked_future_b_8,checked_future_b_9,checked_future_b_10,checked_future_b_11,checked_future_b_12,checked_future_b_13,checked_future_b_14,checked_future_b_15,checked_future_b_16,checked_future_b_17,checked_future_b_18,Bool.true_and]


local macro "r91AcceptedNumericEight" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingEightTransport
    `P196.Direct196Nongrowth.FixedIncomingEightTransport.numeric_forward_admitted)).raw⟩
local macro "r91AcceptedInitialEight" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingEightTransport
    `P196.Direct196Nongrowth.FixedIncomingEightTransport.prefix_in_extensionsEight)).raw⟩
local macro "r91AcceptedFutureNext" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FutureSixLowSeventh
    `P196.Direct196Nongrowth.FutureSixLowSeventh.next_contains)).raw⟩


private theorem accepted_prefix_eight
    (q : Nat → Nat) (h6 : q 6 < 19) (h7 : q 7 < 19) :
    wordPrefix q 8 ∈ extensionsEight (wordPrefix q 6) :=
  r91AcceptedInitialEight q h6 h7

private theorem numeric_forward_admitted8
    (n : Nat) (e d : Nat → Nat) (V L : Nat)
    (he : Canonical n e V) (hd : Canonical (step n) d L)
    (hV : 8 ≤ V) (hL : 8 ≤ L) :
    ForwardAdmitted (wordPrefix (columnSum e V) 8)
      (wordPrefix (columnSum d L) 8) :=
  r91AcceptedNumericEight n e d V L he hd hV hL

private theorem numeric_forward_admitted9
    (n : Nat) (e d : Nat → Nat) (V L : Nat)
    (he : Canonical n e V) (hd : Canonical (step n) d L)
    (hV : 9 ≤ V) (hL : 9 ≤ L) :
    ForwardAdmitted (wordPrefix (columnSum e V) 9)
      (wordPrefix (columnSum d L) 9) := by
  let q : Nat → Nat := columnSum e V
  have ha : Admissible V q := NormalizationBridge.canonical_admissible n e V he
  obtain ⟨f,hf,hrep⟩ := representation_next n e q V he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q V) L hf hd
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q V i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix :
      wordPrefix (nextColumns q V) 9 = wordPrefix (columnSum d L) 9 := by
    change [nextColumns q V 0,nextColumns q V 1,nextColumns q V 2,
        nextColumns q V 3,nextColumns q V 4,nextColumns q V 5,
        nextColumns q V 6,nextColumns q V 7,nextColumns q V 8] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4,columnSum d L 5,
        columnSum d L 6,columnSum d L 7,columnSum d L 8]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega),hagree 5 (by omega),
      hagree 6 (by omega),hagree 7 (by omega),hagree 8 (by omega)]
  rw [← hprefix]
  exact actual_forward_admitted q V 9 ha hV

private theorem boundary_mem (boundary : Nat) (hb : boundary ≤ 1) :
    boundary ∈ [0,1] := by
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
  omega

private theorem numeric_previous_eight
    (n : Nat) (e d : Nat → Nat) (V L : Nat)
    (he : Canonical n e V) (hd : Canonical (step n) d L)
    (hV : 9 ≤ V) (hL : 9 ≤ L)
    (previous current : Word) (options : List Word)
    (hprev : wordPrefix (columnSum e V) 6 = previous)
    (hcurrent : wordPrefix (columnSum d L) 8 = current)
    (hcheck : sourceEightCheck previous current options = true) :
    wordPrefix (columnSum e V) 8 ∈ options := by
  have ha := NormalizationBridge.canonical_admissible n e V he
  have hb6 := ha.2.2.1 6 (by omega)
  have hb7 := ha.2.2.1 7 (by omega)
  have hinitial := accepted_prefix_eight (columnSum e V) (by omega) (by omega)
  rw [hprev] at hinitial
  rcases numeric_forward_admitted8 n e d V L he hd (by omega) (by omega)
    with ⟨boundary,hb,hforward⟩
  rw [hcurrent] at hforward
  unfold sourceEightCheck at hcheck
  have hs := (List.all_eq_true.mp hcheck)
    (wordPrefix (columnSum e V) 8) hinitial
  have hout := of_decide_eq_true
    ((List.all_eq_true.mp hs) boundary (boundary_mem boundary hb))
  exact hout hforward

private theorem numeric_incoming_ninth
    (n : Nat) (e d : Nat → Nat) (V L : Nat)
    (he : Canonical n e V) (hd : Canonical (step n) d L)
    (hV : 9 ≤ V) (hL : 9 ≤ L)
    (current : Word) (options : List Word) (lower upper : Nat)
    (hsource : wordPrefix (columnSum e V) 8 ∈ options)
    (hcurrent : wordPrefix (columnSum d L) 8 = current)
    (hcheck : options.all (fun s => incomingNinthCheck s current lower upper) = true) :
    lower ≤ columnSum d L 8 ∧ columnSum d L 8 ≤ upper := by
  have ha := NormalizationBridge.canonical_admissible n e V he
  have hb8 := ha.2.2.1 8 (by omega)
  have hc : columnSum e V 8 < 19 := by omega
  have hfirst := (List.all_eq_true.mp hcheck)
    (wordPrefix (columnSum e V) 8) hsource
  unfold incomingNinthCheck at hfirst
  have hcoefficient := (List.all_eq_true.mp hfirst)
    (columnSum e V 8) (List.mem_range.mpr hc)
  rcases numeric_forward_admitted9 n e d V L he hd hV hL
    with ⟨boundary,hb,hforward⟩
  have hsource9 : wordPrefix (columnSum e V) 9 =
      wordPrefix (columnSum e V) 8 ++ [columnSum e V 8] := rfl
  rw [hsource9] at hforward
  have hfinite := of_decide_eq_true
    ((List.all_eq_true.mp hcoefficient) boundary (boundary_mem boundary hb))
  have htake : (forwardPrefix
      (wordPrefix (columnSum e V) 8 ++ [columnSum e V 8]) boundary).take 8 = current := by
    rw [hforward]
    change wordPrefix (columnSum d L) 8 = current
    exact hcurrent
  have hout := hfinite htake
  rw [hforward] at hout
  change lower ≤ columnSum d L 8 ∧ columnSum d L 8 ≤ upper at hout
  exact hout

private theorem next_contains
    (states : List Word) (s q : Word) (hs : s ∈ states)
    (hf : ForwardAdmitted s q) : q ∈ nextStates states :=
  r91AcceptedFutureNext states s q hs hf

/-- Dimension-independent list induction, attributed to the existing narrow8 draft. -/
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

private theorem prefix_low9
    (q : Nat → Nat) (h : ∀ i : Nat, i < 9 → q i ≤ 9) :
    lowWord (wordPrefix q 9) = true := by
  simp only [lowWord,wordPrefix,segment,List.all_cons,List.all_nil,
    Bool.and_true,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide)⟩

private theorem numeric_future_ninth
    (n t : Nat) (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ 6 → Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ 6 → 9 ≤ W i)
    (current : Word) (allowed : List Nat)
    (hcurrent : wordPrefix (columnSum (d 0) (W 0)) 8 = current)
    (hlow : ∀ i : Nat, i < 9 → columnSum (d 6) (W 6) i ≤ 9)
    (hcheck : (List.range 19).all (futureNinthCheck current allowed) = true) :
    columnSum (d 0) (W 0) 8 ∈ allowed := by
  have ha := NormalizationBridge.canonical_admissible
    (orbit n (t+0)) (d 0) (W 0) (hc 0 (by decide))
  have hw0 := hw 0 (by decide)
  have hbound := ha.2.2.1 8 (by omega)
  have hb : columnSum (d 0) (W 0) 8 < 19 := by omega
  have hstart : wordPrefix (columnSum (d 0) (W 0)) 9 =
      current ++ [columnSum (d 0) (W 0) 8] := by
    change wordPrefix (columnSum (d 0) (W 0)) 8 ++
      [columnSum (d 0) (W 0) 8] = current ++ [columnSum (d 0) (W 0) 8]
    rw [hcurrent]
  have hf : ∀ i : Nat, i < 6 →
      ForwardAdmitted
        (wordPrefix (columnSum (d i) (W i)) 9)
        (wordPrefix (columnSum (d (i+1)) (W (i+1))) 9) := by
    intro i hi
    exact numeric_forward_admitted9 (orbit n (t+i))
      (d i) (d (i+1)) (W i) (W (i+1))
      (hc i (by omega)) (hc (i+1) (by omega))
      (hw i (by omega)) (hw (i+1) (by omega))
  have hfinal := future_contains_chain 6
    [current ++ [columnSum (d 0) (W 0) 8]]
    (fun i => wordPrefix (columnSum (d i) (W i)) 9)
    hf (by
      change wordPrefix (columnSum (d 0) (W 0)) 9 ∈
        [current ++ [columnSum (d 0) (W 0) 8]]
      exact List.mem_singleton.mpr hstart)
  have hfuture := (List.all_eq_true.mp hcheck)
    (columnSum (d 0) (W 0) 8) (List.mem_range.mpr hb)
  exact (of_decide_eq_true
    ((List.all_eq_true.mp hfuture)
      (wordPrefix (columnSum (d 6) (W 6)) 9) hfinal))
    (prefix_low9 (columnSum (d 6) (W 6)) hlow)

theorem numeric_no_eleven_five_thirteen_six
    (n t : Nat) (e : Nat → Nat) (V : Nat)
    (he : Canonical (orbit n t) e V) (hV : 9 ≤ V)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n ((t+1)+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ 6 → 9 ≤ W i)
    (hprev : wordPrefix (columnSum e V) 6 = [10,6,9,2,2,3])
    (hcurrent : wordPrefix (columnSum (d 0) (W 0)) 8 = [1,7,15,11,4,5,13,6])
    (hlow : ∀ i : Nat, i < 9 → columnSum (d 6) (W 6) i ≤ 9) :
    False := by
  have hsource := numeric_previous_eight (orbit n t) e (d 0) V (W 0)
    he (hc 0 (by decide)) hV (hw 0 (by decide))
    previousA currentA optionsA hprev hcurrent checked_source_a
  have hincoming := numeric_incoming_ninth (orbit n t) e (d 0) V (W 0)
    he (hc 0 (by decide)) hV (hw 0 (by decide))
    currentA optionsA 6 16 hsource hcurrent checked_incoming_a
  have hfuture := numeric_future_ninth n (t+1) d W hc hw
    currentA [17,18] hcurrent hlow checked_future_a
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hfuture
  omega

theorem numeric_no_eleven_six_six_four
    (n t : Nat) (e : Nat → Nat) (V : Nat)
    (he : Canonical (orbit n t) e V) (hV : 9 ≤ V)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n ((t+1)+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ 6 → 9 ≤ W i)
    (hprev : wordPrefix (columnSum e V) 6 = [10,6,9,2,2,4])
    (hcurrent : wordPrefix (columnSum (d 0) (W 0)) 8 = [1,7,15,11,4,6,6,4])
    (hlow : ∀ i : Nat, i < 9 → columnSum (d 6) (W 6) i ≤ 9) :
    False := by
  have hsource := numeric_previous_eight (orbit n t) e (d 0) V (W 0)
    he (hc 0 (by decide)) hV (hw 0 (by decide))
    previousB currentB optionsB hprev hcurrent checked_source_b
  have hincoming := numeric_incoming_ninth (orbit n t) e (d 0) V (W 0)
    he (hc 0 (by decide)) hV (hw 0 (by decide))
    currentB optionsB 1 12 hsource hcurrent checked_incoming_b
  have hfuture := numeric_future_ninth n (t+1) d W hc hw
    currentB [18] hcurrent hlow checked_future_b
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hfuture
  omega

#print axioms numeric_no_eleven_five_thirteen_six
#print axioms numeric_no_eleven_six_six_four
end P196.Direct196Nongrowth.IncomingFutureElevenNinth
