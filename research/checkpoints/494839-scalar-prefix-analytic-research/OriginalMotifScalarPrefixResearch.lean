import P196.OriginalForwardImage.TransducerLists

/-!
SOURCE_ONLY_UNCOMPILED. Exact finite scalar left-prefix research model.
Every generated candidate retains the original Transition and PairPath.
No suffix, true center, full MotifEdge, safety or original196 ancestry is
inferred. The separate JavaScript acyclicity diagnostic at lengths 1..5 is
computational evidence only; no finite or arbitrary-length exclusion is
asserted by this file.
-/
namespace P196.OriginalMotifScalarPrefixResearch

open Agent107.FoldedTransducer P196.OriginalForwardImage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Complete original prefix witnesses for a supplied input word. -/
def certifiedPaths (s : State) :
    (xs : List Nat) → List {p : State × List Nat // PairPath s xs p.2 p.1}
  | [] => [⟨(s, []), PairPath.nil s⟩]
  | a :: xs =>
      [0, 1].flatMap fun h =>
        let t := nextState s a h
        if he : Transition s a t then
          (certifiedPaths t xs).map fun z =>
            ⟨(z.val.1, emit s a t.high :: z.val.2),
              PairPath.cons he z.property⟩
        else []

/-- Original scalar prefix and singleton loop, with zero left gain.
The scalar output is the opposite 6/12 coefficient. -/
structure ScalarPrefixStep (q : Nat) (xs : List Nat) where
  output : List Nat
  growth : Nat
  port : State
  scalar : q = 6 ∨ q = 12
  growth_bound : growth ≤ 1
  prefix : PairPath (initial growth) xs output port
  loop : PairPath port [q] [18-q] port

/-- Enumerate only candidates carrying actual original path proofs. -/
def certifiedSteps (q : Nat) (xs : List Nat) :
    List (ScalarPrefixStep q xs) :=
  if hq : q = 6 ∨ q = 12 then
    [0, 1].attach.flatMap fun h =>
      (certifiedPaths (initial h.val) xs).flatMap fun z =>
        if ht : Transition z.val.1 q z.val.1 then
          if ho : emit z.val.1 q z.val.1.high = 18-q then
            [{ output := z.val.2
               growth := h.val
               port := z.val.1
               scalar := hq
               growth_bound := by
                 have hh : h.val = 0 ∨ h.val = 1 := by
                   simpa using h.property
                 rcases hh with hh | hh <;> omega
               prefix := z.property
               loop := by
                 simpa only [ho] using
                   (PairPath.cons ht (PairPath.nil z.val.1)) }]
          else []
        else []
  else []

/-- Executable endpoint list; all entries came from original path witnesses. -/
def successors (q : Nat) (xs : List Nat) : List (Nat × List Nat) :=
  (certifiedSteps q xs).map fun s => (18-q, s.output)

/-- A bounded search program only. An empty endpoint list is not promoted
to an all-length or full-frame theorem. -/
def endpoints : Nat → Nat → List Nat → List (Nat × List Nat)
  | 0, q, xs => [(q, xs)]
  | n+1, q, xs =>
      (successors q xs).flatMap fun s => endpoints n s.1 s.2

/-- Every explicit generated step keeps the exact original loop and prefix. -/
theorem generated_step_original (q : Nat) (xs : List Nat)
    (s : ScalarPrefixStep q xs) :
    s.growth ≤ 1 ∧
    PairPath (initial s.growth) xs s.output s.port ∧
    PairPath s.port [q] [18-q] s.port :=
  ⟨s.growth_bound, s.prefix, s.loop⟩

#print axioms P196.OriginalMotifScalarPrefixResearch.certifiedPaths
#print axioms P196.OriginalMotifScalarPrefixResearch.certifiedSteps
#print axioms P196.OriginalMotifScalarPrefixResearch.generated_step_original

end P196.OriginalMotifScalarPrefixResearch
