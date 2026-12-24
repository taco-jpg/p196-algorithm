# Original full-seam extraction into LEFT20

Status: a complete Lean proof draft, awaiting actual strict compilation,
official same-object replay, 和 imported endpoint audits. This document
does not claim Lean acceptance or a resolution of P196.

## Exact source 和 target

At one original literal edge, write

\[
Q=(P\mathbin{++}[9,9])\mathbin{++}(9::R),\qquad
Q'=(P'\mathbin{++}[9,9])\mathbin{++}(9::R').
\]

The complete original hypothesis is `Accept f Q Q'`. It includes source
coefficient bounds, the actual physical high guard, the complete window
equality with its original crop, 和 the physical low guard. The generic
theorem assumes `P.length = P'.length`; specialization to LEFT20 uses
`P.length = P'.length = 20`.

The frame hypotheses are only the accepted structural facts: both
external inlets are bits, the two branches of each high border have
equal lengths, the high border lengths sum to one, 和 the target border
lengths sum to one. At the literal frame these follow from the existing
`N76UniformCapGluing.table_shape` theorem. No cap predicate from that
namespace is used.

Define the actual split words 和 carries:

\[
A=P\mathbin{++}[9,9],\quad B=9::R,\quad
c_L=\operatorname{exitCarry}(A,f.\mathrm{lowIn}),\quad
c_R=\operatorname{exitCarry}(B^{\mathrm{rev}},f.\mathrm{highIn}).
\]

These carries are computed from the original full source. They are not
chosen normalization inputs.

## 1. LEFT acceptance without a right-boundary premise

The accepted `PeriodicCapGluing.frameWindow_join` identity expresses the
full original window as the synthetic LEFT window followed by the tail
of the synthetic RIGHT window. `target_join` expresses the same split
for the actual target word.

The accepted private length lemmas give the LEFT window length
`A.length + 1` 和 LEFT target length `ZA.length + 1`. Since the source
和 target prefixes have equal lengths, `List.append_inj_left` identifies
the entire LEFT window with its target. This reasoning does not use the
discarded RIGHT output coefficient.

The LEFT source bound is inherited from the full source bound. The
original high guard is inherited through the accepted normalization
identity

\[
\operatorname{exitCarry}((A\mathbin{++}B)^{\mathrm{rev}},f.\mathrm{highIn})
=\operatorname{exitCarry}(A^{\mathrm{rev}},c_R).
\]

The synthetic LEFT suffix guard is true by its existing definition.
These facts give `accept_left_of_full`. No `hboundary` parameter occurs
in its statement, 和 no synthetic RIGHT `Accept` is required or proved.
The two existing private length declarations are forwarded by their
exact imported private names, using the established reuse mechanism.

## 2. Actual collar digits

Source boundedness 和 the two external inlet bounds imply that every
normalization carry used here lies in `{0,1}`. A coefficient 9 preserves
such a carry, 和 emits the digit `9*(1-c)`.

For the first coefficient of `B=9::R`, its forward normalized digit is

\[
\mathrm{lowB}=9(1-c_L).
\]

Let `d = exitCarry R.reverse f.highIn`. The final coefficient 9 of
`B.reverse` preserves `d`, so `cR=d`. Therefore the first coefficient
of the reversed high normalization of `B` is

\[
\mathrm{highB}=9(1-c_R).
\]

The word `A` ends in two nines. Normalizing its reverse from the actual
carry `cR` begins with two copies of `9*(1-cR)`. Consequently the final
coefficient of its reversed normalization is

\[
\mathrm{highA}=9(1-c_R)=\mathrm{highB}.
\]

These are the exact witnesses supplied to the accepted joining identity.
No reset rule asserting the same exit for both possible incoming carries
is used; coefficient 9 preserves the incoming carry.

## 3. The retained LEFT output forces complementarity

The left-only extraction first gives

```
Accept (PeriodicCapGluing.leftFrame f cR
  (9*(1-cL)) (9*(1-cR)) 9) A ZA.
```

The auxiliary `left_window_last` lemma uses `List.zipWith_append` on the
exact two normalized operands. The forward operand ends in `lowB`.
The high operand ends in `highB`: if the original high-right border is
empty this follows from `highA=highB`; otherwise its synthetic padding
ends in `highB`. The equal operand lengths follow from the original
high-border length sum. Thus the final LEFT output coefficient is

\[
9(1-c_L)+9(1-c_R).
\]

The exact LEFT target ends in 9. If its right border is empty, the last
coefficient is the last of `ZA=P'++[9,9]`; otherwise it is the final
synthetic target padding coefficient, also 9. Equality of the two LEFT
words therefore gives

\[
9(1-c_L)+9(1-c_R)=9.
\]

With both carries bounded by one, this implies `cR=1-cL` 和 `1-cR=cL`.
Substituting only after this derivation produces exactly

```
PeriodicCapGluing.leftFrame f (1-cL) (9*(1-cL)) (9*cL) 9.
```

At `f=tableFrame (t%76)`, this is the existing `leftFrameAt t cL`, with
`cL=leftCarry P t`. The discarded RIGHT coefficient has played no role
in proving its own compatibility.

## 4. All228 original rows

`left_caps_of_full_seam` applies the single-edge theorem at every
`t<228`, with target index `(t+1)%228`. The row at227 therefore targets
the original row0. The functions `P` 和 `R` are arbitrary independent
row functions; no relation between rows76 apart is assumed.

`left_caps_of_original_trace` accepts a separately supplied original
trace `Q`, its original `Accept` edge at each row, 和 the factorization
`Q t=P t++[9,9,9]++R t` at every actual row. Its conclusion is exactly
the previously defined `LeftCaps228 P`.

## Required hypotheses 和 limits

- The three-nine collar is required at both source 和 target rows.
  Two nines belong to the fixed LEFT20 source/target buffer; the third
  begins the remaining right word. A two-nine collar alone does not
  supply the stated split into that same LEFT20 window.
- Prefix width20 is explicit in the literal corollaries. The generic
  extraction needs only equality of source 和 target prefix lengths.
- No right-word length restriction is needed. Its source coefficient
  bounds already follow from original full acceptance.
- The proof supplies a necessary LEFT20 cap from an existing full
  trace with the stated collar. It does not construct that trace or
  prove that an arbitrary full seam has this collar.
- Spatial complementarity across the split is distinct from the odd
  temporal carry-clock hypothesis used by some later boundary results.
  This module does not prove that temporal hypothesis.
- No `UniformCaps`, `Caps228`, `ResetTiles`, synthetic RIGHT acceptance,
  cycle census, or finite-cap search is used as an assumption.
- All five new endpoints remain uncompiled until their own real gate.
  The accepted dependencies retain their existing source/object receipts.

## Public Lean endpoints

Namespace: `NeutralNineLeftCharge.FullSeamExtraction`.

1. `accept_left_of_full`
2. `neutral_left_of_full_accept`
3. `left20_of_full_seam_edge`
4. `left_caps_of_full_seam`
5. `left_caps_of_original_trace`
