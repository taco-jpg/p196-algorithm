# A product prefix one, three, six forces fourth label zero

## Status and exact scope

This is a new source-only product-path theorem. It has one public endpoint and seven explicit arguments. It has not been compiled, replayed, or given a native axiom report. Its construction does not modify the current eighteen-module candidate, any active controls, or any original-provider ledger.

The module is `P196.Direct196Nongrowth.OneThreeSixProductFourth`. Its public theorem is `Direct196Nongrowth.OneThreeSixProductFourth.product_one_three_six_fourth`:

```lean
(e : Nat → Nat) (L : Nat) (hL : 4 ≤ L)
(hpath : TerminalProductPath e L)
(h0 : e 0 = 1) (h1 : e 1 = 3) (h2 : e 2 = 6) :
e 3 = 0
```

The source imports only the accepted product-path owner `P196.Direct196Nongrowth.FiveGrowingTerminalProduct`. The complete path hypothesis remains the exact original definition: there is one state function `s`, with `s 0 = 0`, `s L = 0`, and an original product edge at every index below `L`. Only indices zero through three are used. The endpoint at length L is retained, although this necessary prefix consequence does not need it.

## Reused context and attribution

The complete accepted TripleProduct, two-track Basic, InverseFibers, and path-owner source texts are preserved with exact byte, SHA256, and Git identities in the contract. Their original proofs are not executed again.

Three private helper declarations are copied byte-for-byte from the previously source-reviewed OneThreeElevenProductFourth source: `high_le_one`, `edge_data`, and `three_forward_lows`. The prior independent15 receipt is bound explicitly. This is source reuse, not a claim that the prior donor has native acceptance, and it receives no new proof credit.

The new proof uses the original public `one_target` theorem and `pack3_projections`. It uses the exact product outputs and all relevant original quotient guards. The module introduces no resource option, axiom, custom elaborator, or aggregate finite decision procedure.

## The shared state at index three is exactly eight

The original first edge has label one and begins at state zero. The public `one_target` theorem leaves state zero or sixteen at index one. Both have forward low bits zero, zero, zero. The copied label-three helper therefore gives forward low bits zero, zero, one at the SAME state `s 2`.

For the edge with label six, let A, B, and C denote the high bits of its next state. Each is a natural number at most one. Using the existing remainder definitions with current low bits zero, zero, one, the three successive outputs are exactly:

- first output: `12 + A`;
- second output: `4 + 2*A + B`;
- third output: `9 + 4*A + 2*B + C`.

The third output is at most nine by the original edge predicate. Nonnegativity therefore forces `A = B = C = 0`.

The three original forward quotient guards now give the next low bits directly:

- `6 / 10 = 0`;
- `12 / 10 = 1`;
- `(4 + 1) / 10 = 0`.

Thus the next three two-bit states have values zero, two, zero. The unchanged packing identity with weights one, four, and sixteen gives `0 + 4*2 + 16*0 = 8`. The actual source retains the exact internal conclusion `s 3 = (8 : ProductState)`; it does not replace this state by an independently selected witness.

## Every product edge out of state eight has label zero

Let x be the next label, alpha, beta, and gamma its next state's high bits, and y and z the first and second intermediate outputs. At source state eight, the low bits are zero, one, zero and the high bits are all zero. These six decoder values reduce by reflexivity.

The three backward quotient guards yield:

```text
x + alpha <= 9
y + beta <= 9
z + gamma <= 9
```

The first output consequently satisfies `y = 2*x + alpha`.

The possible wrap at y = 9 must be handled explicitly. If y is nine, the second bound forces beta to zero. The exact second remainder output becomes `(9 + 1) % 10 + (9 + 0) % 10 = 9`, so z is nine. The third bound then forces gamma to zero. The final output is eighteen, contradicting its original bound of nine. Therefore y is at most eight.

With y at most eight, the remaining outputs have no wrap:

```text
z = 2*y + 1 + beta
thirdOutput = 2*z + gamma <= 9
```

These natural-number inequalities imply z is at most four and y is at most one. Since `y = 2*x + alpha`, x must be zero.

This is a symbolic quotient/remainder argument. No symbols, states, carry ports, or complete histories are enumerated. The special y = 9 contradiction is a single algebraic case, not a finite census.

## Public composition and audit

The public proof opens the supplied path once and obtains four adjacent edges from that same state function. Width at least four discharges every index bound, including the width-four boundary. The first three edges give `s 3 = 8`; the next edge is rewritten through that exact equality and the private zero-label consequence applies. Its original label equation transfers `x3.val = 0` to `e 3 = 0`.

The separate audit repeats the complete public type and applies the theorem to `e L hL hpath h0 h1 h2` in that order. Its single axiom query is fully qualified. The source and audit retain only `autoImplicit false` and `Elab.async false`; no heartbeat, stack, synthesis, recursion, or memory limit is changed.

## Complete construction conservation

Six unique ordered source spans transform the complete reviewed OneThreeEleven source into this module: documentation, opening namespace, the label-six exact-state proof, the next-edge zero proof, the public full7 proof, and the closing namespace. The complete before and after spans and a pure replay/inverse helper are embedded in the contract.

Both full-document directions are exact. Deleting the six complete spans from each side leaves identical 1,891-byte outside texts with SHA256 `990af99e92273d7b42fd2fc786f9d341c56f285abfea10756261662d9da6f2d6`. The three copied helper declarations and the import/open/options context remain literal.

The packet records 28 author source-consistency and mathematical checks. Independent review and native compilation remain separate pending steps. The theorem is a necessary condition on the supplied product path; no orbit realization, physical predecessor, first-hit consequence, or converse is asserted. The later physical p-third-twelve application belongs to its separately coordinated consumer.
