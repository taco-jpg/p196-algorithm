# Original 0110 criterion: definition 和 proof contract

Status: DESIGN ONLY. The two definitions below are proposed Lean source; no new
proof, compilation, kernel replay, or publication is claimed. The physical
nine-run adapter remains owned by frontier_audit. Full 0110 ownership inquiry 1
is unresolved; this document does not extend public claim 8046546861.

## Accepted inputs 和 the sole new dependency

The four gate32 modules are accepted at source
`6e38dbf7bd87f15b7265e1ecfb9ee654c2064241`, proof receipt
`e144857128c6b80a8397a1f5db9b47eec180bb42`, run 51667897358, job 159712758052:
32 builds, four fresh replays, 28 accepted reuses, 72 endpoint audits, zero errors.
This acceptance update was supplied by root; no native proof was rerun here.

Existing APIs used directly:

- `original_reset_cut_iff r L i c ha hi` binds `OriginalResetCut r i c` to
  `carry r i = c`, including cuts 0 和 L.
- `original_nongrowth_emission_iff r L i v ha hzero hi` binds
  `OriginalNongrowthEmission r L i v` to `nextColumns r L i = v`.
- `original_nine_high_emission_iff` 和 `Original110Grammar` are accepted.
- `canonical_two_overflows_third_palindrome_iff_original` is accepted.
- `NormalizationBridge.admissible_next`, `iterPairs_representation`, 和
  `LychrelCertificates.orbit_add` supply actual admissibility, canonical
  representation, physical widths, 和 ordinary-clock composition.

The only additional mathematical API required by this consumer is the exact
contract supplied by frontier_audit:

```lean
-- Proposed adapter contract; statement only, body owned by frontier_audit.
original_nongrowth_nine_run_iff
  (r : Nat → Nat) (L a b : Nat)
  (ha : Admissible L r) (hzero : carry r L = 0) :
  OriginalNongrowthNineRun r L a b ↔
    MaximalRun (nextColumns r L) L 9 a b
```

The adapter's definition retains `a < b`, `b ≤ L`, four `OriginalResetCut`
bindings at `a`, `L-a`, `b`, `L-b`, the exact `NeutralRunInverse.Route` on
`r[a:b]`, 和 original-emitted nonnine maximality guards. It contains no chosen
physical inlet. The consumer must use this relation unchanged; it must not
replace it with an existential intermediate word or an independently selected
pair of carry bits.

## Two-step emission with only original r in the definition

`Original0110Emission r L i v` describes the coefficient after the first
nongrowing addition 和 the following overflowing addition. Its physical output
positions are 0 through L. Scalar witnesses are individually fixed by original
emission relations; there is no quantified intermediate coefficient function.

```lean
def Original0110Emission (r : Nat → Nat) (L i v : Nat) : Prop :=
  ((i = 0 ∨ i = L) ∧ v = 10) ∨
  ((i = 1 ∨ i = L - 1) ∧
    ∃ h, OriginalNongrowthEmission r L 1 h ∧ v = h - 10) ∨
  (1 < i ∧ i < L - 1 ∧
    ((∃ x y,
        OriginalNongrowthEmission r L (i - 1) x ∧
        OriginalNongrowthEmission r L i y ∧
        x ≠ 9 ∧ y ≠ 9 ∧ v = base x + base y) ∨
      ∃ a b x y,
        OriginalNongrowthNineRun r L a b ∧
        1 < a ∧ b < L - 1 ∧
        OriginalNongrowthEmission r L (a - 1) x ∧
        OriginalNongrowthEmission r L b y ∧
        ((i = a ∧ v =
            (9 + kap x) % 10 + (x + kap y) % 10) ∨
         (a < i ∧ i < b ∧ v = 18 - 9 * (kap x + kap y)) ∨
         (i = b ∧ v =
            (9 + kap y) % 10 + (y + kap x) % 10))))
```

The physical edge clauses are conditional semantics: exactness as a two-step
actual emission requires the nongrowth nine-high header below. Outside that
header this relation is just the displayed formula, with no claimed dynamics.
The natural subtraction in `h - 10` is justified by the header's actual high
value. The run-interior subtraction is the already accepted natural-valued
nine-run law; no integer boundary law is reconstructed.

The definition contains no `carry`, `nextColumns`, `Original110Grammar`,
`LocalSmallGrammar`, or arbitrary intermediate word. Unfolding its two imported
relations reaches only original coefficients, last-nonnine reset suffixes,
physical interval routes, 和 original-emitted maximality guards.

## Complete original grammar

```lean
def Original0110Grammar (r : Nat → Nat) (L : Nat) : Prop :=
  2 ≤ L ∧ OriginalResetCut r L 0 ∧
  OriginalNongrowthEmission r L 0 9 ∧
  (∃ h, 10 ≤ h ∧ OriginalNongrowthEmission r L 1 h) ∧
  (∀ i a b, 0 < i → i ≤ L →
    Original0110Emission r L (i - 1) a →
    Original0110Emission r L i b →
    a ≠ 9 → b ≠ 9 → base a + base b ≤ 9) ∧
  (∀ i a b, 0 < i → i + 1 ≤ L →
    Original0110Emission r L (i - 1) a →
    Original0110Emission r L i 9 →
    Original0110Emission r L (i + 1) b →
    (a = 0 ∧ b = 0) ∨ (9 ≤ a ∧ 9 ≤ b))
```

The terminal original reset establishes the first actual nongrowth. The next
two clauses bind the emitted nine-high prefix to that same r. The remaining
clauses impose every adjacent nonnine restriction 和 every physical triple
centered at nine on the second emitted word. Its outer coefficient is already
10, so no redundant high-outer condition is needed.

Every scalar emission has a unique actual value under the header. The two
universal clauses consequently have no free-coefficient or absent-emission
loophole. In particular, the existential h is a scalar original emission, not
an existential replacement for the complete successor.

## Minimal proof decomposition

### A. Private relation translation

For `Admissible L r`, `2 ≤ L`, 和 `carry r L = 0`, translate the displayed
`Original0110Emission r L i v` to
`OriginalNineHighEmission (nextColumns r L) L i v`.

This equivalence needs no additional intermediate overflow or nine-high
hypothesis: it translates two definitions. No bound on i is necessary, since
every nontrivial branch already carries the physical position guards. The
proof is a finite constructor translation using only the accepted pointwise
nongrowth emission equivalence 和 the pending nine-run equivalence.

- The edge 0/L clause is identical on both sides.
- The edge 1/(L-1) clause uses the unique physical emission at source index 1;
  `2 ≤ L` supplies its range proof.
- The interior reset-pair clause translates the two physical values x/y.
- The run clause translates one exact maximal interval 和 its two physical
  flank values. From `1 < a`, `a < b`, 和 `b < L-1`, both `a-1` 和 b are in
  range. The three value formulas are identical after these substitutions.

No carry recurrence, run propagation, emitted-value arithmetic, or position
cover theorem is reproved. This lemma is implementation glue; no separate
mathematical credit is appropriate.

### B. Private complete-grammar translation

For `ha : Admissible L r`, prove the exact equivalence

```text
(carry r L = 0 ∧ Original110Grammar (nextColumns r L) L)
  ↔ Original0110Grammar r L.
```

Forward: obtain the width, head nine, 和 high coefficient from the accepted
110 grammar; convert the terminal zero cut 和 two prefix values with accepted
nongrowth emission. For each adjacent/triple clause apply translation A.

Backward: obtain actual first carry zero from `OriginalResetCut r L 0` before
using any nongrowth emission formula. Translate the original prefix to the
actual successor. Use A to transfer the complete adjacent/triple clauses into
`Original110Grammar` of that one fixed successor.

This translation need not independently prove successor overflow. The accepted
110 grammar theorem already derives both later overflow events in the canonical
consumer. For a separate coefficient-only account, apply
`NormalizationBridge.admissible_next`, rewrite `nextWidth r L = L`, then use
`nine_high_prefix_forces_overflow`; this is optional reuse, not a new table.

### C. One public canonical criterion

Suggested endpoint name:
`canonical_nongrowth_two_overflows_fourth_palindrome_iff_original`.

Arguments: `(n : Nat) (d r : Nat → Nat) (L : Nat)`,
`hcan : Canonical n d L`, 和
`hrep : ∀ i, i < L → columnSum d L i = r i`.

Exact intended conclusion:

```text
(carry r L = 0 ∧
 carry (nextColumns r L) L = 1 ∧
 carry (nextColumns (nextColumns r L) L) (L + 1) = 1 ∧
 Palindrome (orbit n 4))
  ↔ Original0110Grammar r L.
```

The RHS is entirely original data. The actual pipeline occurs only on the
semantic side of the endpoint. No fourth-carry hypothesis, first-hit
minimality, or arbitrary realization of a successor is added.

Proof skeleton:

1. Obtain original admissibility using `NormalizationBridge.canonical_admissible`
   和 `NormalizationBridge.admissible_congr` exactly as in the accepted 010
   canonical endpoint.
2. Obtain the actual first successor's canonical representation from
   `iterPairs_representation n d r L 1 hcan hrep`.
3. In each direction recover `carry r L = 0` first. Rewrite its physical width
   from `nextWidth r L` to L in the canonical representation 和 column equality.
4. Apply accepted `canonical_two_overflows_third_palindrome_iff_original` at
   original integer `orbit n 1`, the actual successor digits, coefficient word
   `nextColumns r L`, 和 physical width L.
5. Rewrite `orbit (orbit n 1) 3` as `orbit n 4` with
   `LychrelCertificates.orbit_add`, then combine with B.

This reuses the accepted exclusion of an overflowing palindrome after an
actual overflow. No separate fourth-carry assumption or new palindrome
classification is needed. A clock specialization at `orbit 196 t` is a
subsequent transport, not another source-language obligation.

## Physical boundary audit

- Width 1 is excluded by the displayed header. Width 2 cannot satisfy it:
  the actual successor is admissible at unchanged width 2, so its index 1
  equals its nine-valued index 0, contradicting highness. The accepted
  `nine_high_prefix_forces_overflow` already proves the derived bound `3 ≤ L`.
- Width 3 has no strict interior output position `1 < i < L-1`; its four
  edge positions are 0, 1, 2, 3. The two high source guards coincide, which
  the accepted nine-high edge theorem handles.
- The first successor's initial 和 terminal nine-runs are singleton runs at
  indices 0 和 L-1. Their touched output positions are exactly the four
  explicit edge cases. They must not be fed to an internal-flank formula.
- Any remaining output touched by a nine at the current or preceding source
  position is covered by the accepted nine-high position-cover proof.
  Translation A preserves that coverage instead of reproving it.
- Internal maximal intervals satisfy `1 < a` 和 `b < L-1`. Both boundary
  emissions a/b are included. A singleton has no interior emission but retains
  both boundary formulas. The right boundary b is an output position, although
  the nine-run itself is half-open `[a,b)`.
- The pair clauses include i=1 和 i=L. The triple clauses include i=1 和
  i=L-1 when their neighbors exist; they exclude only the two outer centers.
- Odd-width center parity, reflected overlap, 和 possible equality of original
  reset cuts remain properties of the same actual admissible word. No two
  copies of a port or coefficient can be chosen independently.

## Stronger original prefix: reuse only

After grammar B identifies the actual prefix, accepted `incoming_nine_high`
can be used directly with the header's emitted h. Original admissibility 和
actual successor admissibility give h ≤ 18. Its overflow-predecessor branch
contradicts the already established first carry zero. Its remaining branch is

```text
r 0 = 4,
r 1 = 10 + h / 2,
carry r (L - 2) = h % 2,
10 ≤ h ≤ 17.
```

`original_reset_cut_iff` replaces the displayed actual carry with
`OriginalResetCut r (L-2) (h % 2)` if an entirely original structural statement
is desired. In particular `15 ≤ r 1 ≤ 18`. This sharper prefix is a derived
restriction; its classification must not be independently reconstructed.

For the least-first-hit consumer, this is an exact source description of the
0110 branch. It does not prove that the actual 196 orbit enters or avoids the
language. Accepted 110 nonpalindrome facts apply to ordinary outputs 2 和 3;
the derived original prefix can also exclude output 1 by the existing ordinary
palindrome characterization. No statement about all earlier times follows.

## Inspected source pins

- `OriginalNongrowthEmission.lean`: 5279 bytes,
  `3662619db932307e9cc0bf6eb77c46de081e2df44548324246ff4aad8f655c05`.
- `OriginalNongrowthGrammar.lean`: 4344 bytes,
  `d25d9744f7b6dabf98292c77292f363913bc3e2ca382b04259df43e9fafae2c3`.
- `OriginalNongrowthCanonical.lean`: 6174 bytes,
  `c01f27f35bbb4d7f240ceae00e87b125a288fd13d2b93f606d5d7bbf2d11f513`.
- `OriginalNineHighEmission.lean`: 11843 bytes,
  `3e04516aad96d4f8cf3496a2106532328c0b36cd65508b333ba14845a133f8f8`.
- `OriginalSourceGrammar.lean`: 4006 bytes,
  `f69d123c87386191fcdd820d9502417d32d1fa819f5b4b812c3fa75c9b4c462d`.
- `OriginalSourceCanonical.lean`: 4833 bytes,
  `bf146d6ad8064bfd379fd35dd3d432baf91e5c3b1f3a26b36fefbfba74b7d4f3`.
- `IncomingNineHigh.lean`: 6915 bytes,
  `98b92228bbbb16d7bfa9bca6b14f799307effd4257a8bb79ab8337181c47d4a7`.

All inspected sources are under `lean/P196/Direct196Nongrowth/`. Their historical
header comments are retained verbatim in the repository; current acceptance is
as recorded above. No accepted source or other agent's draft was edited.
