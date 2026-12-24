# Certificate and Exclusion: independent source review

Status: **PASS for source specification and wrapper correspondence only.**
No Lean compiler, native evaluator, or kernel replay was invoked for this review.
The finite certificate remains an unverified obligation until its complete strict build,
same-object replay, and imported-axiom audit succeed.

Reviewer: `/root/boundary_converse`.

## Exact reviewed sources

| Module | SHA256 |
| --- | --- |
| `P196.NeutralNineBoundaryClock.NineteenLiteral.Certificate` | `12824a27e02b89bd22e965f54530c138549c217e3c4fe29bbc313ff863ad307a` |
| `P196.NeutralNineBoundaryClock.NineteenLiteral.Exclusion` | `7ffee9ad6049624ee925d6cad80b20e027a4c2ec1572c2bed1e9a51f8487e926` |
| unchanged `P196.NeutralNineBoundaryClock.NineteenLiteral.Domain` | `2e663c3107565985b4c5e0f545705ca56a93a908282e2c91d01b070888ab75fd` |
| unchanged `P196.NeutralNineBoundaryClock.NineteenLiteral.Actual` | `d177be8ba5e14b2854f47da7a7bc13f0d9d39e9746a4a38b9b986e3df5b67fa0` |

The working Domain and Actual source bytes equal their frozen six-module CI-stage
counterparts. This review did not alter those files or the frozen stage.

## Five public endpoints

All names below are in namespace `NeutralNineBoundaryClock.NineteenLiteral`.

1. `survivors_eq_nil` in Certificate has statement `survivors = []`.
   Its only proof command is `decide +kernel`.
   No new transition predicate or arithmetic mirror supplies this result.
2. `follows_228_eq_false (x t : Nat) (hx : x < 19) (ht : t < 76)` concludes
   `originalFollows 228 t (x :: List.replicate 19 9) = false`. It applies the
   unchanged `rejects_of_survivors_nil` to `survivors_eq_nil` with precisely these
   four arguments.
3. `no_literal_row P hw hL t ht x` concludes
   `P t ≠ x :: List.replicate 19 9`. Here
   `hw : ∀ t, t < 228 → (P t).length = 20`, `hL : LeftCaps228 P`, and `ht : t < 228`.
   It is exactly `no_literal_row_of_empty survivors_eq_nil P hw hL t ht x`.
4. `tail_at_most_eighteen P hw hL t ht` concludes `tailNines (P t) ≤ 18`
   under those same physical hypotheses. It is exactly the corresponding
   `_of_empty` theorem with the finite certificate supplied.
5. `predecessor_ne_none P hw hL t ht s p hgood hreal` concludes `p.previous ≠ none`,
   where `hgood : GoodPredecessor t s p` and `hreal : RealizesBoundary P t s`.
   It uses the same supplied `P`, `t`, `s`, and `p` without replacement or a new
   existence witness. A separate `RealizesPredecessor` premise is not required:
   the inherited proof uses the none branch of `GoodPredecessor`, which forces
   `s.run = 19`, and the supplied boundary realization, which equates that run to
   `tailNines (P t)`.

The registry uses the actual declaration namespace shown above. All five endpoints have matching
`#print axioms` commands in the two new sources.

## Literal coverage and original predicate

Domain constructs `literalStarts` by the product of `List.range 19` and
`List.range 76`, covering every coefficient `0 ≤ x < 19` and frame phase
`0 ≤ t < 76`, hence 1444 starts. The coefficient 9 is included as well.
The survivor filter directly invokes `originalFollows 228` on the original word.
`originalFollows` is a transparent reference to the existing private
`NonSaturation.follows`; its recursion calls the original `checkEdge` and
`nextFree`. The actual low carry, complete prefix/suffix guards, frame window,
and crop therefore remain the original acceptance obligations.

The review does not treat an exploratory external scan or a copied arithmetic
implementation as a proof of emptiness. The sole finite obligation is the actual
Lean equality in Certificate.

## Physical indices and absence of a carry-clock premise

The existing `LeftCaps228` definition relates `P t` to `P ((t+1)%228)` for
`t < 228`. Its helper `NonSaturation.row P t` is exactly `P (t%228)`.
The unchanged Actual adapter reuses the existing `actual_follows` theorem as
`originalFollows n (t%76) (P (t%228)) = true`. Only the exterior frame phase is
reduced modulo 76. No equality `P (t+76) = P t` or shorter physical row period
is introduced.

In the literal-row contradiction, boundedness is obtained from `(hL t ht).1`,
so the supplied coefficient automatically satisfies `x ≤ 18`. The actual trace
uses 228 edges and the same row, and the finite certificate is applied at
`t%76`; the physical index simplifies with the existing `ht : t < 228`.

None of the three Exclusion signatures adds an odd-edge carry equality,
independent carry stream, boundary clock, chosen target row, or replacement
predecessor. Imported definitions containing unrelated carry-clock theorems do
not become premises of these wrappers.

## Registry and validation scope

`registry-fragment.json` registers exactly two new modules, Certificate and
Exclusion, and exactly the five public endpoints reviewed here. Domain and
Actual remain unchanged imports and are not re-registered by this fragment.
Their complete exact dependency closure still belongs to the eventual native gate.

Static checks compare source hashes, imports, names, endpoint ownership, and
the source copies. They are not a successful compilation, replay, axiom audit,
or proof of the 196 conjecture. No frozen-stage mutation or remote publication
was performed.
