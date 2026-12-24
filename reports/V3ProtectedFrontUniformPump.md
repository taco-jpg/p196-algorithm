# Fixed-time original-family pump obstruction

## Verification status 和 exact dependency

The source `lean/P196/V3ProtectedFront/UniformPump.lean`, blob `3548cc2e9c2b5c3507ab842456c4dc467d837c1a`, passed compilation, official replay 和 both endpoint audits. It is included unchanged in accepted sourcea104fe9, run51537812490. Exact complete receipt: reports/verification/V3ProtectedFront_a104fe9_full.zip. No new finite-state computation was needed.

Its sole import is `P196.V3ProtectedFront.ReturnTiming`, unchanged from accepted source `180769d9d2749fa77b8ae7711dadb7da11f83234` (gate23, run51534837092). That source already proves actual ordinary source-family timing and excludes a nondecreasing exterior before the exact protected contact time.

The current registry and issue481 were checked before drafting. No uniform-pump endpoint was present. The separate arbitrary-W20-cap projection and construction work remains with its existing owners.

## Exact mathematical statements

Write
\[
F(q,o,k,c)=\texttt{SourceCapture.originalValue}(q,o,k,c),
\]
where \(o\ge1\) is the actual outer reserve and \(c\in\mathrm{Fin}\,2\) selects one of the two already captured original suffix families. Let \(\mathcal O_T\) be the ordinary decimal reverse-and-add orbit after exactly \(T\) steps.

### Eventual exact decrement

For arbitrary natural \(q,k,q',k',T,a,b\) and either source and target suffix choice, if \(T\le a\) and
\[
\mathcal O_T F(q,a+1,k,c)=F(q',b+1,k',d),
\]
then
\[
T\equiv0\pmod {88},\qquad b+T/88=a.
\]

This is `original_large_return_decrement`. The sufficient size condition ensures
\(T<88(a+1)+79\), so the already verified before-contact theorem supplies
\(T+88b=88a\). Only constant-modulus natural arithmetic remains.

For a positive \(T\), such a return therefore spends exactly \(T/88\) outer tiles, a strictly positive number. If \(T\) is not divisible by 88, there is no such large-source return at all. The statement does not assert existence when the divisibility and decrement conditions hold.

### No uniform nondecreasing pump, even after a cutoff

Fix \(T>0\) and an arbitrary cutoff \(A\). Permit all of the following to depend arbitrarily on the source index \(a\):

- source neutral and inner reserves \(q(a),k(a)\);
- target neutral, outer-index, and inner reserves \(q'(a),b(a),k'(a)\);
- source and target suffix choices \(c(a),d(a)\in\mathrm{Fin}\,2\).

If \(a\le b(a)\) for every \(a\ge A\), it is impossible that
\[
\mathcal O_T F(q(a),a+1,k(a),c(a))
 =F(q'(a),b(a)+1,k'(a),d(a))
\]
holds for every \(a\ge A\).

This is `no_uniform_nondecreasing_original_pump`. Its single witness index is \(a=A+T\), which is both past the cutoff and large enough for the verified protected interval. With cutoff 0 this is exactly \(a=T\). The proof directly applies `ReturnTiming.original_no_nondecreasing_return`; it does not reconstruct the front, phase, potential, or physical orbit proof.

A fixed nonnegative outer shift is already the instance \(b(a)=a+g\). No separate shift corollary is needed to repeat that argument.

## Integration endpoints

The protected-front registry audits these exact endpoints:

1. `V3ProtectedFront.UniformPump.original_large_return_decrement`
2. `V3ProtectedFront.UniformPump.no_uniform_nondecreasing_original_pump`

The original verified sources remain unchanged.

## Scope

These are necessary return restrictions for the two precise original families. The target may change neutral reserve, inner reserve, and either of those two suffix choices. Arbitrary suffix words, arbitrary W20 caps, the complete source number 196, and all-time nonpalindromicity are outside these statements.

The result rules out a uniform positive-time source-family pump whose exterior never decreases, including a pump claimed only for sufficiently large exterior reserves. It does not rule out an individual later return after protected contact, a positive fixed-time decrementing return satisfying the exact budget, or a different construction outside these captured source families.
