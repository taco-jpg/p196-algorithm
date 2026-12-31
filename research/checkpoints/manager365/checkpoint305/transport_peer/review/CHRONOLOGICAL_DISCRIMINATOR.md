# Chronological discriminator for the complete tiled mask family

Status: algebraic/source assessment; no new Lean or native admission. This note is separate from the Agent392 transport review.

The frozen oldest word has L(k) = 264k + 261 和 B = 11(k + 1) copies of its 21-coefficient base profile, separated by zeros. The base coefficient sum is 148. Since 10 = 1 modulo 9, the complete paired-coefficient value satisfies

    value(A_k, L(k)) = 148B = 8(k + 1) (mod 9).

For every SAME canonical decimal realization N of A_k, that paired value is N + reverse(N). Reversal preserves residue modulo 9. Consequently

    N = 4(k + 1) (mod 9).

Accepted Foundation source 8a865176625283648a8a20dd2411ed77670eb0a2 contains Lychrel196.step_mod9:

    step n % 9 = (2 * n) % 9.

Induction at the unchanged actual age tau therefore gives

    orbit 196 tau = 7 * 2^tau (mod 9).

An actual occurrence of this family at the SAME tau necessarily satisfies

    4 * (k + 1) = 7 * 2^tau (mod 9).

No independent clock or carry inlet may replace tau. This uniformly excludes every parameter with 3 dividing (k + 1), because 196 和 2 are both nonzero modulo 3. It does not exclude every remaining parameter or any full original branch.

This is a seed-dependent chronological phase, not another incoming-prefix lookup. The binary parent masks cannot remove it: every complete parent of the SAME A_k is nongrowing, so its one-step earlier numeric residue is 2 * (k + 1) modulo 9 和 obeys the same chronological doubling law.

The earlier convenient width-compatible age 2 * L(k) - 2 is merely a witness for inequalities. It is not an actual clock. If that particular age were additionally identified with the actual age, its residue class modulo 6 would be 4 和 the phase condition would require k = 0 (mod 9). The family construction supplied no such actual identification. This conditional observation cannot be promoted to an exclusion at all allowable ages.

The remaining missing datum is one SAME root-anchored history from 196, or from the accepted exact canonical state at age 100, through the actual age 和 complete digit allocations. Static FwdW3 membership, width bounds, residue-11 zero, 和 the exhaustive immediate incoming mask paths do not establish that history. The mask equivalence characterizes one whole incoming layer; it does not establish reachability from 196.

A further chronological invariant would need an initialization theorem at that fixed seed 和 a closure theorem for the actual full growing/nongrowing updates. An alternative would be a uniform backward-rank obstruction covering every allowed mask path. Neither theorem is established by the current family. A fixed number of additional compatible ancestors would not discharge this obligation.

Formalization qualification: the displayed all-parameter residue calculation is an algebraic consequence of the frozen complete profile 和 the accepted modular step. A standalone Lean bridge for the tiled coefficient modulo-9 induction was not authored or executed in this review. No claim is made that the entire tiled family, every mask, or the original P196 branch is excluded.
