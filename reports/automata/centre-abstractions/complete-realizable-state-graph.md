# Complete realizable center abstraction

## Source and scope

This package completes [REPORT_216](../../obstructions/finite-centres/centre-abstraction-and-run-renewal-paper.md), Theorems 2 and 3. It reuses the existing complete next-palindrome criterion, canonical decimal representation, full-word carry normalization, exact center identities, and realization theorem for admissible folded words. The source's Theorem 1 was already formalized; it is imported rather than re-proved.

The retained state is exactly digit-length parity and the single central folded coefficient. There are ten odd states `O_0,O_2,...,O_18` and nineteen even states `E_0,...,E_18`. `State` is `Fin 29`: indices 0 through 9 encode `O_(2i)`, and indices 10 through 28 encode `E_(i-10)`. `Matches` requires the actual width parity and the actual central coefficient to equal these two data. It contains no restriction on the exterior, carries, or future evolution.

`state_exists` and `state_unique` show that every admissible positive folded word has exactly one such state. Odd-center evenness comes from actual folded-word admissibility. The formal edge relation is the source's exact table:

| Source | No overflow | Overflow |
| --- | --- | --- |
| `O_r`, r at most 8 | `O_(2r)` or `O_(2r+2)` | Every `E_z` with r at most z at most r+10 |
| `O_r`, r at least 10 | `O_(2r-20)` or `O_(2r-18)` | Every `E_z` with r-10 at most z at most r |
| `E_s`, s at most 8 | `E_(2s)` or `E_(2s+1)` | `O_(2s)` |
| `E_9` | `E_0` or `E_18` | `O_0` or `O_18` |
| `E_s`, s at least 10 | `E_(2s-19)` or `E_(2s-18)` | `O_(2s-18)` |

## Actual soundness at every width

`Actual.lean` derives the table from the existing `DecimalDigits.carry` recurrence on the entire input. For odd width, the no-overflow center is twice the actual center output digit. With overflow and width at least three, the new center is the sum of the old center digit and its neighboring output digit; their incoming carries are the actual scans through the preceding columns. The finite arithmetic lemmas cover all bounded neighbor coefficients, both carry bits, and both low/high central ranges.

Width one is handled separately. Its only entering carry is zero, and overflow makes the new central pair equal to the old coefficient modulo ten plus one. This lies in the stated odd-to-even interval. Thus the proof does not silently assume a neighboring central column exists.

For even input width, the two central input coefficients coincide by actual reflection symmetry. The next central coefficient is the sum of their output digits without overflow and twice the second digit with overflow. The proof derives both digits from consecutive actual carry recurrences, including the neutral coefficient nine. Width two is included; its actual entering carry is the boundary zero.

`transition_sound` combines these identities with the computed final carry and computed next width. It does not select an overflow mode or assume a carry pattern. It applies to every admissible folded word, without a width cap or restrictions on any exterior coefficient.

## Every edge is concretely realized

`Data.lean` supplies one literal source fixture for every listed edge. Each is one of the paper's symmetric words

\[
[v,u,s,r,s,u,v]\quad\text{or}\quad[v,u,s,s,u,v],
\]

where v is 1 or 10, u is 0 or 10, and the other coefficients have their stated ranges. The auxiliary script that selected these 188 representatives is not trusted. `fixture_checked` is a kernel-checked finite theorem over every pair of the 29 states. For each edge it checks the literal word's positive length and outer coefficient, every coefficient bound, full reflection symmetry, center parity, source state, actual normalized successor width, and successor state. Its computations use the existing full-word `carry`, `nextWidth`, and `nextColumns` definitions. There is no substituted transition lookup in the normalization step.

`valid_admissible` turns the finite checks into the full admissibility proposition. `concrete_of_word` then uses the existing general positive-integer realization theorem and the ordinary-step representation theorem. Every abstract edge therefore has an actual positive canonical decimal input and its actual successor as a witness.

Conversely, `numeric_transition_sound` takes arbitrary canonical representations of an ordinary integer and its ordinary successor. Canonical length uniqueness and bounded digit-value injectivity identify their columns with the computed normalized output, after which `transition_sound` applies. The public equivalence is

\[
\texttt{Edge s t}\iff\texttt{ConcreteEdge s t}.
\]

The concrete relation quantifies over actual integers and both canonical digit representations. Canonicality already forces positive input. The enumerated state list has exactly 29 entries; the duplicate-free edge list has exactly 188 entries and membership is equivalent to `Edge`. Thus the count is a count of actual realizable state transitions, not merely of a proposed combinatorial table.

## Exact safety and both closure rounds

`Safe s` means the central folded coefficient is at least ten and differs from eleven. The existing complete next-palindrome criterion has two branches: every coefficient is at most nine, or the outer coefficient is eleven and every coefficient is zero or eleven. A safe center refutes both branches. `safe_universal` applies this argument to every canonical integer in the state, with all exterior completions allowed.

Every omitted state has a checked palindrome-producing completion. The odd low states use `[1,r,1]`; the even low states use `[1,s,s,1]`; `E_11` uses `[11,11]`. These words are checked for admissibility and the exact bad-word criterion, then realized as positive canonical integers. `unsafe_counterexample` returns the integer and its actual palindromic next step. Consequently, `universally_safe_iff` proves exact universal safety, not only a sufficient test.

There are exactly thirteen safe states. `Prune P s` means that s belongs to P and every one of its successors belongs to P. Complete finite proofs establish

\[
\operatorname{Prune}(S_0)=\{E_{16},E_{17},E_{18}\},\qquad
\operatorname{Prune}(\operatorname{Prune}(S_0))=\varnothing.
\]

`no_universal_invariant` applies these two rounds to any predicate on the states that is universally safe and closed under every concrete ordinary edge. `no_universal_numeric_invariant` states the same obstruction directly using canonical integers and their ordinary additions, without requiring the user to supply abstract-edge soundness or completeness.

The paper's five explicit high-odd exits are also checked with their complete eight-carry traces and eight output digits. The exceptional control `29 -> 121` is checked using the ordinary integer operation and palindrome predicate.

## Verification and limitations

All seven modules compile in the repository's Lean 4.19.0 environment. The 29 registered statements are printed for axiom auditing in `Main.lean`. Independent read-only semantic review passed against both source theorems, including small widths, actual edge realization, exact universal safety, both closure rounds, and the quantified limitation. Publication is gated by the official isolated `python3 tools/verify.py --changed` kernel-replay and endpoint-axiom audit.

The obstruction is universally quantified over all exterior completions of a state. Different abstract edges can use different exteriors. The result therefore does not give a two-step palindrome bound for a single orbit. It does not exclude invariants retaining a larger center block, remembered carries, interface restrictions, or correlations between phases. REPORT_216's companion-run renewal and balance theorems remain separate obligations. No decimal Lychrel witness or nonexistence theorem is asserted.
