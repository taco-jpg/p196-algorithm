# Exact finite-center endpoint system

## Source and complete scope

This package converts the complete mathematical theorem cluster in `reports/dynamics/two-ended-limit/global-renormalisation-and-finite-centre-paper.md`, Section 5. It covers every end-block width `K>=1` and every central run length `k>=2`, including the one-digit-end boundary `K=1,k=2` of total width four. No mathematical correction to that section was needed.

The source's open cycle-existence question remains open. This package constructs the finite state space and its exact graph relation, proves all stated restrictions on cycles, and proves the conditional ordinary-orbit construction. It does not supply or assert a cycle witness. The saturated-center bounded-gap theorem of Section 4 is in [`PaperSaturatedReturn`](../../obstructions/finite-centres/saturated-prefix-and-bounded-gap-returns.md); the two-ended topology of Sections 2–3 and the binary-code obstructions of Section 6 are separate work. The Python census and thousand-step observations in Section 7 are not asserted here.

## Literal canonical words

`State` has natural fields `high`, `digit`, and `low`, corresponding to `A,d,B`. `Valid K s` is exactly

\[
10^{K-1}\le A<10^K,\qquad d\le9,\qquad B<10^K.
\]

Natural numbers supply nonnegativity. `word K s k` uses the existing fixed-width decimal function `ExactLengthResidues.paddedDigits`: its least-significant-first blocks are the `K` digits of `B`, `k` copies of `d`, and the `K` digits of `A`. Both endpoint blocks retain zero padding. The high block has a proved nonzero leading digit.

`word_canonical` proves the original `DecimalDigits.Canonical` predicate, and `number_formula` identifies its value with the paper's expression

\[
N_K(A,d,B;k)=A10^{K+k}+d\frac{10^k-1}{9}10^K+B.
\]

Ordinary reversal is `Lychrel196.reverse10`, and the successor and orbit are `Lychrel196.step` and `Lychrel196.orbit`. The reversal proof reuses the padded-reversal identities from `PaperX07Rigidity.Padded`. In particular, all trailing zero and padded endpoint cases are included.

The exact palindrome criterion is proved in both directions:

\[
\operatorname{Palindrome}(N_K(A,d,B;k))
\quad\Longleftrightarrow\quad B=\operatorname{rev}_K(A).
\]

Its necessity extracts the actual lowest `K` digits of the ordinary reversed value. Its sufficiency uses padded reversal's involution. It has no extra leading or trailing restriction on `B`.

## Exact actual transition iff

The arithmetic definitions are

\[
M=10^K,\quad R=\operatorname{rev}_K(A),\quad P=\operatorname{rev}_K(B),
\quad h=\lfloor2d/10\rfloor,\quad g=2d-9h,\quad S=A+P+h.
\]

`Enabled K s` is precisely

\[
hM\le B+R<(h+1)M,
\qquad S<M\ \lor\ S\bmod10=g.
\]

`next K s` and `gain K s` give the two complete cases:

| Case | Additional condition | New high block | New digit | New low block | Run increment |
| --- | --- | --- | --- | --- | --- |
| `S<M` | none | `S` | `g` | `B+R-hM` | `0` |
| `S>=M` | `S%10=g` | `S/10` | `g` | `B+R-hM` | `1` |

`actual_transition_iff` quantifies over any valid target endpoint state and any target run length. It proves that equality with the actual ordinary successor is equivalent to `Enabled`, the exact displayed target state, and the exact target run increment. `uniform_successor_iff` removes the target witnesses and characterizes membership in the same fixed-end-width uniform-center class.

The necessary direction begins with actual canonical input and output digits. It imports `PaperSaturatedReturn.successor_digits` and `low_block_ledger`. Their computed terminal carry derives that the target run length is `k` or `k+1`; no overflow premise is supplied. The two actual central columns at positions `K` and `K+1` force the output digit to be `g` and the low-block outgoing carry to be `h`. The exact low-block ledger then derives `B'=B+R-hM`. The full ordinary value identity determines the remaining high block in each width case and, under overflow, forces `S%10=g`.

The sufficient direction normalizes the entire numeric sum using the proved central-run identity. `next_valid` proves the high block's canonical bounds and all remaining digit bounds. `enabled_actual_clock` separately identifies the graph increment with the actual terminal carry of the original column algorithm. Thus the graph's transition, width and clock semantics are derived rather than included in its definition.

## Finite graph and complete central phases

`states K` explicitly enumerates the endpoint triples. `mem_states` proves exact membership, `states_nodup` proves no duplication, and `states_length` proves

\[
|\mathrm{states}(K)|=9\cdot10^{2K}\qquad(K\ge1).
\]

`Edge K s t` contains only the arithmetic input validity, `Enabled`, and `t=next K s`. Its decidability is constructive. `edge_deterministic` proves the partial graph is deterministic. `graph_stays_in_exact_state_space` proves that every edge connects two members of the complete finite list. No graph search or cycle census is performed.

The entire digit map and its exact return periods are proved:

\[
0\to0,\qquad9\to9,\qquad3\leftrightarrow6,
\]
\[
1\to2\to4\to8\to7\to5\to1.
\]

`digit_return_iff` proves, for every digit and every time, that a return occurs exactly at a multiple of its stated least period `1`, `2`, or `6`. The finite ten-digit and six-residue tables are kernel-checked; reduction to those tables is proved for arbitrary time.

## One-digit ends: every width, two transitions

`one_digit_palindrome_or_exit` is stated directly for an ordinary integer `n`: if `n`, `step n`, and `step (step n)` each have a valid one-digit-end uniform-center representation with at least two central digits, then `step n` or `step (step n)` is a palindrome.

For an initial digit at most four, the exact transition gives equal endpoint digits immediately. For an initial digit at least five, the first successor has high digit one and low digit one less than its central digit. If its next graph transition is enabled, the low-block carry condition forces this central digit to be at most four, so the second successor has equal endpoints. The actual transition iff transports these arithmetic conclusions to ordinary integers. This proof uses no finite width cutoff and includes the initial four-digit case.

## Finite cycles produce actual ordinary orbits

`Cycle K p s` requires `p>0` and one explicit graph edge from `s i` to `s ((i+1)%p)` for each `i<p`. It contains no ordinary transition equation, carry itinerary, run recurrence, or return assumption.

Let `phase(t)=s(t%p)` and let `growth(t)` be the sum of the graph gains before time `t`. Induction on the proved ordinary edge identity gives

\[
T^t(N_K(s_0;k))=N_K(\mathrm{phase}(t);k+\mathrm{growth}(t)).
\]

`actual_cycle_canonical`, `actual_cycle_width`, and `actual_cycle_clock` identify every actual canonical digit word, its width `2K+k+growth(t)`, and its terminal carry. The central digit iteration follows from the finite graph's proved transition formula. The period gain `G=growth(p)` gives

\[
T^p(N_K(s_0;k))=N_K(s_0;k+G),\qquad
T^{rp}(N_K(s_0;k))=N_K(s_0;k+rG)
\]

for every parameter and lap count. An overflowing edge implies `G>0`, and `growing_cycle_width_unbounded` proves unbounded actual canonical widths.

## Necessary modular gates at every phase

The endpoint residue formulas are derived from the exact number expression. Modulo eleven they are

\[
N_k\equiv
\begin{cases}
B+(-1)^KA,&k\text{ even},\\
B+(-1)^K(d-A),&k\text{ odd}.
\end{cases}
\]

For every state `s i` on a finite endpoint cycle, `every_cycle_state_gates` proves

\[
2A\equiv d\pmod{11},\qquad B+(-1)^KA\equiv0\pmod{11}.
\]

The proof uses the existing uniform ordinary theorem `AstraModular.orbit_mod11_eq_zero_of_six_le`. At time `6p+i`, the actual phase is `s i`. Applying the actual-orbit formula to starting run lengths two and three gives two consecutive target run lengths whose numeric values are both divisible by eleven. Their even/odd formulas force the two gates. This proves the source's growing-cycle conclusion at every vertex and, more strongly, does not require a separate positive-gain assumption.

If the initial center belongs to the six-phase digit cycle, its actual phase return gives `6|p`. Modulo nine,

\[
N_k\equiv A+B+kd.
\]

The existing ordinary modular orbit theorem then identifies the period return residue. It forces `Gd=0` modulo nine. Each six-phase digit is a unit modulo nine, so `six_phase_gain_divisible` proves both `6|p` and `9|G`.

## Conditional safety and its limits

`safe_cycle_lychrel` assumes only the finite graph cycle and the literal endpoint inequality `B!=rev_K(A)` at every phase. The derived ordinary orbit and exact palindrome iff prove `Lychrel196.IsLychrel` for the represented number.

`nonsaturated_growing_cycle_suffices` states the source's conditional construction with a center in the two- or six-cycle, an overflowing edge, and all finite endpoint mismatches. For every `k>=2`, its conclusion includes a positive integer, all-time palindrome avoidance, positive period gain, the exact actual orbit formula, and continued run length at least two. The nonsaturated restriction is retained in this source-shaped wrapper; the general safety implication itself is valid without that additional restriction. No cycle with these properties is asserted to exist.

## Endpoint map and validation

| Source claim | Principal endpoints |
| --- | --- |
| Canonical literal word and palindrome iff | `word_canonical`, `number_formula`, `number_reverse`, `number_palindrome_iff` |
| Complete actual transition and both width cases | `actual_transition_iff`, `uniform_successor_iff`, `actual_edge_iff`, `enabled_actual_clock` |
| Exact finite graph and state count | `mem_states`, `states_nodup`, `states_length`, `edge_deterministic`, `graph_stays_in_exact_state_space` |
| Complete digit cycles | `digit_phase_table`, `digit_return_iff` |
| One-digit-end palindrome or exit | `one_end_two_transition_palindrome`, `one_digit_palindrome_or_exit` |
| Ordinary cycles, returns, widths and clocks | `cycle_actual_orbit`, `cycle_actual_return`, `cycle_actual_laps`, `actual_cycle_canonical`, `actual_cycle_width`, `actual_cycle_clock` |
| Every-state mod11 and six-phase mod9 restrictions | `every_cycle_state_gates`, `six_phase_gain_divisible` |
| Conditional all-time safe growing family | `nonsaturated_growing_cycle_suffices`, `growing_cycle_width_unbounded` |

The package has ten modules, 1,079 Lean source lines, and sixty-one registered endpoints. `Main.lean` prints the axioms of every endpoint. Local compilation passed. Independent `lean4checker` replay of all ten modules passed in 5.266 seconds with peak RSS 406,028 KB. The sixty-one-endpoint axiom audit passed in 1.800 seconds; only `propext`, `Classical.choice`, and `Quot.sound` occur. The audit process peaked at 429,584 KB. Registry consistency, banned-token scanning, whitespace checks, and the result-note line cap passed. The parent integration runs the repository's official verifier separately. Logs are `/tmp/centre-endpoints-main.log`, `/tmp/centre-endpoints-kernel.log`, and `/tmp/centre-endpoints-axioms.log`.

Independent read-only semantic review passed for all ten modules, registry and report against the complete Section5: actual iff and boundary widths, exact state count, one-cap exits, every-state modular gates, and conditional ordinary cycle soundness. Publication is gated by the parent official isolated `tools/verify.py --changed` run.
