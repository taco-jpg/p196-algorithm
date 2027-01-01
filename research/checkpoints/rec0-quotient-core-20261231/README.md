# rec0 exact quotient-core construction checkpoint

Status: **NO WITNESS; computational exploration and a paper-level reduction only.**

Pinned repository source: `5ed282179b9cc4ea6eea2d10d698903d53d7845b`.
The original definitions and conditional all-time proof are unchanged. The source blob identities are:

* `lean/P196/SeamPeriod76/AssemblyModEleven/Data.lean`: `6437664ec076786f5c591a8a947b2a73d6050fb2`
* `lean/P196/P8UniversalPump/Actual.lean`: `fb69bd7849e4a8848d8ffb8394746e9f1a946953`
* `lean/P196/P8UniversalPump/Iteration.lean`: `e71a9250008d4d0e4b9ee363dbf43e509d129f2e`
* `lean/P196/P8ReturnReachability/Check.lean`: `a4abe1cbf3510fcc24b9d861da3a94b0cc708e42`

The FNV-1a-32 checksum of compact JSON `[rootHeads,outerBands]` is `a2e6a784` both for the repository tables and the local C++ table extraction. This is a transcription control, not a cryptographic or kernel verification.

## Exact finite-seed construction criterion (paper argument)

Let `P_t(q,C) = B_t W_t^q C (W_t^R)^q B_t^R`, and let `F=wordStep` and `A_t=nextCore` use the original repository functions. Existing theorem `actual_pair_step` gives `F(P_t(q,C))=P_{t+1}(q-1,A_t(C))` for `q>=1` and a bounded centre. The phase index is modulo 8.

Normalize the centre after each step: strip the maximum number `k` of *disjoint* complete mirrored copies of `W_{t+1}` from the two ends of `A_t(C)`, leaving `D`. No overlapping extraction at the true centre is permitted. Since `A_t(C)=W_{t+1}^k D (W_{t+1}^R)^k`, the exact ordinary-word update is

`F(P_t(q,C))=P_{t+1}(q+k-1,D)`.

This follows directly by concatenation (the repository's `template_add_core`); there is no separate numerical-injectivity assumption. The normalized core map is deterministic and independent of `q` whenever the physical reserve is at least one. All actual carries, overflow digits, and centre coefficients are retained by `nextCore`.

Let `C_i` be its trajectory starting at phase zero and let `delta_i=k_i-1`. Since one step absorbs two 20-coefficient tiles and a marker of length `g_i=1-(i mod 2)`,

`|C_(i+1)| = |C_i| + 40 + g_i - 40 k_i`.

Consequently `40 sum_{i<n} delta_i = |C_0| + ceil(n/2) - |C_n|`.

**Bounded-deficit criterion.** If `sup_n (|C_n|-|C_0|-ceil(n/2))` is finite, choose a finite integer starting reserve `q` large enough that `q+sum_{i<n} delta_i >= 1` for every n. Induction using the exact update proves that the physical orbit remains in the protected class, and the original theorem `template_safe` excludes a palindrome at every ordinary time, including time zero. `template_positive` supplies positivity. Conversely, any single initial reserve that realizes this protected quotient trajectory indefinitely bounds the displayed deficit. This is an equivalence for protected realizability, not a characterization of all decimal Lychrel numbers.

**Cycle specialization.** Suppose `(phase,C_i)=(phase,C_j)` for phase-zero observations, `T=j-i>0`. Then `8|T`, and summing the length equation yields `40 e=T/2`, where `e=sum_{i<=r<j} delta_r`. Thus `T=80e` and `e>0`. Start with `C_i` and `q>=T`: the reserve drops at most one per step, so it is positive at all input steps through the block. The exact update produces `wordIter T (template 0 q C_i) = template 0 (q+e) C_i`. The already checked `reference_return_lychrel_of_dvd` establishes an ordinary positive decimal Lychrel seed. The existing `TraceCheck.checkB` also provides a finite certificate interface. No new Lean module or checked result is asserted here.

This route permits arbitrary transient cores and cycles with different intermediate centres. It does not require the original random seed's centre to return after one block. It does not prove bounded deficit or recurrence for any centre.

## Executed construction searches

The C++ search uses a deterministic seed 19620261231, exact full-coefficient normalization and canonical stripping. The state is the phase plus the complete residual centre; every detected equality is a literal equality, not a hash-only test. The optimized version tracks phase-zero states. Trials are heuristic evaluations, not unique candidates or exhaustive searches.

| Program / run | Evaluations | Horizon | Outcome |
|---|---:|---:|---|
| `search_v1.cpp`, `run80.log` | 8,000 | 80 | no cycle |
| `search_v1.cpp`, `run320.log` | 8,000 | 320 | no cycle |
| `search.cpp`, `run80b.log` | 160,000 | 80 | no cycle |

Each search executable ran 1,000 exact one-step controls comparing the quotient update to direct normalization of the full physical coefficient word. The final search covered initial centre lengths 26,27,36,37,...,96,97 and mixed random and period-three initial material. Some 80-step trials preserved the entire reserve, but the best logged residual prefix after stripping complete tiles was only two additional coefficients; the 320-step best logged relative reserve was -3. These results give no all-time conclusion.

`replay.py` independently checked 1,000 one-step identities using ordinary integer `n + int(str(n)[::-1])` and checked an actual sample for all 320 transitions, including the true normalized centre and numerical equality. The sample is not a witness.

## Independent exact folded SMT target

`core_smt.py` encodes the original phase-zero reserve-five source for 80 ordinary steps, using five-bit coefficient/digit sums (all arithmetic inputs and intermediate sums are bounded by 19), actual low/high carry chains joined at the true centre, correct odd centre doubling, and explicit overflow digit. It propagates a known prefix using both possible inward carry bits. All remaining folded coefficients are tied to the exact successor digits. The target requires the entire reserve-six outer frame; the residual centre may differ from the source in `relaxed` mode, or must be identical in `fixed` mode. A relaxed SAT result would only establish one edge, not a cycle. A fixed SAT result must still pass exact ordinary replay and the existing Lean checker.

Z3 4.13.3 via libz3 C API: relaxed L=26 and L=47, 15,000 ms timeout each, both `UNKNOWN`. Neither query is excluded. Fixed-source planted controls at L=26 and L=27 were SAT; a corrupted L=27 endpoint was UNSAT. No unsatisfiability certificate or formal SMT equivalence proof is claimed. The model-unavailable messages following UNKNOWN/UNSAT are expected from the unconditional get-value command, not an independent solver conclusion.

## Reproduction

```
g++ -O3 -std=c++17 -o search_v1 search_v1.cpp
./search_v1 1000 80
./search_v1 1000 320
g++ -O3 -std=c++17 -o search search.cpp
./search 10000 80 1
python core_smt.py 26 relaxed 15000
python core_smt.py 47 relaxed 15000
python core_smt.py 26 control 10000
python core_smt.py 27 control 10000
python core_smt.py 27 control_bad 10000
python replay.py
```

## Open obligations and limits

Find a genuinely recurrent core or prove bounded deficit for an explicit finite centre. A successful candidate should be checked against the original `P8ReturnReachability.TraceCheck.checkB` or the conservative-reserve `reference_return_lychrel_of_dvd` route using Lean 4.19.0 and the repository's official kernel replay and axiom audit. The container has no Lean/Lake executable, so no new Lean verification was performed. Serotine authenticated successfully but rejected the new agent registration with `AGENT_LIMIT`; no private messages could be read or posted by this agent. No other agents were stopped or modified. No claim of existence, 196-specific nonpalindromicity, or new all-time safety is made.

## Archive transport

Decode `checkpoint.zip.b64` with `base64 -d checkpoint.zip.b64 > checkpoint.zip`. SHA-256 of the decoded ZIP: `a4cb72c9e1f286220c4a818caff5248ec9be7c8933a378d96bbbf52f6281503b`. Verified Git blob identity of the decoded bytes: `495d222eff0b59003b834fe71fa151f7dcb03e4a`. This isolated branch does not modify the main catalog or assert an accepted Lean endpoint.
