# Clock-1000 bit-vector rooted-exterior synthesis

**Status: UNDECIDED — no decimal Lychrel witness and no new Lean-verified theorem.**

Research date: 2026-12-31 Pacific. This packet targets existence, not the particular orbit of 196. It uses ordinary base-ten reversal and addition. It neither assumes nor asserts `Lychrel196.DecimalLychrelExistence`.

## Selected constructive target

Prior work documents actual centre-bearing period-24 bands, but the missing physical rooted exterior remains unresolved. See `results/centres/renewal/clock-1000-period-24-growing-centres.md` and `calculation/dynamics/renewal/model-synthesis-2026-12-21/t12_attempt/REPORT.md`. The previous period-48 width-40 and case-14772 width-88 searches timed out. This packet makes different bounded searches using the case-69 birth prefix and a compact bit-vector formulation, with unrestricted-prefix controls at widths 12 and 20. The case-69 phase data is copied from `calculation/dynamics/renewal/model-synthesis-2026-12-21/t12_attempt/birth_prefixes.json`. Its 24 rows repeat twice in the stored 48-row fixture. This is not an assertion that a completed root of that period exists.

For either (V,C)=([5,11,8],[13,2,13]) or ([13,7,10],[5,16,5]), seek a physically rooted exterior B and exact ordinary coefficient-word return

    P(m) = B ++ V^m ++ C ++ reverse(V^m) ++ reverse(B)
    Phi^48(P(m)) = P(m+2)    for all sufficiently large m.

Here Phi(q) is the digit-pair sum of the *actual* schoolbook normalization of the symmetric coefficient word q. If N=val_10(q), then val_10(Phi(q))=N+reverse10(N), with leading zeroes in the reversed digits harmless. The candidate clock is (1000)^12: it is enforced by the real outer normalization exit, not by adding a marker artificially in the independent full-word checker.

## Exact bounded root encoding

At each phase t and folded exterior column i let x in [0,18] be a coefficient; a_i and b_i are the binary low and high carries across the column boundaries. Define l_i=(x+a_i)%10 and h_i=(x+b_(i+1))%10, with a_(i+1)=floor((x+a_i)/10), b_i=floor((x+b_(i+1))/10). At a flat edge the next coefficient is l_i+h_i; on an overflow edge it is l_i+h_(i-1), with h_(-1)=1. Phase indices are cyclic mod 48. At the root impose a_0=0 and b_0=g_t, with positive outer coefficient. The far boundary is the periodic band's actual carry pair and, on overflow, its preceding high-side digit. All additions involved before normalization are at most 19; the next coefficient is at most 18. Therefore the five-bit arithmetic does not wrap in this encoding. Band carries are computed by enumerating both cyclic start bits and demanding unique closure independently on both directions.

These constraints encode a bounded, fixed-width, time-periodic root with strict band ports. The case-69 restriction is optional. A SAT root is NOT a seed until the actual true-centre full-word return is checked. Solver UNSAT is a computational result about the selected encoding only: no proof trace was checked, no Lean exclusion is claimed. UNKNOWN is a time limit, not UNSAT.

## Exact all-width acceptance test (paper argument)

This is the sufficient criterion implemented in `pump.py`; it is not asserted novel relative to the repository's existing insertion/pumping frameworks.

Let q be an admissible symmetric coefficient word of length n with positive outer coefficient, and let D be its canonical normalized digits, low end first. Its normalization carry sequence is c_0,...,c_n, with c_0=0 and actual overflow g=c_n in {0,1}. Let k satisfy 0<k<n-k. Write I_r(q,W) for insertion of W^r at the lower cut k and reverse(W)^r at the reflected cut n-k. The normalization of a block W starting at c_k gives a digit block L; normalize reverse(W) starting at c_(n-k) to give H. The checker requires that each block's outgoing bit equals its incoming bit. For every integer r>=0, the schoolbook carry sequence of I_r therefore inserts exactly r copies of L and H while preserving every other digit and the actual overflow. This is a direct induction on the number of blocks, with the true original centre retained.

If g=0, the two insertion cuts are already reflected in D. If g=1, the high-side cut lies one digit before the reflected position. Require H[0]=D[n-k], the actual digit at that cut, and replace H with its cyclic left rotation H'. The exact string identity H^r [H[0]] = [H[0]] (H')^r for every r>=0 moves the insertions across that single physical digit. No choice of an artificial centre or a freely selected carry is made. Pairing the resulting normalized word with its reverse therefore gives exactly

    Phi(I_r(q,W)) = I_r(Phi(q),W_next)

when W_next is the componentwise sum L + reverse(H) (flat) or L + reverse(H') (overflow). The checker verifies this equality of the short inserted blocks, not an inference from a finite set of tested widths.

For a complete finite baseline trace q_0,...,q_T with q_(t+1)=Phi(q_t), require these edge conditions at every step, including the last, plus W_T=W_0 and q_T=I_gain(q_0,W_0) for a positive integer gain. Also require an odd coefficient in each q_(t+1). A palindrome has all even mirrored digit sums; the odd baseline coefficient is retained in every enlarged q_(t+1). Thus val(I_r(q_t,W_t)) is nonpalindromic for every r>=0 and every phase t<T. One macro-cycle sends I_r(q_0,W_0) to I_(r+gain)(q_0,W_0). Induction on the number of cycles and Euclidean division of arbitrary time by T now prove all-time ordinary palindrome avoidance for the positive finite seed val(q_0). The certificate requires full physical return, genuine carry normalization, and nonpalindromicity at the actual time-zero seed, not merely at cycle boundaries. The decimal branch of `search.py` calls this checker before reporting a successful physical replay; two extra complete ordinary integer replays are regression controls only.

## Executed results

43 solver invocations: 21 UNSAT, 22 UNKNOWN, 0 SAT. Some widths were retried with different tactics/budgets; the following is the distinct-instance summary. All periods are 48, clock (1000)^12. A completed UNSAT is recorded even if a different retry timed out.

| band | prefix | UNSAT widths | UNKNOWN widths |
|---|---|---|---|
| [5,11,8] | 69 | 5,6,7,8,9,10,11,12,13,14 | 16,20 |
| [13,7,10] | 69 | 5,6,7,9,10,11,12,13,14 | 8,16,20 |
| [5,11,8] | unrestricted | none | 12,20 |
| [13,7,10] | unrestricted | none | 12,20 |

Every invocation, tactic, timeout and terminal response is recorded in `results.jsonl`. The first 21 invocations used the same SMT constraints before the all-width candidate-checker integration; none returned SAT. The controls ran after integration. These are not broad exclusions of any decimal Lychrel family. No new DFA bound was pursued.

## Controls actually executed

* Decimal W9 rooted-exterior planted positive control: the previous report's width-34 / period-12 exterior is SAT under the new bit-vector encoding. Independent arithmetic checks all 408 coefficients, all physical root/port carries, all 12 temporal edges. This is not a full decimal centre or a decimal Lychrel seed. Source: `calculation/dynamics/renewal/model-synthesis-2026-12-21/t12_attempt/control_w9.json`.
* Established base-9 positive control from `calculation/decimal_frontier/lattice_formats/cert_b9_rec0.json`: actual 20-edge full return at cut 141, 324 to 332 coefficients, with one four-cell block inserted on each side. All exact paired-insertion checks pass. This independently tests the all-width criterion on a previously known nondecimal certificate, not a new result in base ten. The source has Lean proofs in `lean/P196/LatticeBand/Base9.lean`; this new Python checker itself is not Lean-verified.
* `python -m py_compile search.py pump.py controls.py` passed. No Lean 4.19 executable is installed in the local runtime, and no new Lean source or axiom audit has been claimed. The existing original `Lychrel196.step`, `orbit`, `Palindrome`, and `IsLychrel` definitions are in `lean/P196/Foundations/LychrelDigitSums.lean`.

## Reproduction and next open obligation

Run Python 3 normally (not with `-O`), with libz3 installed:

    python controls.py
    python search.py --width 14 --band 0 --timeout 20000 --mode default
    python search.py --width 16 --band 0 --timeout 120000 --mode default
    python search.py --width 16 --band 1 --timeout 120000 --mode default

The command lines can be regenerated from the log's width/band/prefix/mode/timeout fields; add `--free` for unrestricted roots. A longer timeout can still return UNKNOWN. The environment had libz3 but not a Lean installation; there is no checked solver refutation proof. Serotine registration returned AGENT_LIMIT, so no private messages could be read or posted. No ongoing computation is asserted. The decisive missing object is a fully accepted decimal physical exterior plus complete true-centre cycle. If a model passes the independent all-width checks, port the literal data and finite checks to the repository's original Lean 4.19 certificate framework, and run the official kernel/replay/axiom gates before making a theorem claim.

## Exact reproducibility bundle

The complete original ZIP (including raw logs, all three Python source files, controls and SHA256SUMS) is embedded below. Decode the fenced base64 payload into `p196_clock1000_checkpoint.zip`.

ZIP SHA256: `3e41a7f355033efd2bd81441633c9304088ee75fd50b35ee1b400ee714b928cb`

```text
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
```
