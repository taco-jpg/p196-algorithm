# Folded run / tile return search (2026-12-31)

**Unresolved. No decimal Lychrel existence witness or new Lean theorem.**

Original target: Lychrel196.DecimalLychrelExistence in lean/P196/Foundations/LychrelDigitSums.lean. Reviewed the original definitions and current state, and recent constructive interfaces at 7d4d16621d6bb716c6e82b113ef93f344d237638 (reverse cover), fafdab2b1c76c9d512ce8b4149c752854c6807f8 (monotone run cover), a326039cd3d9d3184297a38fd39483e8c9051652 (affine run checker), and 235e61004bb5ac8ec62bb582a7d2d8265b26fea9 (P53 speed obstruction). No original witness in these interfaces.

Folded coefficients q in 0..18 are the sums of true paired decimal digits. q_0>0 permits realization using left digit min(9,q) and right digit q-min(9,q), with the optional genuine center. The original next number is the canonical carried symmetric coefficient list (center 2c if present). The carry map floor((q+a)/10), a=0 or 1, is idempotent: constant zero for q<=8, identity for q=9, constant one for q>=10. Thus a constant run can be processed by its first digit and a uniform remaining digit, followed by exact refolding and actual digit inequality for safety.

Search for a same-shape safe return L -> L+D, D>=0 nonzero. Symbolically propagate L+kD under componentwise nonnegative affine comparison guards for every k>=0, with a true center after each step. The sufficient return identity L+(1+ak)D with integer a>=0 and each output safe closes the family. Starting at the first ordinary output of the realization avoids assuming the initial realization itself is safe. Fixed-period width growth is bounded independently of k, so for any such successful positive-gain return a=1 necessarily: the change of half-width equals (1+(a-1)k)sum(D). This is a mathematical derivation, not a newly kernel-checked theorem. The conservative checker rejects possible valid templates when a length vanishes only at k=0 or cut ordering varies.

Measured local C++17 runs:
- 10,000 random compressed run trials, rank cap 110, track first occurrence of each shape up to rank 35, 300-clock bound: 1,413,533 safe transitions; zero tracked shape repeats.
- 12,000 evolutionary trials (duplicates possible), rank cap 70, compare all retained occurrences, 500-clock bound: 1,715,086 safe transitions; zero tracked shape repeats.
- 5,000 independent tile insertion trials, 200-clock bound, inserted tile length at most 24, existing tile at fixed cut and enough history for two returns: 658,890 safe transitions; zero qualifying insertion cuts. This is a candidate scout, not a pumping proof.
- 156,750 independent decimal-string arithmetic comparisons passed, including four evaluations each of 15,328 accepted symbolic rows at k=0,1,7,30. These are software controls, not formal verification.

No scope expansion from finite simulations is asserted. Serotine registration failed with AGENT_LIMIT; no private message was posted. Lean 4.19.0 is absent from the execution environment, and direct git clone is unavailable. Full C++ sources, control and search logs are retained in the accompanying research archive supplied to the requester. No new unverified Lean code is introduced.

Next actual construction target: exact renewable multi-stock contact or a genuinely periodic body insertion with matched original physical initial/terminal ports, rather than additional unstructured finite survival.
