# Exact phase-dependent reflected hit masks and a variable-calendar repair

2027-01-02. Original decimal reverse-and-add, positive multiples of 11. Mathematical proof and independently executed exact arithmetic/RLE checks, not a checked Lean proof or an existence certificate.

Read the requested d0c384a524a19522b45249c5908c39fd1d463bca checkpoint and the later guarded-relay-20270102, aggregate-carry-debt-20270101, global folded-language, and lexical-overload-moving-front-20261231 results. The strict all-T-nonnegative global corridor is already excluded; do not attempt to restore it at every clock. Issue506 remains unresolved. The raw 0/11 growing-palindrome criterion and the signed local carry transport below are prior results; the contribution is their exact reflected *hit-mask equivalence* and its application across the former relay boundary.

## 1. Notation, all true widths

Let N=11K>0 have true width L, M=L-1, and use the exact padded quotient digits a_i of d0c384. Let b_0,...,b_M be its signed normalization carries, T_i=b_i+b_(M-i). Let N'=N+rev(N)=11K', true width L+g, g in {0,1}. Let d_i (0<=i<=M) be the successor quotient padded to M+1 digits, including d_M=b_M (zero on F). Let c'_i be the actual multiplication-by-11 carry stream of K' with the true quotient padding, and e_i the original addition carry stream, e_0=0, e_L=g. Write A_i for the original symmetric pair sums of the digits of N, 0<=i<=M. All b_i lie in {-1,0,1}; T_i in [-2,2].

## 2. Exact hit-mask equivalence

The following are equivalences, not merely sufficient safety conditions.

**F (g=0):** N' is palindromic if and only if T_i=-c'_(L-i) for every 0<=i<=M.

Proof of necessity: remove d_M=0 and form the reflected quotient prefix skew S_i=sum_{r<i}(d_r-d_(M-1-r)). From d_r=q_r-9k_r+b_r-10b_(r+1) and reflected symmetry of q, telescoping modulo 9 gives S_i congruent to b_M-T_i=-T_i. If N' is palindromic, applying the exact reversed-quotient identity of d0c384 to K' itself yields d_r=d_(M-1-r)+c'_(M-r)-c'_(M-r+1). Hence S_i=c'_(L-i). The congruence, T_i in [-2,2], and c' in {0,1} force equality T_i=-c'_(L-i), including the endpoints. Sufficiency: sum the equality over all i, so sum T=-C', where C'=sum c'. The established exact aggregate identity D=C'+sum T gives D=0 for the actual physical addition carry count D. All original pair sums are then <=9 and N' is a palindrome.

**G (g=1):** N' is palindromic if and only if T_i=d_i for every 0<=i<=M.

Proof of necessity: the established exact growing-palindrome criterion forces A_i=11m_i, m_i in {0,1}, m_0=m_M=1, with symmetric m. The original addition equals 11 times the positional value of m; hence K' has literal digits d_i=m_i and c'=0. Since raw A_i=0 or 11 independently sets its outgoing carry to m_i, e_i=m_(i-1) for 1<=i<=L. The previously derived exact signed transport is

    e_i=b_i+b_(i-1)+c'_i-c_i+c_(L-i).

Adding at reflected cuts i and L-i cancels the old multiplication carries and yields, for 1<=i<=M,

    e_i+e_(L-i)=T_i+T_(i-1)+c'_i+c'_(L-i).

Therefore T_i+T_(i-1)=m_i+m_(i-1). At the outer boundary T_0=b_M=d_M=m_M=m_0=1. Induction on i gives T_i=m_i=d_i all the way across the true center. Sufficiency: T=d implies d is symmetric, since T is symmetric, and each d_i is in {0,1,2}. Multiplication by 11 is carry-free (adjacent digits sum at most 4) and its full padded product is symmetric. On a genuine growth clock its actual width is L+1, so no leading padding can be discarded: the full product is the original N' and is a palindrome. The exact 0/11 criterion then also implies d_i<=1. This covers the growth-without-quotient-width-increase branch: if b_M=0 and T=d, the product cannot have true width L+1.

## 3. Consequences for a guarded construction

At a flat clock any positive T, or T=-2 anywhere, is already a safety witness, regardless of all negative values elsewhere. At a growing clock any negative T, or T=2 anywhere, is a safety witness. In particular **mixed signs at any clock are an unconditional width-independent one-clock exclusion**, even if multiplication charge vanishes. If all T=0 then the growth branch is safe and the flat branch is safe exactly when C'>0. The last assertion follows from the mask equivalences and actual growth: on a growing palindrome T_0=1. These conditions do not assert forward closure. The full masks handle additional cases missed by the cheap sign tests.

The constructive difference from the prior guarded relay is that a flat negative-compensation clock need not break the induction target: one positive entry anywhere is enough. No requirement of a growth clock or unequal exterior digits remains when both signs occur.

## 4. Exact affine family: variable calendar across the former clock-42 boundary

Retain the prior finite quotient K_r=7512 0^r 2^r 4463, now r>=1000. At t=42 the actual transition is flat and has T_2=-1 and T_11=+1 for every r in this domain (both constant affine positions). Thus the previous alternating-calendar failure is *safe by the new guard*, without needing to enforce global compensation. At t=43 growth occurs with both signs again.

An exact symbolic affine-run checker verifies all 1000 original transitions for every r>=1000, with genuine centers and exact growth flags. Final product width is 2r+426 (initial width 2r+9). The following counts are over the 1000 **transitions**, not statistical frequencies or an inferred infinite calendar:

| Growth flag | min T | max T | count |
|---|---:|---:|---:|
|0|0|0|368|
|0|-1|1|215|
|1|-1|1|366|
|1|0|0|50|
|1|0|1|1|

Every flat zero-mask transition has a nonzero actual successor multiplication carry (flat equivalence). Every mixed-sign transition is safe independently of width. Every growth zero-mask transition is safe. The remaining single growth transition is certified by exact mismatch of T and d.

This is a finite-time, parameter-uniform statement: each affine length has nonnegative slope and positive value at r=1000; each chosen alignment comparison is certified on the entire half-line. Carry changes consume a single actual digit and settled carries scan the remaining run by induction. The code aborts on nonuniform alignments. It checks the two exact hit-mask tests, independently checks literal product reversal and full original addition on symbolic words, and compares the entire resulting quotient and T vector against literal integer arithmetic for r=1000,1001,1050. Executed controls: 30,000 consecutive small quotients plus 2,000 random quotients, and 3,000 actual relay transitions; all passed. This is not an all-time return. Growing cap and declining central stock are still unclosed.

## 5. Verification boundary

The new theorem is a paper proof using the existing exact original arithmetic identities. Core.lean contains an uncompiled arithmetic draft of the mask uniqueness, flat congruence and sign exclusion. The full original bridge and RLE computation are not kernel-checked here. Lean/lake unavailable locally; no Work/Codex or paid credits used. Serotine join returned AGENT_LIMIT. No existence proof recovered in current public sources or repository checks. The remaining mathematical obligation is a genuine finite-root closure of the relaxed mixed-sign/zero-mask grammar, not simply prolonging this finite orbit.

Reproduce with python3 verify.py from this directory, using the previous guarded-relay-20270102/verify.py helper functions (source blob previously read at main, f454ecab09a9594514f5bd0b1de64abcbf7e25db identifies its README, not its script). The domain floor is overridden explicitly, not by changing only the module's BASE variable.
