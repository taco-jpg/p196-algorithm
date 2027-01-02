# Near-half-rank ceiling for the actual post-seventh M9 alias fiber

2027-01-02. Exact paper and local Lean arithmetic source `c49f7b7533d329de7581975798b0d5c733a947ce` (strict/kernel replay pending; no executable attached). Applies to the original C/A/B/D/H rotated signed loop family, any actual low half starting CB and ending C, including the independently compensated and quadratic compressed stock. It does **not** exclude the independent smaller-rank reinjection at guarded C/C joins. Nor does it exclude later regeneration with other quotient geometries.

## 1. Actual center and exterior

Use the verified paper `after_seventh_growth.md` blob bbb1ae684e07ab9f721ba24dbbbcbf471afa265e. The true width of M0 is W=2h, M9=11D has true width W+3=2r+1, r=h+1, and its actual reduced D has width W+2. In the prescribed CB outer cap, D and its reflected nine-digit prefix are [8,4,8,7,2,1,9,7,5] (units-first outward indexing). The actual multiplication 11D uses raw adjacent sums [8,12,12,15,9,3,10,16,12] in this exterior window. The strict high and low entries settle both directed multiplication carries, including the isolated 9 (high from the exterior and low from the interior). Hence the first seven folded raw sums of actual M9 are

    q0..6 = 17,5,6,11,9,8,1.

At the actual final C/c seam, V near h is ...5,4,4,1,9,9 | 2 | 9,9,1,4,4,5... . The adjacent r-values from h−4 to h+5 are 8,5,10,18,11,11,18,10,5,8. With the paper’s exact two directed multiplication carry formula, the growth raw s in h−3..h+4 is [11,1,18,4,4,18,1,11]; all are strict (no undecided tie). Thus D in these eight positions is [2,1,9,4,4,9,1,2]. Multiplication11D centers at index r=h+1. The five central literal digits are [0,4,9,3,1] in increasing LSD indexing; the adjacent raw 3 (from 1+2) clears any outer carry before reaching the raw10. In particular q_(r−2)=1,q_(r−1)=7,q_r=18, and the actual central digit is9. These true center facts use the existing paper's full physical D construction, not zero padding or a virtual quotient. Independent literal compressed cases m3,m4 (W15120,268056) give exactly the same exterior and true central digits. No onward horizon was used.

## 2. All literal same-next representatives have this width and raw tape

M9 has raw head17, so its next actual image grows and begins1, ends7. A candidate source giving this image has width 2r+1 or 2r+2 by the elementary width change bound. At the latter width its addition must be flat; its outer raw q0, by the final digit7, is 7 or17; the leading digit of a flat output is q0 plus a binary carry. It cannot be1. Thus no larger-width parent.

For equal true width L, two candidate raws q,q' and actual carry differences δ_i (outgoing carry at column i) satisfy q_i−q'_i=10δ_i−δ_(i−1) with δ_(−1)=δ_(L−1)=0. Raw symmetry gives 10(δ_i−δ_(L−1−i))=δ_(i−1)−δ_(L−2−i), whose right side lies between −2 and2. Therefore both differences vanish. The first equality gives δ0=δ_(L−1)=0, the second gives δ_(L−2)=δ_(−1)=0; alternating the two equalities gives every δ_i=0, hence q=q'. This is original carry uniqueness, not a general assertion that raw representations uniquely specify source digits.

## 3. Cyclic rank obstruction

Suppose a literal same-next representative n is divisible by 10^s−1, 1≤s≤L. Fold its digit columns modulo s into t_j. Write c_j for the cyclic outgoing carries, so t_j+c_(j−1)=10c_j with indices modulo s. For clarity c_j equals the rotated polynomial (Σ_(i=0..s−1) t_(j+1+i)10^i)/(10^s−1): each such numerator is positive and divisible by 10^s−1, since rotation multiplies by a power of10 modulo the denominator. The recurrence follows by shifting the rotated polynomial, and every c_j≥1. At the maximum carry c*, 9c*≤max t. For s≥r−4 and r≥13 (true for all the guarded constructions), each residue receives at most three columns, hence max t≤27, c*≤3 and every t_j≥7. At s≥r+1, at most two columns, c*≤2, t_j≥8. The reflected raw column sum Q_j=t_j+t_(L−1−j mod s) is fixed by q independently of digit split.

* s=r: column0 consists of positions 0,r,2r, so t0=q0+9=26. Every other t≤18, so maximal carry≤2. Then 26+c_(r−1)∈{27,28}, not a multiple of10.
* s=r+1: residue r has the singleton center9, hence c_r=c_(r−1)=1. Column t0=10c0−1≤18 forces c0=1 and t0=9. Column t_(r−1)=10−c_(r−2)≤9. Yet Q0=q0+q_(r−1)=17+7=24, contradiction.
* r+2≤s≤L: neighboring true center positions r−1,r+1 are singleton columns (both ≥L−s and <s), so their t values sum q_(r−1)=7 but each is at least8.
* s=r−k, k=1,2,3: fixed mirror residue k has three digits, positions k,r,2r−k. Thus t_k=q_k+9 is 14,15,20 respectively, and t_k+c_(k−1) cannot be a multiple of10 for any c_(k−1)∈{1,2,3}.
* s=r−4: residue2 has positions 2,r−2,2r−6, so Q2=q2+q_(r−2)+q6=6+1+1=8. But its two mirrored residue sums are each ≥7.

For s>L, 10^s−1 is larger than n except s=L+1 impossible, trivially no positive multiple. Therefore **every literal same-next representative divisible by 10^s−1 has s≤r−5**, for the specified true geometry. In particular the earlier maximum-rank separated-factor route (rank at least half width) cannot immediately be revived after the ninth clock. This complements, and does not contradict, the guarded smaller-rank reinjection: its rank e is much smaller than r and uses independently available C/C split freedom.

## 4. No positive minus-factor with a literal palindromic quotient

This is a different restriction, valid even at the smaller reinjected ranks. Suppose n=(10^s−1)P for positive literal palindrome P of true width d, leading and units digit a∈{1,..,9}. Then the units of n are 10−a. Its width is either d+s or d+s−1: lower bound n≥(1−10^(−s))10^(d+s−1)≥0.9·10^(d+s−1), upper bound n<10^(d+s). At the full width the leading digit is at most a (n<P·10^s), hence raw outer sum at most10. The width drop requires a=1 (for a≥2 the lower bound strengthens to 1.8·10^(d+s−1)); then the leading digit is9 by the displayed lower bound, and the units9, so raw head18. Neither case has raw head17. Thus no same-next M9 alias of the form (10^s−1)P can have literal palindromic P, for ANY positive s. This does not exclude a skew quotient. For the plus-factor (10^s+1)P with s≥2 and P literal palindromic of width d: if s≥d the product is a disjoint palindromic concatenation, impossible. Otherwise the first and last s exterior digits are uncoupled P digits; the upper block may receive an incoming binary carry. Overflow would give leading1 and units≤9, not raw head17. At the full width, getting odd raw head17 requires units8 and lead9, since lead is the old P lead a or a+1 and units=a. A carry has propagated through all s−1 lower digits of the upper exterior, so they were each9 and became0. The reflected lower exterior digits remain9, including q1=9, contradicting q1=5. Thus any smaller reinjected rank s≥2 likewise needs a truly skew quotient for either sign.

## 5. Literal rank-null pulse freedom at two guarded joins

The independent guarded C/C join split repair has capacity at least2 on untouched joins. Choose two untouched positions p and p+sL, both in the low half, where L is the repeated block length, and whose reflected positions are likewise distinct. Increase the low digit at p+sL and decrease the reflected digit there by1; apply opposite changes at p, thereby retaining all literal digit ranges, raw pairs, width, center and same next. Let U be width−1 and N be a repaired rank-s representative before these changes. The exact difference is

    ΔN = (10^(p+sL)−10^(U−p−sL))−(10^p−10^(U−p))
        = (10^(sL)−1)(10^p+10^(U−p−sL)).

Thus the rank-s factor is retained and the quotient changes by

    ΔP = (Σ_(i=0..L−1)10^(si))(10^p+10^(U−p−sL)).

Its formal coefficient tape is symmetric about U−s (reflection takes p+si to U−p−sL+s(L−1−i)). Supports lie in disjoint halves because both chosen positions are before the center; each coefficient is exactly1. This is an actual same-next edit, not mere scalar multiplication. It permits symmetric quotient repair in an unused stock pair. It does not assert that adding this pulse to an arbitrary literal P is carry-free. In fact any anti-reciprocal polynomial split difference ΔN(x) with exact polynomial factor x^s−1 has a reciprocal quotient about U−s, by applying reflection to the quotient identity and canceling the factor in the integral domain. Such polynomially exact neutral edits can alter only the symmetric coefficient part. Modulo-10^s−1 correction without polynomial divisibility, or actual carry normalization, is needed to influence signed skew; no complete phase-compatible quotient role has been obtained.

## Scope and formal status

The local Int carry inequalities, fixed-column contradictions, mirror difference, and digit computations are in the standalone Lean draft linked above. The actual decimal adapter, full cyclic carry construction, and all-rank quantification are the paper proof, not claimed as imported original Lean semantic statements. The separate #965 smaller-rank reinjection can still work: it preserves raw q and provides an unbounded choice of substantially smaller ranks as stock increases. The open target is an actual new skew-quotient macro and genuine continuation; neither this ceiling nor that reinjection constructs one. No Lychrel existence proof.
