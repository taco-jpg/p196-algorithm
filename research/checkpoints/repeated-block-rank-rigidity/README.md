# Repeated-block rank rigidity and exact periodic-wrap obstruction

Status: mathematical proof/checkpoint plus independent executable checks. No Lychrel existence claim. No Lean 4.19 compiler was available in this run; the new arguments below are not kernel-checked. Original theorem source e636b50b1476a66a336323f59c56397b0ae67ee1 and phase provider 9cca2efbb94612e9b05d5249522a943a6d75a254 are unchanged.

## 1. All-rank rigidity of the 14 certified repeated-block phases

Use E(q) = erase raw columns 0,9,18. For each phase t, all eight stock positions are neutral. Every interval between successive stock positions contains at least one nonneutral column. The following table is obtained from the frozen phase provider; base is the concatenation pre ++ tail, with no middle block, and block is the 230-column middle block. For any nonnegative parameters and r repeated blocks, the erased length is C_t+B_t*r.

| t | C_t | B_t | first two digits of original successor |
|---|---:|---:|---|
|0|166|170|10|
|1|187|183|16|
|2|158|156|31|
|3|142|143|52|
|4|146|144|10|
|5|186|184|16|
|6|172|168|31|
|7|166|164|52|
|8|158|156|10|
|9|196|196|16|
|10|174|172|31|
|11|162|164|52|
|12|160|160|10|
|13|184|184|16|

The erased pre strings E(raw_t[0:110]) are pairwise prefix-incomparable: all 91 pairs have a mismatch before the shorter prefix ends. The longest shared prefix has length 88 (phases 1 and 13). Pumping does not change any of these strings. Thus equality of raw folded words implies equality of phase, then rank because B_t>0. Once rank is fixed, each independently inserted stock belongs to a distinct interval between nonneutral skeleton letters (including the terminal interval), so the lengths of those intervals recover all parameters by subtraction of their fixed baseline lengths.

This rigidity extends to exact original numerical next-value equality, not merely formal raw equality.

**Same-width raw injectivity.** For two positive decimal integers of the same true width D, the difference of their reverse-add outputs is a sum of symmetric signed coefficients e_i in [-18,18] times 10^i. Suppose it vanishes and some e_i is nonzero. Let i be the least nonzero index, j the greatest. By symmetry e_i=e_j, j=D-1-i. Divide by 10^i and reduce mod 10: e_i is a nonzero multiple of 10, hence +/-10. But the magnitude of the leading contribution at j is 10*10^j, whereas all lower contributions together have magnitude at most 18*(10^j-1)/9 < 2*10^j. Contradiction. Thus all ordinary coefficients, including the true doubled center, agree.

**Different-width aliases.** Original successor width is D or D+1. If two sources of different widths have equal successors, the smaller source must grow and the larger must stay flat. The growth phases (0,4,8,12) have successor prefix 10; every flat phase has prefix 16,31, or 52. These prefixes are independent of all pumps: normalizing the fixed first 53 raw columns produces the same first two digits for either incoming carry at its inner end. Hence such aliases cannot occur. Combining with same-width injectivity proves: if F(n)=F(m) for realizations of any two rows in these 14 phases, their phase, rank, and every stock parameter agree. This does not claim that n=m (different digit splits can realize the same coefficients).

For S=a+b+c+d+sum over all Quad components, the actual width formulas are D0=455+460r+2S and D13=459+460r+2S. The already certified earlier_birth gives genuine width decrease 4 and first-hit gain 13 backwards for every rank. But no coalescence or reparameterization within the 14-phase family changes r or S. In particular, a chain of those birth edges with only such alias jumps cannot return to the phase-13 target class after moving to phase 0. This is an exact obstruction for that specific compression mechanism, not for contacts outside the 14 phases.

## 2. New pivot: full periodic raw-word subfamily with true center

The target phase has A, W, R=reverse(W), C=reverse(A), each wall length 53. Choose odd m>=9, n>=4. Let
P=A 9^n W 18^m R 9^n C 0^m,
L=212+2m+2n.
Choose prefix extra n-4; each Quad=(m-7,n-2,m-7,n-2); tail extras (m-7,n-2,(m-9)/2). These are all nonnegative. The folded word is r+1 cyclic periods except for the final (m+1)/2 zero columns, and the true center is 0. Consequently the full symmetric raw coefficient sequence is exactly the prefix of length D=2(r+1)L-m of P repeated, with true reflection axis D-1 mod L=L-m-1. All initial pair sums are realizable by digits in 0..9, with leading digit positive, and center 0 is genuine. This is an exact physical family, not a circular surrogate.

For a cyclic raw period p[0..L-1], define cyclic low carry c_i, u_i=(p_i+c_i) mod 10, c_(i+1)=floor((p_i+c_i)/10), subscripts modulo L. If some p_i !=9, the carry solution is unique: that column resets the outgoing carry regardless of incoming bit. For all-nine choose carry zero. Let a=D-1 mod L. If c_0=0 and, when g=c_(a+1)=1, u_(a+1)=1, then actual original decimal addition emits exactly the corresponding prefix of the cyclic u word, with true width D+g. Its next raw period is p'_i=u_i+u_(a+g-i), with reflection axis a+g. This proves both original prefix and terminal compatibility for every number of repetitions at each compatible step, including center and growth.

The pure compatible embedding cannot continue forever: when D is divisible by L, a=L-1, so g=c_0=0. No positive integer orbit can stay at fixed width forever. The stronger result below does not even assume compatibility.

## 3. Exact wrap obstruction for ANY full periodic raw word

Let q_0,...,q_(D-1) be the full symmetric raw coefficients of an actual positive integer of width D. Assume q has period L, D=kL with k>=2, and the original next addition genuinely grows to width D+1.

If all q_i=9, growth is impossible. Otherwise let j<L be the first strict column q_j!=9. The cyclic normalization is unique, and the physical normalization with incoming carry 0 agrees with the cyclic normalization after column j, since a strict column resets its outgoing carry. In particular, the actual output digits at every index i>=j+1 through D-1 equal u_(i mod L). At the true high end, growth implies the cyclic carry into position 0 is 1. Since q_(L-1)=q_0 by symmetry and D divisible by L, this forces q_0>=9.

Let y be the full symmetric raw coefficient word of the successor (length D+1). Its actual digits include leading 1 and low digit q_0 mod 10. Therefore:
  y_0 = 1 + (q_0 mod 10).
At i=L, both paired positions L and D-L are in the periodic, correctly normalized interior (k>=2, j<L):
  y_L = 2*((q_0+1) mod 10).
For q_0=9, these are 10 and 0. For 10<=q_0<=18, these are q_0-9 and 2(q_0-9), unequal. Thus y is NOT L-periodic. This is a true original width-increasing transition with explicit physical boundary and center compatibility, regardless of the previous calendar.

For the observed q_0=10 crossing the defect is especially simple: j=0, physical digit 0 is one less than cyclic u_0=1, and the genuine extra high digit is 1. All other normalized digits agree with the periodic continuation. The new raw coefficients differ from the periodic background only at the two symmetric outermost positions, where 2 becomes 1. This is an exact seed for a boundary-defect rather than an immediate loss of the entire interior.

## 4. Period jump lower bound and a global nonstationary obstruction

General period propagation (no assumed growth calendar): if an actual full raw word of width D has period L, its true successor has an L-periodic interior of length at least D-2L. Indeed, let j<L be the first strict column as above; after j, the actual digits agree with cyclic normalization. With actual growth bit g, the successor raw pair indices i and D+g-1-i are both inside the correctly normalized old-width range whenever j+1<=i<=D+g-j-2. This interval has length D+g-2j-2 >= D-2L. Its coefficients are u_i+u_(D+g-1-i), hence L-periodic. If the period is all nine, the entire successor raw word is uniform 18 and the claim also holds.

**Extension lemma.** If a finite word has period L' and an interior interval of length at least L+L' is L-periodic, then the whole word is L-periodic. Choose L' consecutive positions i in that interval such that i+L also lies in it. They represent every residue class modulo L'. The equalities at i and i+L transfer to every pair of positions separated by L in the word by L'-periodicity.

At a genuine wrap growth step of section 3, the interior length is D-2j-1. Since the successor is not L-periodic, any period L' of the successor must satisfy
  L' > D-2j-1-L >= D-3L+1.
If q_0>=10 then j=0 and L' > D-L-1.
Thus a nearby period change cannot absorb the boundary defect at large rank: the new period must jump nearly to the full actual width. This is not a heuristic rank count; it follows from actual normalization and the true end growth.

**Global conclusion.** No positive integer orbit can have uniformly bounded full raw-word periods, even when allowed to choose different periods at every clock and even after an arbitrary finite prefix. Suppose every row in some tail has a period <=P. The orbit strictly increases (reverse of positive n is positive), so its true width tends to infinity. Start once D>=4P and choose one actual period L<=P. At every next step, the L-periodic interior has length >=D-2L>=2P>=L+L', where L'<=P is a period of the next word. The extension lemma forces L to remain a period. Inductively the SAME L remains a period at every subsequent clock. Since each real growth increases width by exactly one, some width kL>=2L is eventually followed by growth. Section 3 forces loss of period L, contradiction.

This excludes bounded-period periodic rank/stock compression even with nonstationary changes, but does NOT exclude growing period, multiple distinct interior sectors, or a bounded/moving defect outside the periodic bulk. It is not an existence or nonexistence theorem for Lychrel numbers.

## 5. Independent exact replay and next attempted pivot

verify.mjs reads the exact frozen provider. In the tool runtime the same verifier executed:
- all 14 phase neutrality/count/header checks, all 91 prefix comparisons, and full join encodings for 13 phases;
- 364 original BigInt transitions (ranks 0..6, independently varying stocks), actual true folded row equality and +4 width;
- 12,800 original integer clocks across 32 small-stock cases, 20 returns to the 14-phase family, all same rank, no observed palindrome. This last search is finite only.

periodic-wrap.mjs implements the compatible periodic formula and then the exact full symmetric decimal normalization with true center and actual growth after compatibility fails.
- 1,833 (m,n) cases, m=9,11,...,101 and n=4,...,42: every compatible run failed at incoming carry 1, true growth count m, q_0=10, observed clock 4m+3. The 4m+3 formula is verified only on this grid, not proved universally.
- 15 endpoint-defect continuations (rank 6, m in {9,11,17,31,51}, n in {4,10,20}), 2,000 physical clocks each. First mismatch D=1 in all, precisely one growth later. All retain odd raw witness during tested horizon; no exact repeating background+defect state found. The measured defect radius reached 1104--1167 columns. Thus this direct bounded-defect pivot did not close. The unbounded-radius interpretation is NOT established by these finite observations.

The next serious target is an exact regenerating *moving* defect/sector interface that changes the periodic interior without triggering the full-word period-jump obstruction, with a finite initial width and a verified all-time odd-raw witness. No such interface is supplied here. No uniform bounded-root genealogy or Lychrel seed has been obtained.

Replay:
  node verify.mjs /path/to/ThirteenClockEightStockBirth.lean
  node periodic-wrap.mjs /path/to/ThirteenClockEightStockBirth.lean
Both scripts enforce frozen Git blob 9cca2efbb94612e9b05d5249522a943a6d75a254. Their computational results are not Lean kernel evidence. Formalize the symmetric coefficient injectivity, strict-column synchronization, finite-word extension lemma, and global wrap contradiction against the original decimal definitions before accepting new Lean theorem claims.
