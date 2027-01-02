# Actual seventh-clock tile transport from compensated five-loop family

Provider: research/checkpoints/asymmetric-multilayer-overlap-rank-20270101/compensated_rank.md and compensation_stock_cost.md, commit 6b19335b398197720ac96a71a327c9af6890aa22. This is a finite exact local transport law, not rank renewal or a general nonexistence theorem.

For the provider's palindrome X and reflected multiplication carry tape D_total, M6=22X−99D_total+99E/10, E=10^W. At each oriented tile with low-index start p, length l, local integer x and corresponding reflected carry integer d, define Y=22x−99d = k*10^l+r. Exact table (the low C orientation uses units-first X digits 8420095; high C is reversed):

| tile | l | x | d | Y | k | r |
|---|---:|---:|---:|---:|---:|---:|
| A |2|77|11|605|6|5|
| B |3|838|111|7447|7|447|
| D |4|8448|1101|76857|7|6857|
| H |6|845548|111111|7602067|7|602067|
| C low|7|5900248|1110001|19915357|1|9915357|
| C high|7|8420095|1100001|76341991|7|6341991|

The carry tape d is reflected from the opposite tile. These are ordinary decimal integer values. Every r+7<10^l. Thus concatenating these expanded tile contributions normalizes with outgoing k unchanged and actual normalized l-digit block r+k_prev, where k_prev=0 at the units and is the previous tile's k elsewhere. For the selected provider P beginning with C, the final tile is high C. The additional correction 99E/10 changes only this highest block: its top value is 175341991+k_prev, so its last l digits have their leading digit reduced by one, from 6341991+k_prev to 5341991+k_prev, and the new leading two digits are precisely 17. The width is W+2, neutral to the interior arrangement.

## Exact next reversal, no rank inference

For each normalized block let b=[r mod10+k_prev>=10]. Each r's tens digit is at most 9 and, when b=1, is actually at most 6. Thus adding k_prev=1,6,7 (or 0 at the units) causes at most one carry inside the block. In padded reversal,

  R_l(r+k_prev)=R_l(r)+k_prev*10^(l−1)−99*b*10^(l−2).

The condition b is exactly false for the first tile, for high C, and for a tile following low C; it is true otherwise. In particular b is not a new independently selectable charge.

Reversing the true top extra digits 17 gives low coefficient71. Summing the reflected normalized blocks at their true positions, and using R_(l+1)(Y)=k+10R_l(r), cancels each internal k_prev term with the matching k of its predecessor. The uncancelled final k=7 changes low 71 to1, and the top-block reduction changes its reversal by −1 at weight 100, giving net constant −99. Hence the exact original integer identity is

  reverse10(M6)=−99+Σ_i R_(l_i+1)(Y_i)10^(W−p_i−l_i+1)−99 Σ_i b_i 10^(W−p_i).

Thus the actual next rank congruence has a source-linked neighboring-tile boundary correction. It is not independent per-tile selection, and no proof that it preserves the old rank or a suitable next rank is established here.

## One selected six-clock head incompatibility (not arbitrary calendars)

When the exterior tile is C, the low block r=9915357 and high block with extra digits17 fix the actual folded prefix of M6:

  [8,12,8,8,5,10,18].

Strict q values below9 or above9 force both ordinary carry directions. At the only used q9 tie, the inward neighboring strict cells fix the opposing carries. The following exact prefixes are sufficient:

  M6:   [8,12,8,8,5,10,18]
  F:    [17,4,17,16,11,1]
  G:    [8,12,12,15,9,3]
  F:    [17,5,6,11,9]
  G:    [8,13,11,8]
  F:    [17,7,3]
  G:    [8,15,10].

The initial head8 forces F, and each displayed head17 forces true G; growth shifts the reflection by one. For strict source coefficient q_i the outgoing carry category u_i satisfies u_i=[q_i>=10]. In F, the output raw coefficient is 2q_i−20u_i+u_(i−1)+u_(i+1), with exterior incoming0. This formula is used only when the indicated neighboring carry values are actual. In G, interior raw is s_i+s_(i−1) for strict adjacent source cells, s_i=q_i−9u_i; the new head is1+(q0 mod10). In the second F around q4=9, the prior q3=15 and next q5=3 force low carry1, high carry0, so the actual F q4'=9 and high carry into q3 is0. No center assumptions enter these exterior prefixes.

The exact six further clocks therefore preserve head8 rather than restore the common target M0 head2 or produce a mixed-width target (which must have units1). All intervening heads8/17 are safe: even-width or odd-width G with head17 cannot palindrome, and the head8 F-phase actual endpoints are 1/7 as produced by the previous G. This is a selected fixed-age incompatibility only, not an assertion about later ages or arbitrary calendars.

The local tile reblocking also gives exact asymptotic interior raw words in long pure tile stock: A -> 2 repeated, B -> [9,9,8], D -> [10,10,14,14], H -> [11,11,6,2,2,6] with the correct two-digit shifted reflection. These statements refer only to columns away from tile boundaries and true center. They are not a regenerated full family.

Exact direct BigInt audit of the M6 formula and the stated reversal on P=C A B D H and P=C C D A passed (the latter checks adjacent low C). No extra numerical horizon scan. No new rank component recurrence proved.

## Exact M7 normalized species grammar and obligatory D defect

This is the next-clock extension, before any new recurrence assumption. Let m(i) denote the tile in the opposite reflected orientation, with identical length. In the corrected reversal formula, reflect the index of each term back into the original order. Then the actual integer M7=M6+reverse10(M6) is

  M7 = Σ_i Z_i 10^p_i +99E/10−99,
  Z_i = Y_i + 10 R_(l_i+1)(Y_m(i)) −99 B_i 10^l_i,

where B_i is b_m(i), the genuine reflected adjacent-tile correction. Since the opposite predecessor is the reflection of the current successor, B_i=0 exactly if i is low C, i is last, or the next tile is high C. Otherwise B_i=1. In particular B_i is not a free bit. Before subtracting 99B_i times 10^l_i, the exact quotient/residue table is

| tile | quotient a | padded remainder r |
|---|---:|---:|
| A |56|65|
| B |81|917|
| D |83|5527|
| H |83|622737|
| low C |21|9059027|
| high C |82|9861901|

The actual next normalization has incoming signed carry c, normalized digit block (r+c) mod 10^l and outgoing carry a−99B_i+floor((r+c)/10^l). The first low C absorbs the units correction −99, producing remainder9058928 and outgoing21. Thereafter all c lie in [-43,83]. Every r+c is nonnegative. Only A or B can exceed one block base and add carry1; the exact output carry bounds follow from the six displayed rows and the fact that low C has B=0. The only possible carry below −18 is −43 or −42, from an A tile. At the final high C, B=0 and the external +99E/10 changes the top block to 928861901+c, i.e. leading two digits92 and padded remainder8861901+c. Thus the actual true width is W+2, not a padded reflection convention.

The original M0 raw reflected alphabet for any five-loop arrangement is {1,2,3,4,9,16}. A/B/D/H use only 2 and 4; the C orientation contributes [2,4,3,9,16,9,1] and its reverse. Every D in the low half of M7 yields a symbol outside this alphabet, with no assumption on any neighboring species beyond the true grammar:

* Let the D begin at p and its reflected partner at W−p−4. The normalized D block is 5527+c (range5484..5610). Its thousands digit is always5; if c≥−18 its hundreds digit is 5 or6. True reflection of the complete W+2-digit number sends D offsets2,3 to reflected-partner offsets3,2. Hence if either orientation has c≥−18, one of these two pair sums is10 or11, forbidden by the original M0 alphabet.
* Otherwise each of the two incoming carries is −43 or −42, necessarily from an A immediately preceding that orientation of D. Therefore the original D is flanked by A on both sides (the reflected predecessor corresponds to the original successor). This case is impossible at an unpaired edge; the center reflects the complete tile ordering as prescribed. Both D blocks are5484 or5485, whose tens digit is8. In the reflected orientation D is followed by A, so B_i=1 and its outgoing carry is −16. That following A has normalized block65−16=49 and units9. True reflection maps D local offset1 to the first cell after its reflected partner (W+1−(p+1)=W−p). Thus that reflected pair sum is 8+9=17, also forbidden.

All these examined cells are true ordinary folded positions: p+3 is in the original low half, and the partner or its first adjacent A exists by the relevant case. In particular a D at the true central join cannot evade the result. The proof does not use the exterior head mismatch, so it remains a body obstruction for any cap alteration preserving the specified M7 local grammar, carry bound and actual width alignment. It excludes immediate same-width raw retile of M7 into the old M0 five-loop family when D occurs (which is necessary in the high-rank compensated construction). It does **not** exclude retile after later clocks, changed local species, or a different calendar.

Exact direct check: all 1397 local admitted (tile, B, incoming carry) cases give outgoing range[-43,83] with only A below−18. Literal M7 identity and D witnesses independently pass four prescribed context words, including flanked D and true-center D: C A D A B -> q=(8,17,9,9), C B D B H -> q=(9,1,10,10), C D C D -> both q=(16,8,10,10), C A D -> q=(8,17,9,10). Exact arithmetic and ordinary BigInt reversal, no rank/width/cap sweep.

Lean companion `CompensatedM7.lean` formalizes the displayed local arithmetic, padded reversal correction, carry normalization/ranges, true top cases, and every D local obstruction conditional on the original-word adapter. Its standalone arithmetic is not a formal proof of the full original decoder/coalescence or all-time recurrence. Exact immutable source blob 6ce128dc0773b3922a77b2622fbc803f32485569, published in 49087f7d49811677fadad5029b1dbf34fa8c289d. Independent strict Lean 4.19.0 (warnings-as-errors) plus official lean4checker passed all eleven printed endpoints, exit0, standard axioms only (or axiom-free). No full semantic Lean claim.
