# Adjacent-rank anti-mask migration by literal marker smoothing

This checkpoint proves an actual finite safe component edge for an infinite parameter set, not a recurring component or a Lychrel number. The new rank is `s+1`; the ordinary five-clock output also acquires rank `2s`. The digit-split change occurs in the same actual safe component by an identical original numeric next.

## Construction

Let p=5^(n+1), r=2p, s=r−1, S=10^s, and L=(10^r−1)/99. Choose nonnegative k such that
`9k = 10 (mod L)`, `2k = 5 (mod p)`.
The geometric repunit formula for L gives L mod 3 ≠ 0 and L mod 5 = 1. The elementary Bezout solver in MixedTimerCRT therefore constructs these two congruences simultaneously, with k at least five. Put z=(2k−5)/p, A=k+2, C=A+z, q=A+C, and m=qr. These are finite integers; no bounded-horizon scan is involved.

Choose a binary word b of m ordinary base-S positions, with anti reflection, b₀=0, b₁=1. In residue lanes modulo r the exact counts are
- lane 0: A+k;
- the other even lanes: A;
- lane r−1: C−k;
- the other odd lanes: C.

A concrete word is specified by threshold choices in the lower half of each residue lane, mirrored with complement in the other half. The first lane uses the shifted threshold 0<l≤A+k, ensuring b₀=0; lane 1 uses the ordinary threshold, ensuring b₁=1. The counts give the alternating evaluation 5 modulo S+1, and the decimal-base polynomial evaluation satisfies 99 B(10) ≡ 15·10^m+84 (mod 10^r−1). The latter follows from the two changed residues and multiplication by ten: the correction is 891k≡990. All word, arithmetic, and congruence claims are Lean-checked.

For B(S)=Σ bᵢ S^i, the source is 11(S−1)B(S). The signed-block oracle gives five original reverse-add steps through the complementary 9/1, 8/2, 6/4, 2/8 coefficient words, and finally A₅=4U_m(S)+2B(S)+10S^(m−1), where U_m is the base-S repunit. All six numbers are nonpalindromic. The first five have true width ms+2; the final one has width ms+3. The alternating evaluation certifies that this final literal number is divisible by 10^(2s)−1.

Let E=N₅/99. Its literal word is top `1 7^(s−1)6`, then the constant decimal 4/6 blocks obtained from b. For j=1,…,m−1, subtract the signed marker dⱼ=bⱼ−bⱼ₋₁ from digit position js, leaving every other digit intact; call the resulting nonnegative word E′. Anti reflection gives dⱼ=d_(m−j), so the digit perturbation is reflected-equal at the true width. In lag-two subtraction by the digit stream of 99E, the local marker changes the signed comparisons from (−2d,−2d,0) to (−d,−2d,−d). The inherited borrow bit in the formerly zero comparison is unchanged. The boundary/top case is checked separately. Therefore the entire actual borrow tape agrees, including the real terminal, and f(99E′)=f(N₅). The migrated number has the same true width and is nonpalindromic.

The residue identity 9E′ + 11B(S) + 10S^(m−1) + 4 = 5S^m + 11S B(S) proves 11(10^(s+1)−1) divides 99E′, using the exact lane-count congruence and 10S≡1. Thus the migrated number genuinely has literal adjacent-rank factor (not merely a folded label).

## Verified source

The endpoint is `Fusion196.AntiMaskMigrationConstruction.exists_actual_adjacent_migration`. The record `ActualMigration` includes the finite original five-clock path, nonpalindromicity, same-next migration, both rank factors, true source/migrated widths, and an original `SafeComponent.Connected` proof.

All six exact source blobs independently passed Lean 4.19 strict checking and official lean4checker; endpoint axioms are only propext, Quot.sound, and (where applicable) Classical.choice.

- [AntiMaskAdjacentRank.lean](AntiMaskAdjacentRank.lean): `1365e85860b54c3cb293f28eae8118ba048f78d9`
- [LagTwoPalGauge.lean](LagTwoPalGauge.lean): `be85135ec426a0436aa730ec227b98560781a53a`
- [AntiMaskMarkerSmoothing.lean](AntiMaskMarkerSmoothing.lean): `6ea1f0056a1930f50b3852c441f5f297a45d6d9f`
- [AntiMaskMigrationResidue.lean](AntiMaskMigrationResidue.lean): `b56e7bfba7458c12a01ca350524f22fba52a265a`
- [AntiMaskLaneCounts.lean](AntiMaskLaneCounts.lean): `fce84ddc2346cfe5eeff7a2bd00e6c1a118ef357`
- [AntiMaskMigrationConstruction.lean](AntiMaskMigrationConstruction.lean): `9f0d43ed67e4085cb5e3cc9cc8be4f3721caedc2`

The source imports the prior `AntiMaskRankDoubling`, `BinaryPalBorrowGauge`, `AdjacentBlockAlias`, `MixedTimerCRT`, and original repository foundations as shown in the files.

## Concrete symbolic example

For p=5, r=10, s=9, L=101010101, one valid CRT choice is k=280583615, z=112233445, A=280583617, C=392817062, q=673400679, m=6734006790. The source has **60606061112 digits** and the migrated number has **60606061113 digits**. These are defined by the finite threshold/reflection construction, not materialized or claimed to have been literally simulated.

The different parameter values give separate verified finite components. No argument connects them into one unbounded component, and no recurring quotient at the new rank is established. The very large finite width is not an all-time safety result.
