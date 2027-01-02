# Uniform signed plateau reembedding at an adjacent rank

## Result and boundary

This checkpoint is a finite safe-component construction extending
[aligned pulse rank migration](../aligned-pulse-rank-migration/README.md).
For every even r >= 44, put t=r+1, T=10^t, N=24r. The earlier exact
source Yalias (with true decimal width Nt+3) has an actual nonpalindromic
same-folded representative **flat** obtained by 144 disjoint literal
windows. Thus flat is not a formal padded label: it has the same true
width and identical original reverse-and-add successor as Yalias.

The exact numerical quotient is

    flat = 11(T-1) * V_T(quotientTape, N-1).

Here V_T is the finite signed positional value on indices 0..N-1.
Every coefficient has absolute value at most 12934 (a coarse uniform
proved bound). For *each* g in 0..23 and each i satisfying

    gr+42 <= i,    i+42 <= (g+1)r,

the quotient coefficient is **-101 if g is even and +111 if g is odd**.
There is a nonempty such plateau in every gap whenever r>=84. Thus the
previous staircase of signed block levels is replaced by two fixed
species with a fixed finite collar at each boundary. The exact collar
coefficients are specified by the finite interval-term representation
in the Lean source, not inferred from a numeric modulus.

This is an actual finite safe edge and literal factor-preserving rank
reembedding, **not** a recurring family. In particular, enlarging r in
the formula does not connect different parameter values into one
unbounded component. No decimal Lychrel number is proved.

## Window mechanism

The old quotient Q of Yalias/11(T-1) is represented by a full interval
of weight 12 and the 23 pairs of marker-prefix interval weights

    (-2,-210) at odd markers l r,
    (20,210) at even markers l r,

on [0,l r) and [0,l r-1) respectively. In the old gap 2k its ordinary
coefficient is -2-18k; in gap 2k+1 it is 210-18k.

The normalized literal source has zero stock in even gaps and nine
stock in odd gaps, at decimal positions

    g*r*t+3 <= p < (g+1)*r*t-r.

Let the all-nine padded window have width t+3. Its two complementary
payloads (padded reverses of each other) are

    A = 506T-605 = 11(46T-55),
    B = 594T-495 = 11(54T-45).

In two zero windows beginning at block indices i,k, put B,A respectively.
In their reflected nine windows beginning at j=N-1-i and l=N-1-k,
subtract A,B respectively, digit by digit. This preserves every
reflected column sum without carry normalization, and preserves the
outer digits. The exact change of original integer is

    delta = B(T^i-T^l) + A(T^k-T^j).

Dividing by 11(T-1) and using U_[a,b)=sum_{a<=h<b} T^h gives the exact
bounded signed correction

    -9 U_[i,l) + 9 U_[k,j)
    +54(T^i-T^l) +46(T^k-T^j).

For k=0..5 (used here as a shell index, not a block index), apply
11-2k exchanges between even gaps 2k and 2k+2, using successive
disjoint offsets 2+2v. There are 36 exchanges and therefore 72
zero windows and 72 reflected nine windows. The last endpoint lies
just above the true center; the exact intervals handle it without
padding a fictitious center. Every even gap needs at most 20 windows,
so r>=44 suffices. The fixed 24-gap coefficient identity is proved
by an axiom-free finite table; the actual digit support and same-next
facts are proved for arbitrary allowed r, not by this table.

## Verified sources

All six exact modules independently passed Lean 4.19.0 and the
official lean4checker with only the permitted standard axioms
(propext, Classical.choice, Quot.sound as applicable). No sorry,
admit, native_decide, or changed reverse-add definition.

Compile in this order, adding the current project olean path and
the following dependency directories to LEAN_PATH:

- `../../../lean/P196/Foundations` for AdjacentBlockAlias;
- `../pal-trailingzero-overlap` for BinaryPalBorrowGauge;
- `../compressed-rank-relay` for CompressedRankBridge;
- `../aligned-pulse-rank-migration` for SmallSignedBlock,
  AlignedPulseFiveClocks, and AlignedPulseRank, compiled in the
  dependency order described in its README;
- this directory for the six new modules.

After compiling dependencies, the local order is
AntiPlateauWindow, AntiPlateauMany, AntiPlateauLayout,
AlignedPulseStock, AntiPlateauQuotient, AntiPlateauCoefficients
(e.g. `lean -o MODULE.olean MODULE.lean` with those paths).

| Module | Exact verified blob | Main endpoint |
|---|---|---|
| AntiPlateauWindow | f6533d4899d7f0b5348f20f3eb4dd593ed6f9b2d | real mirrored window patch and concrete payload reversal |
| AntiPlateauMany | 2ae325bc2db9d55f6cb24e8253a079f5a24bb720 | run_facts |
| AntiPlateauLayout | 442160d59db6638bbff6e0b4731b644991a4cd1c | actual_layout and exact disjoint support |
| AlignedPulseStock | 09449ed83d3c7127796d15c5913644bf6abdc8a5 | actual_stock, flat_component |
| AntiPlateauQuotient | 5497d7812b1acfbcf3f1f78f4d2ec1593feeee61 | flat_diff, flat_factor |
| AntiPlateauCoefficients | 9b37dac3c40d4065fd0f31cb5c5f21ad06c7bd32 | signed_flat, uniform_plateau, uniform_bound |

The finite independent `node check.js` replay passed literal r=44 and
46 (47523 and 51891 true decimal digits), all 144 windows each, exact
samefold, same successor, nonpalindromicity, factor and numeric signed
quotient reconstruction. Separate coefficient-only checks r=84,86,
100,146 passed and do not materialize the larger numerals. These
literal examples observed the sharper range -119..129; the all-r
Lean bound is the stated coarse bound. The checker is a sanity check,
not the universal proof.

## Remaining problem

The signed interval correction is reversible as a same-component
reembedding, but its parameters do not yield a positive-width
self-return. The next original clock is determined by the shared
successor, regardless of which digit split is chosen. A constructive
finite-collar transformation returning to a wider source is still
required.
