# Canonical first-hit sharpness of the 169 adjacent pairs

Status: complete Lean source and computed witness packet; strict compilation,
official replay, and imported audit are pending the shared native execution
slot. No theorem from this packet is accepted yet.

The exact question is whether the physical word boundary or the requirement
that the third output is the FIRST palindrome removes any of the 169 pairs in
`P196.Actual196NongrowthAdjacency.Compatible`. All 169 pairs have explicit
ordinary witnesses. These witnesses are not asserted to occur in orbit196 or
to be outputs of a previous overflowing addition.

The generator reads the frozen 166-edge product from commit
`f3bce8d90d8e3bae045966eab1ca76d7a777d4be`, SHA256
`4ebb31ddbe805a262cc80cd0dcabd9e1760dcd9d266308cf3cb816471f2fca75`.
It does not enumerate the original Local relation again. It uses this exact
zero-to-zero prefix, recording each state as (first track, second track):

| Source state | Label | Target state |
|---|---:|---|
| (0,0) | 2 | (0,0) |
| (0,0) | 1 | (1,1) |
| (1,1) | 15 | (3,3) |
| (3,3) | 15 | (2,2) |
| (2,2) | 0 | (0,0) |

This prefix has coefficients at least10 in both of the first two temporal
rows. An existing path then reaches the required pair witness, and an existing
suffix reaches one of the four even-centre diagonal states. Every full path,
its first three coefficient rows, and its ordinary iterates are retained in
`canonical_pair_witnesses.json`.

For a folded row x, choose low digit max(0,x-9) and high digit min(9,x), then
reflect the high half. The positive outer coefficient2 gives leading digit2
and units digit0, so the initial ordinary number is not a palindrome. The
resulting witnesses have widths14,16,18,20. Direct integer checks establish
all three zero terminal carries and a palindrome at time3, with no palindrome
at times0,1,2. One control for pair(0,0) is

21990000006600 -> 22650000016512 -> 44211000022134 -> 87333000033378.

The Lean source independently checks the ORIGINAL definitions of reversal,
canonical decimal value, columnSum, and carry. It imports the already accepted
Profiles module. It does not trust the graph generator or numerical evidence.
The 361-entry witness table is split into 19 finite row certificates; entries
for incompatible pairs are unused zero defaults. `Satisfies` is a finite
decidable predicate. `satisfies_sound` retains the SAME ordinary orbit and
width for all four words and all three transitions. The final target theorem
is `every_compatible_pair_has_first_hit_three`.

If verified, this is an exact limitation on pairwise exclusions. It does not
invalidate longer coherent-pattern restrictions, such as the nine-run and
small-flank results. It identifies the incoming-overflow image condition as
a separate possible strengthening for the actual latest-growth frontier.

P196 remains unresolved. Native verification is queued, not silently assumed.
