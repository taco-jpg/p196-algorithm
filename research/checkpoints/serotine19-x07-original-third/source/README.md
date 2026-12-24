# Original third-iterate factor exclusion: SOURCE ONLY

Status: SOURCE_ONLY_UNCOMPILED_UNREPLAYED. The complete candidate proof bodies
have not been checked by Lean. No native Lean process or external divisor
census was run. The two small A leaves include closed kernel-check obligations
that remain unexecuted. The accepted endpoint packet 和 root Complete source
remain unchanged.

## Precise target

For either family 和 every m, put h=originalWidth family m. The candidate
original_third_no_larger_repunit proves

    orbit 10 (originalSource family m) 3 != (10^k-1)*q

for every k>h 和 every positive natural q. The source is exactly the source in
the original four-addition identity. The target quotient has no guard, size,
or residue hypothesis. This closes the previously uncovered time3 obligation
only after verification. First-time4 minimality also needs the existing
unrestricted first/second-sum classification with this source's exit binding.

## Exact ordinary values, including denominators

For family A, h=9+10m 和 X=10^h:

    1010101010*N3 = 16528925610*X^2 - 7070707061*X + 541781450.

For family B, h=13+22m 和 X=10^h:

    1100*N3 = 13110*X^2 + 87769*X - 88900.

The Lean statements use equivalent natural-number balance equations, so no
truncated subtraction is substituted for an integer identity.

Each original row2 contains two rotated bands. The literal one-symbol seam
merges those bands into a single band whose repetition count is the original
m, including both parity cases. ThirdWords consumes rp_rot 和 rp_add for this
identity 和 binds the result to the actual third ordinary iterate.
ThirdPolynomial evaluates that word with exact geometric balance equations.
derive_polynomial.py records the independent rational arithmetic, without
searching for divisors or iterating additional orbit states.

## Why A needs its denominator

The A numerator factors exactly as

    (10*X-1)*(1652892561*X-541781450).

This polynomial factor is not an ordinary repunit return. The denominator
cannot be cancelled: 41 divides1010101010, while 10^(9+10m) is37 modulo41,
和 the second factor is19 modulo41. A real return would require that second
factor to equal1010101010*q, which is impossible.

The saved numerical_factor_rigidity theorem, applied to the multiplied
positive quotient1010101010*q, forces every hypothetical factor to have
k=h+1. The previously verified leading-residue consumer excludes k>h+1
because100 does not divide16528925610. At the remaining exponent the affine
coefficient is forced to1652892561, so the modulo41 argument applies.
No target charge-two condition is introduced.

The generic size threshold for A is h>=23, covering every m>=2. The exact
remaining leaves are m=0, h=9 with N3=16363636348536363645, 和 m=1, h=19 with
N3=1636363635553636363485363636444636363645. The pending Lean source checks
exponents10..19 和20..39, respectively, then uses an ordinary size bound for
all larger exponents. These closed checks have not been run or promoted to
verified results.

## B arithmetic

The numerical-rigidity threshold is h>=12, so every B parameter is covered.
The multiplied quotient is1100*q. Since100 does not divide13110, only d=10
could survive the affine branch. That forces the affine coefficient to1311,
but the required second coefficient would be887689, whereas the actual one
is87769. Equivalently, the root polynomial at10 is-7999200. The exceptional
zero-linear-coefficient branch is excluded because87769 is nonzero.

## Files 和 dependencies

- ThirdWords.lean: same-source third-iterate word binding.
- ThirdPolynomial.lean: exact rational quadratic identities with denominators.
- ThirdArithmetic.lean: unrestricted arithmetic exclusions 和 modulo41.
- ThirdSmallA.lean: both exact A leaves 和 pending finite kernel checks.
- ThirdNoReturn.lean: natural-to-integer binding 和 both-family consumer.
- ThirdComplete.lean: mechanical grouping of those five candidate bodies for
  one later scoped gate; imports existing proofs without reproving them.

ThirdWords imports root's P196.X07FourStep.Complete grouping. Its separate gate
is a prerequisite. The arithmetic imports the frozen LeadingResidue module,
which imports EndpointFactorRigidity. No accepted dependency was edited.

The earlier API scope audit remains separate: PaperX07Rigidity's time3 theorem
requires target Guarded k Q. It cannot alone prove this unrestricted target.
This packet does not claim a productive recurrence, an all-time orbit, or a
P196 resolution.
