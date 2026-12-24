# The positive A0 control has no ordinary predecessor

Status: symbolic mathematical obstruction; no new Lean theorem or proof-execution claim.

## Exact scope

The control source is preserved in commit62cf903f0b7fd8f900dddffb3658be7630eb3f23, file `calculation/direct196_odd_overflow_5c8c/drafts/AZeroPositiveResidueControl.lean`, SHA256c65a22231ecf9b6caa7a8391a748ec4524d4be25398f0372ba1c3cf1508b7720. Its supplied seed is

$$
H=8555555580279720844444448.
$$

The new observation is that there is no natural number $x$ with `Lychrel196.step x = H`. This concerns this exact ordinary number, not all numbers with the same paired-column word. No reverse-and-add trajectory, inverse census, graph, or numerical model was rerun.

## Existing arithmetic interfaces

The argument uses the already existing source `lean/P196/Foundations/LychrelDigitSums.lean` at3be5df40d01b1b7a2583097fac19ecb983d4adf2, SHA256ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57, Git blob8a865176625283648a8a20dd2411ed77670eb0a2:

- `DecimalDigits.columnSum_symmetric`
- `DecimalDigits.columnSum_bounded`
- `DecimalDigits.column_equation`
- `DecimalDigits.carry_bounded`
- `DecimalZeroGap.back_column_equation`
- `FoldedDecimal.canonical_next_no_overflow` and `canonical_next_overflow`
- `DecimalDigits.value_injective` for binding the computed output digits to the exact target numeral.

The source says explicitly that each forward column satisfies
$$
e_i+10c_{i+1}=a_i+c_i,
$$
and the reflected column satisfies
$$
e_{L-1-i}+10c_{L-i}=a_i+c_{L-1-i}.
$$
Here $a_i=a_{L-1-i}$ is the source paired sum and every carry is0 or1.

## Width and carry branch

If $x=0$, its next value is0, so a proposed predecessor must be positive. A source of at most24 digits has both itself and its reversal below $10^{24}$, hence its sum is below $2\cdot10^{24}<H$. A source of at least26 digits already exceeds H before addition. Therefore the source width is25.

Its overflowing result would have26 digits with leading digit1. H has25 digits, so its actual final carry is $c_{25}=0$. By definition $c_0=0$.

## Four paired output positions suffice

The exact supplied decimal spelling gives the low/high output digit pairs
$$
(8,8),\ (4,5),\ (4,5),\ (4,5)
$$
at symmetric positions0,1,2,3. No inner digit is needed.

| Position | Forward and reflected equations | Forced data |
|---|---|---|
|0| $8+10c_1=a_0$, $8=a_0+c_{24}$ | $a_0=8,c_1=c_{24}=0$ |
|1| $4+10c_2=a_1$, $5=a_1+c_{23}$ | $a_1=4,c_2=0,c_{23}=1$ |
|2| $4+10c_3=a_2$, $15=a_2+c_{22}$ | $a_2=14,c_3=c_{22}=1$ |
|3| $4+10c_4=a_3+1$, $15=a_3+c_{21}$ | $10c_4+c_{21}=12$ |

The last equation is impossible: each carry is at most1, so its left side is at most11.

Thus the control's H is not even a first reverse-and-add image.

## Relation to the existing earlier-history APIs

The same-source FirstMove API already exposes a necessary condition for a late actual H row:

`Direct196Overflow.AZeroFirstMove.previous_sixteen_nines_initial_hold`

in the source read atdd12039c308b277dbad749c3a1d65a33cc53c07b, SHA256408e9bb168d965c54dd3138c7676dc29ee963564fe098f62181bfec2d8e4e18e. With H's head16 and at least three following nines, it retains the same actual canonical predecessor and forces its paired prefix to `[8,4,9]`. The exact numeral argument above would instead force that predecessor's first three paired sums to `[8,4,14]`, before failing at its fourth output position.

`AZeroSecondHold.previous_sixteen_nines_two_holds` (sourceSHAe3779fa543489dd669c5b3f182d2a8e6927b39fe46c292839cbba8b808a96566) strengthens that retained predecessor prefix to `[8,4,9,9]`. The ThirdHold continuation is stronger again, but neither is needed to reject this particular seed. Their source status is not promoted by this note.

The precise missing necessary premise is already:

> H itself is the result of an earlier ordinary reverse-and-add step with the SAME canonical target digits.

The control supplies H→G→F→E→D→P, but starts at H. Any positive actual196 clock for that exact H would supply the missing predecessor immediately. The control therefore still refutes a generic all-even-F inference using only the displayed forward history and residues, while it does not refute a statement retaining sufficiently long actual ancestry.

A different ordinary number with the same paired H word is outside this obstruction. Paired sums alone do not retain the low-versus-high digit assignment used in the four-column contradiction.

## Verification boundary

This note is a symbolic argument from the supplied decimal numeral and existing carry identities. It is not a newly accepted Lean result. No new compiler, replay, axiom audit, finite trace, graph, or census was run.
