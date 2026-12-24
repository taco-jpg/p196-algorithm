# Parity-complete physical mod101 projection and carry cocycles

## Source coverage

This package converts the mathematical proofs in these four source notes:

- `results/digit-carry/modular-charge/even-centre-mod101-projection.md`;
- `results/digit-carry/modular-charge/even-centre-mod101-carry-source-increment.md`;
- `reports/digit-carry/modular-charges/odd-centre-mod-101-endpoint-moment.md` and its result summary;
- `reports/digit-carry/modular-charges/odd-centre-mod-101-carry-source-delta.md` and its result summary.

The full S12 derivation was recovered from the repository object `HEAD:calculation/new_structures/S12/NOTES.md`, despite that path being absent from the working checkout. Its source Python was also inspected through the repository object. No mathematical correction was needed for the projection, cardinality, clock, or carry-delta claims formalized here.

The separate R18 fixed-seam center-independence extension at the end of the historical S12 notes is outside this package. Its phasewise propagation and fixed-seam mismatch require their own source-to-orbit proof. Native-bigint and digit-vector controls remain finite implementation controls; their observed counts are not promoted to universal theorems.

All words are least-significant-first lists of natural coefficients. `Coefficients` means that every entry is at most18. `value` reuses `SignedDigitUniqueness.eval` on integer casts. `Eq101` reuses the established integer divisibility congruence, with explicit unit identities rather than an assumed field structure.

## Exact folded moments at every width

`moment X` is the integer pair

\[
E(X)=\sum_r(-1)^rX_{2r},\qquad O(X)=\sum_r(-1)^rX_{2r+1}.
\]

The recursive definition, append theorem, and `moment_split` identify these with the actual even and odd coefficient subsequences. Polynomial evaluation satisfies

\[
V_{10}(X)\equiv E+10O,\qquad V_{-10}(X)\equiv E-10O\pmod{101}.
\]

A one-position shift applies \(R(E,O)=(-O,E)\). For an even folded word \(P=X\,\operatorname{rev}(X)\), the full endpoint is

\[
V_{10}(P)\equiv
\begin{cases}
9(O-E),&|X|\text{ even},\\
11(E+O),&|X|\text{ odd}.
\end{cases}
\]

For \(P=Y\,[c]\,\operatorname{rev}(Y)\), the four cases for \(|Y|\bmod4=0,1,2,3\) are respectively

\[
2E+c,\quad20O+10c,\quad2E-c,\quad20O-10c.
\]

These polynomial statements include empty halves. `actual_odd_midpoint` separately proves that any actual canonical pair word of the odd folded form has \(c\) equal to twice its central decimal digit, hence even. The endpoint formula itself does not assume physical realization.

For \(Y_k=A\,U^kD\), \(|U|=3\), and \(s=|A|+3k\), `five_copy_moment` proves the exact integer identity

\[
M(Y_{k+5})=M(Y_k)+R^sM(U^5)+R^{s+15}M(D)-R^sM(D).
\]

The compact version uses \(R^{15}(e,o)=(o,-e)\). For \(U=[9,a,18-a]\), the exact moment of five copies is \((a-9,a)\), for every \(a\le18\). The allowed thirty motifs are all three rotations for the ten even choices of \(a\). Their distinctness, lengths, coefficient bounds, sum27, and forward/reverse carry-reset facts are checked in the kernel.

The literal published root is reused from `PaperMod11.B34` and `PaperMod11.W9`. Its insertion position is \(34+9q+|J|+3k\), congruent to \(2+q+|J|+3k\pmod4\). Four copies of either odd-width block have zero exact moment. Consequently the folded endpoints and necessary checksum reduce to the sixteen independent classes \((q\bmod4,k\bmod4)\), with no restriction to diagonal widths.

## Complete residue cardinalities

`ScalarResidues` proves, with actual coefficient-word witnesses, that a signed alternating sum on \(n\) coefficients fills the entire integer interval

\[
[-18\lfloor n/2\rfloor,\,-18\lfloor n/2\rfloor+18n].
\]

The complete duplicate-free residue list therefore has length \(\min(101,18n+1)\). The zero-length case is included.

`MomentWords` proves both directions of the independent rectangle for the even and odd subsequences. The reverse direction interleaves the two actual realizing words and proves the exact resulting moment, coefficient bounds, and length. Thus attainability is established for words, not only for abstract residue coordinates.

For junction length \(j\), the forward/reverse projection is

\[
(E,O)\longmapsto
(E+10O,\;10^{j-1}(E-10O))\pmod{101}.
\]

`project_injective` uses the explicit inverses of2,20, and every power of10. `word_projection` identifies this projection with the literal evaluations of \(J\) and its reversal, handling the empty word separately. The list `junctionResidues j` has no duplicates, and membership is equivalent to an actual bounded word of exactly length \(j\) with the indicated two residues. Its length is exactly

\[
\min(101,18\lceil j/2\rceil+1)
\min(101,18\lfloor j/2\rfloor+1).
\]

The counts at lengths0 through12 are

\[
1,19,361,703,1369,2035,3025,4015,5329,6643,8281,9191,10201.
\]

Every ordered residue pair occurs for every \(j\ge12\).

For an even palindrome of length \(c=2m\), the relevant \(O-E\) or \(E+O\) scalar also fills the same length-\(18m+1\) integer interval. Multiplication by9 or11 is invertible modulo101. `mem_centreResidues_full` proves an iff with actual full bounded palindromic coefficient words, using the exact first-half decomposition in the converse. Therefore the complete number of center residues is \(\min(101,9c+1)\), and all101 residues occur for every even \(c\ge12\).

These are complete projections of bounded coefficient words. They do not assert that arbitrary junction residue witnesses satisfy a prescribed physical carry trace or seam transition.

## Actual carries and the rooted clock

`carrySource P b` is computed recursively from the existing `Agent120.Neutral.norm` quotient carries. `carrySource_trace` identifies it with the weighted trace after the initial carry:

\[
K(P)=\sum_{i=1}^{|P|}c_i(-10)^i.
\]

The final carry \(c_{|P|}\) is included. `norm_negative_exact` proves the unmodded integer normalization balance. When the carry is binary, appending the genuine leading carry gives

\[
V_{-10}(y)=V_{-10}(P)+2K(P).
\]

The existing canonical-normalization bridge identifies \(y\) with the actual digits of the ordinary reverse-and-add successor. Reflection and the literal pair construction then yield

\[
S_{t+1}\equiv(2+9\gamma_t)S_t+
2\,10^{L_t+\gamma_t-1}K_t\pmod{101}.
\]

This coefficient is the source's \(1-10^{\gamma_t-2}\): for the two possible actual carries it is2 or11. The formalization uses nonnegative exponents and explicitly proves the inverse-power identities. It has no parity assumption on \(L_t\).

`RootedClock n N` specifies the actual terminal carries of the ordinary orbit: one exactly when \(t\bmod4=0\), zero otherwise, for \(t<N\). It does not assume a moment recurrence, carry-source recurrence, or width recurrence. `ordinary_length` derives \(L_{t+1}=L_t+\gamma_t\).

Four actual steps give the packet multiplier88 and carry weights8,4,2,1. Composing thirty packets proves

\[
L_{120}=L_0+30,\qquad
S_{120}\equiv84S_0+57\,10^{L_0}W_{120}\pmod{101},
\]

where

\[
W_{120}=\sum_{r=0}^{29}7^r
(8K_{4r}+4K_{4r+1}+2K_{4r+2}+K_{4r+3}).
\]

The explicit inverse is \(39(-10)^{L_0}\). `checksum_unique` proves uniqueness modulo101. `actual_sixteen_class_guard` and `rooted_all_centres_guard` apply this to actual source and target pair-word equalities. The latter uses the original `PaperMod11.rooted` word and extracts the first half and optional midpoint from any palindromic center. It requires neither a supplied center decomposition nor an assumed even midpoint.

For a genuine240-step clock, the second epoch is the actual orbit beginning at time120. Its width is derived to be \(L_0+30\), and \((-10)^{30}\equiv-1\). Consequently

\[
W_{\mathrm{next}}-W_{\mathrm{first}}
\equiv39(-10)^{L_0}
(83S_{120}+84S_0-S_{240})\pmod{101}.
\]

`actual_two_epoch_target` supplies the corresponding arbitrary even/odd folded endpoints. No return or safety conclusion is inferred from these necessary congruences.

## Complete five-copy physical source delta

For the literal word \(P_k=A\,U^kC\,V^kZ\), the ports in `Repeated` and `CarryDelta` are computed outputs of the actual normalizer. A reset block has the same output carry from either binary inlet. All thirty allowed \(U\) and their reversals satisfy this property; no reset premise remains in the motif-specific public theorem.

For \(k\ge1\), the proof derives the carry after \(A U^k\), the carry entering the first \(V\), and the carry entering \(Z\). The source append theorem gives an exact decomposition of \(K(P_k)\) into the five literal segments. Let \(s=|A|+3k\), \(t=s+|C|\), \(z=t+3k\), \(G_k=\sum_{r<k}10^r\), and \(b\) be the computed inlet to \(V\). Then

\[
\begin{aligned}
K(P_{k+5})-K(P_k)\equiv{}&(-10)^s a_U(\beta_U)+9K_C\\
&+(-10)^t\bigl(9a_V(b)+(1-2G_k)a_V(\beta_V)\bigr)-2K_Z
\pmod{101}.
\end{aligned}
\]

`regionSource` is defined from a literal prefix and its actual outgoing carry. `regionSource_actual` identifies it with the difference between the full prefix-plus-block source and the shorter prefix source. Thus \(K_C\) and \(K_Z\) in `motif_region_source_delta` are the actual center and suffix contributions, including the final carry. `actual_motif_source_delta` states the identity for actual numeric pair-word realizations of the two configured words.

The identity covers every bounded finite center, irrespective of parity or symmetry. The physical palindromic cases of both S12 and S38 follow directly. Its only positive repetition requirement is the source's \(k\ge1\), needed to fix the inlet after the repeated reset band. The arbitrary bounded prefix and arbitrary suffix strengthen the fixed-root case.

## Existing small-modulus proofs reused

The package imports `PaperMod11.rooted_even_centre` instead of re-proving that every even palindromic center gives alternating charge zero for any junction. It also imports actual ordinary mod9 epoch mass conservation from `PaperLength.ReturnGates`.

The exact five-copy rooted mass increment is270 because the motif mass is27. `rooted_mod9_automatic` compares the actual time120 pair mass with the proposed \(k+5\) target and proves their residues agree. `rooted_small_moduli` combines this actual statement with the existing even-center mod11 theorem. Neither congruence supplies a physical return.

## Endpoint map and verification

| Source claim | Principal endpoints |
| --- | --- |
| All-width even and odd folded formulas | `folded_even`, `folded_odd`, `folded_endpoint`, `actual_odd_midpoint` |
| Exact insertion and phase classes | `five_copy_moment`, `five_copy_compact`, `motif_five_moment`, `checksum_sixteen_classes` |
| Complete junction and even-center counts | `junctionResidues_exact`, `all_junction_residues`, `junction_count_table`, `mem_centreResidues_full`, `even_centre_count`, `all_even_centre_residues` |
| Actual one-step and120-step cocycle | `norm_negative_exact`, `ordinary_one_step`, `actual_packet`, `epoch_120`, `epoch_checksum` |
| Original rooted necessary guard, both center parities | `rooted_all_centres_guard`, `actual_sixteen_class_guard` |
| Two actual consecutive epochs | `two_epoch_checksum`, `actual_two_epoch_target` |
| Actual five-copy carry-source delta | `five_copy_source_delta`, `motif_region_source_delta`, `actual_motif_source_delta` |
| Existing mod9/mod11 compatibility | `rooted_mass_increment`, `rooted_small_moduli` |

There are15 registered modules and70 registered endpoints. `Main.lean` prints each endpoint for the axiom audit. All modules compile with Lean4.19.0 and Std, with no Mathlib. Two independent read-only semantic reviews passed: one covered the complete moment/residue/cardinality chain, and the other covered the actual normalization, carry-reset,120/240-step clock, original rooted-template adapters, and final endpoint scope. Local independent `lean4checker` replay passed for all15 modules in8.727 seconds, with peak473312 KB. A separate Main axiom audit passed for all70 registered endpoints in2.209 seconds, with peak428240 KB; every endpoint uses only the repository's allowed logical axioms. Registry/module coverage, forbidden-token checks, whitespace, and the result-note line cap also passed. The parent's official isolated `tools/verify.py --changed` gate remains the publication gate.

No theorem claims an actual same-interface seam return, a sufficient checksum, all-phase nonpalindromicity, a physical realization of every projected residue pair, or a decimal Lychrel number.
