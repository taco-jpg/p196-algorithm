# Actual four-step centre-source cancellation

**LEAN-VERIFIED.** This package converts the complete mathematical theorem in `reports/boundaries/centre-flux/four-step-source.md`, using the actual midpoint definitions and all-base physical law from the frozen `PaperCentreBoundaryFlux` package.

## Exact ordinary theorem

`four_step_midpoint seed t` assumes only that the actual pair-word length at ordinary time t is even and that the next four actual terminal carries are1,0,1,0. It derives exact length growth by2 and

\[
9\mid 22(2Z_t+Z_{t+1})+2Z_{t+2}+Z_{t+3}.
\]

Each Z is `midpointBoundary 10` evaluated on the canonical ordinary orbit pair word. No independent carry variables, local recurrence, exterior band, centre return, or minimum centre width are premises. The first actual overflow proves that the input word is nonempty; subsequent actual normalization preserves that fact.

## Shared physical centre

For even initial length2h, the first overflow creates a middle pair coefficient2d, where d is the actual normalized output digit at position h. The following no-overflow addition has actual output middle digit

\[
e=2d+c_h-10c_{h+1}.
\]

The next pair word has middle coefficient2e. The proof derives both doubling identities from literal pair-word construction and actual normalized digits. The four reduced midpoint sources therefore satisfy

\[
2z_0+z_1\equiv e\pmod9,\quad z_2=-2e,\quad z_3=0,
\]

so8z₀+4z₁+2z₂+z₃ is zero modulo9. Reducing the physical sources via `physical_central_mod9`, and22 modulo9 to4, gives the source's exact S4 expression. These are symbolic identities for arbitrary actual centre digits and carries.

## Every number of blocks

`all_even_blocks` accepts any starting time and every natural k. An actual overflow schedule(1010)^k implies exact digit-length growth2k and cancellation of the entire physical midpoint accumulator. The induction uses the exact identity

\[
S_{p+4}=484S_p+22(2Z_p+Z_{p+1})+2Z_{p+2}+Z_{p+3},
\]

with even p; each four-step boundary remains at even length. `all_even_central_sums` additionally proves divisibility of the explicitly weighted sum of the four-case central sources by9.

`rec2_even_return_automatic` applies this universal theorem to the actual rec2 clock. `rec2_even_length_classes` supplies the paper's initial lengths400+o+96r for o=0 or2. Thus the mod9 central compatibility law is automatic in those classes, regardless of the centre width or internal digits.

## Scope and checks

The source's width5 residue-attainment census and odd-start counts are explicitly COMPUTED controls; they are not claimed by this mathematical conversion. The package proves no returned centre, centre-width exclusion, infinite orbit, or decimal Lychrel existence.

All three modules compile with Lean4.19.0 and pass independent local lean4checker replay. The15 registered endpoint axiom prints contain only permitted standard axioms. A separate read-only semantic review passed against the complete source mathematical claim. Files are `Actual.lean`, `Four.lean`, and `Main.lean`; the exact endpoint map is in `lean/registry.d/digit-carry/centres/four-step-centre-source/FourStepCentreSource.json`.
