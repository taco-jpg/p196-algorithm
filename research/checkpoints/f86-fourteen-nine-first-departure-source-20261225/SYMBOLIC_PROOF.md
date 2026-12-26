# SAME-history nine plateau: first departure

## Public contract

The theorem retains the original 17 binders, 14 premises, five conclusion implications and the complete Q14Pruning conclusion. The new implication assumes U10 = 14 and U14 = 9 in its conclusion. It does not add a width, predecessor, carry, or selected-column premise.

## Incoming history

The accepted EightContinuation endpoint supplies one canonical A/P pair and both actual growing edges. Its A prefix proves V ≥ 15, hence W ≥ 16 and L = W + 1 ≥ 17. The existing incoming U9 = 17 coupling on these same rows gives P9 = 9 and carry P (W − 10) = 0. Actual U10 = 14 then gives P10 = 5 with matched low/reflected carry. The accepted private matched_e_step transfers the matched base across each actual nine: 5→4→5→4→5 at columns 11 through 14.

## Physical invariant

The existing FourthColumn regular branch at U14 = 9 gives T14 = R14 = 9, reflected U/T cuts at L − 15 equal to zero, and reflected R cut δ equal to 0 or 1 according to Q9 = 1 or 2. Actual nongrowing emissions force the low U/T/R carries at 14 and then 15 all to equal one. This is the physical low111/back00δ frame, distinct from NineCorridor's public low100/back011 frame.

At any interior column i, the same matched incoming P frame gives base ≤ Ui + 1, so Ui ≥ 3 for base 4 or 5. Actual U/T/R nongrowth equations and the existing FourthColumn scalar lemma give Ui ∈ {3,4,9} with exact correlated rows. In the nine case, all three physical low carries remain one; the reflected U/T cuts remain zero and the reflected R cut remains δ. The accepted private matched transfer changes the base to 9 − base on the same P row.

## Finite first departure

Canonical U symmetry and the original residual endpoint give U(W − 1) = U1 = 7. Induction on the finite distance from column 15 to W − 1 therefore finds a first non-nine while retaining the same predecessor and physical frame at every earlier column. The local scalar result rules out the terminal value 7 at the departure, so its index is strictly before W − 1. The departure is 3 or 4; base 5 forces 4.

The actual growing identity and column equation at that same departure yield

    Ui + 10 * carry P (i + 1) = Pi + base + carry P (W − i).

The reflected and low carry quotient equations, admissibility Pi ≤ 18, base ∈ {4,5} and Ui ∈ {3,4} force Pi ∈ {0,9}. The formal proof separates Pi ≤ 8, Pi = 9 and Pi ≥ 10. It performs no external enumeration.

## Provenance and evidence

Ten private declarations are exact copies from the reviewed FourthColumn source. Five private declarations are exact copies from the accepted NineCorridor source at eb858255619becdea31314ffc2a64b1bebcdc62b, with admission blob 843341ce19440a8b31a97a131303cd599ebe20ca. The new module imports only Q14Pruning; NineCorridor is a copied-text reference, not a new import or object provider.

The full literal audit expands all inherited support predicates and every new frame/departure predicate. This packet contains source only. It has not been compiled, replayed, or audited by Lean, and no original endpoint or finite model was executed.
