# Exact inverse residue lift

Status: preliminary Lean source; native compilation, official same-object
kernel replay, and imported full-type audit are pending. P196 is unresolved.

The source keeps the ordered coefficients of a physical zero path. Each
inverse edge reuses `inverseFeed` and changes the residue by the already
established `residueStep`. The completeness theorem propagates the terminal
residue through the entire labelled path. The canonical-numeral consumer
uses the same coefficient list in the numeral's half-word and in the
physical path, obtaining inlet residue 2 from terminal residue
`(11 - d h) % 11`.

This module does not certify a finite saved graph, an empty inverse layer,
or any unconditional original196 exclusion. No physical generator was
executed to create it. It depends on the separately prepared exact
word-labelled path module and corrected residue module.
