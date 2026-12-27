# Twelve-row odd-gap experiment: interruption recovery

Status: **SOURCE_ONLY_UNCOMPILED / COMPUTATIONAL OBSERVATIONS, NOT A COVERAGE CERTIFICATE**.

This packet preserves the actual JavaScript functions used to extend the saved nine-row and eleven-row graphs, the exact initial-path-count Lean source, and diagnostic values visible before the shared execution runtime was replaced. The twelve-row state sets were not remotely saved and are absent. The growing-branch counts for m18 through m25 were not printed and are deliberately not reconstructed. The earlier eleven-row checkpoint remains intact at abe74ccca586c5e9d8fc88b4544c0bf2e82c1a3e.

## Mathematical specification

The fixed growth prefix is 00011000100, followed by h in {0,1}. At the common output prefix [11,11,0,0,0,0], the raw path counts are762 for h0 and816 for h1. These are multiplicities, not the704 and126 merged final state counts. The source theorem states only these two raw counts. It does not assert graph completeness or a result about the orbit of196.

A base eleven-row vertex is16*nineId+4*(code10-64)+(code11-64). The twelve-row vertex is count*base11+(code12-offset), with (count,offset)=(4,64) for h0 and(40,68) for h1. Transitions are restricted to the saved eleven-row coaccessible set. This is a necessary restriction inherited from the finite-centre specification, not a new proof that all canonical196 histories are covered.

For h0 the oldest row has width2m+8 and closes with an empty centre at the common cutm+4. For h1 its width is2m+7; the final common column at indexm+3 is its actual central column. The final input q must therefore be even, satisfy (q+old.low)/10=old.high, and have next.high=old.low. The gate is at the state before the final common column. Appending an empty centre after that transition would impose the wrong semantics. The generic attachment of this gate to a complete ordinary history remains unproved.

## Observations and exact limitations

The neutral branch transiently reached equal same-parity sets at m26/m28 and m27/m29. That exact comparison was printed before interruption, but the sets are not in this packet. The growing branch remained nonperiodic through m41, with49 accepting vertices at m35,37,39,41. Equal counts do not establish equal sets. Both branches had surviving local paths; neither supplied an exclusion of the odd-gap case.

No twelve-row ordinary witness has yet been extracted. No infinite family, full graph-language theorem, or original196 theorem is asserted. The small Lean source includes no sorry, admit, or added axioms but has not yet been compiled. It is deliberately stored outside the verified Lean tree.

## Recovery obligations

Reuse the pinned nine-row graph and eleven-row coaccessible set rather than recomputing their closures. Load only the two current parity frontiers and a typed membership array; serialize checkpoint deltas as strings before accumulating decoded histories. Recompute and save the lost twelve-row sets, verify the central-column gate against an independently constructed ordinary witness, and compile the count source. The old nested RLE histories are unavailable; no downstream argument may treat them as a saved certificate.
