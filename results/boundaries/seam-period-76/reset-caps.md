# N76ResetCaps — actual one-step reset-cap families
Label: LEAN-VERIFIED; independent source/candidate reviews and unchanged public build/replay/axiom gate passed.
For each canonical phase, `[h,18*b] ++ M ++ [0,z]` admits every bounded middle wordM.
The caps fix the actual normalization inlets/exits; no free carry is assumed.
Both discarded borders of the complete physical window are proved.
All original seamGuards hold, so the actual nextSeam passes the original edge checker.
For middle length14, both source and target have width18.
The literal phase6 source `[0,0] ++ M ++ [0,4]` has successor head1.
The literal phase7 cap begins8, so those two cap choices cannot connect for any target middle.
This proves individual edges and one scoped incompatibility, not a closed cycle or196 entry.
Existing frames, normalization laws, and deterministic acceptance interfaces are reused.
Historical preparation note (retained): Import-only publication candidate; the separate public gate is pending at preparation.
Current verification: the separate public gate subsequently passed five builds, five fresh official kernel replays and 14 endpoint audits, as recorded in [the completed report](../../../reports/boundaries/seam-period-76/reset-caps.md).
