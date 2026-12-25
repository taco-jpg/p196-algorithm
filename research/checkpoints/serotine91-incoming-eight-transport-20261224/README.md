# Independent eight-column transport

Status: COMPLETE SOURCE, UNCOMPILED.

This module is the exact prefix of488535c8's Core8 R2 source before `def terminalCases`, with only the enclosing namespace changed. A single axiom-print command 和 the matching namespace end are appended. Every retained proof, definition, private helper, macro target, import, 和 option is unchanged. The inherited header comment is retained verbatim as part of this exact extraction; the finite terminal refinements it originally introduced are omitted here.

The sole public endpoint is `P196.Direct196Nongrowth.FixedIncomingEightTransport.numeric_terminal_membership8`. For the same supplied canonical rows at orbit n(t+i), widths at least8, 和 a nonempty six-prefix history ps, it places the actual final eight-prefix in `liftedEight ps`. Its imported audit copies the existing expanded intended type, changing only the module namespace.

Retained definitions: extensionsEight 和 liftedEight.
Retained private helpers: advance_contains, prefix_in_extensionsEight, numeric_forward_admitted, walk_contains_numeric.
The accepted Core7 advance alias target is unchanged.

No terminalCases, closed nine-row walk evaluation, checked_history proof, or finite tightened-sum endpoint is present. Root owns the downstream import/private-name retargets.129 owns the isolated controller. The intended original route retains8 GiB 和1200 seconds per stage, with no old native calls.

Source: 6779 B / 5b5608914a7a3f1f6c875a7eeb793563b7e055d5c8399ef86d8e21c1b6c2fb08.
Audit: 1340 B / b7601719eb36c6308d4233170712ab715e7c51a0d280256e845d67780e429d4e.
