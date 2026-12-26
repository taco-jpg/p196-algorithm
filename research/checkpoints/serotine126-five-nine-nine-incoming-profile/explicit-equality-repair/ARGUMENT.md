# Explicit equality selection repair

R134 identified a source-level substitution-selection blocker in the second public proof. Earlier actual-carry equalities contain a on their right side, so the former `subst a` can select one of those equalities instead of the later `ha1 : a = 1`. The successor uses `subst ha1` at the same position.

The two public propositions, all 37 declaration headers, all 35 private bodies, the first public proof, imports, options, axiom-print commands, and the entire full2 audit are unchanged. The second public proof differs only by these two added characters. The exact forward/inverse is recorded. All mathematical branches, clocks, widths, and actual-carry correlations remain as in the original author packet.

The old pair is preserved as static-blocked history; no failed native attempt or arithmetic counterexample is asserted. The corrected pair remains source-only pending genuine review and native verification. No current gate selection is changed by this packet.
