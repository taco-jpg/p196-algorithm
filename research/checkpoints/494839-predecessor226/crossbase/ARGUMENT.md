# Actual phase73 cross-base carry analysis

Source: 908c985293a5bc2b80daa6460a3c184633765c3e; 9119 bytes; SHA256 479703ef6269966e930dc6d615fecb42ca07270f409ef0b7d8ca04f014eeaecc.
Status: SOURCE_ONLY / NOT_INVOKED. Seven audits remain pending. No global cap exclusion is claimed.

## Exact result

The accepted Tail theorem fixes the last coefficient of every actual row. At phases73,153,233 those coefficients are16,10,4. Consequently, for any k<width the three actual suffixes obtained by dropping k coefficients are pairwise distinct. This rules out a proposed identification of the actual rows or suffixes based on the checker-port period80. It does not assert that their outer prefixes differ.

Every scalar in [8,16,14,10,2,4] resets an arbitrary binary incoming carry to scalarCarry. Hence a nonempty omitted suffix of an actual row has the same normalization exit under either binary right input. The proof uses the actual scalar tail and ordinary list decomposition; no local-edge search is used. The actual depth2 inlet remains its original scalarCarry instance on the same omitted suffix.

The existing15-row cover and the corrected TwoCell inlet theorem combine to give a same-row alternative: second12, third11..18, actual depth2 inlet1; or second17, third in[1,2,3,5,6,7,8], actual inlet0. This adds the inlet to the existing complete triple bounds without choosing an inlet independently.

## Exact obstruction to a weaker source-only argument

sourcePortRow chooses [11,12,11,scalar t] or [11,17,1,scalar t] at each t in73,153,233. The proposed independent_source_port_choices theorem quantifies both choices independently at all three bases and retains length4, coefficient bounds, membership in the15-triple cover, BOTH full normalization source exits, the correct scalar tail, and the chosen actual depth2 inlet.

This is a six-case source certificate only. It has no target row, no raw output equation, and no capsB witness. It therefore blocks a branch relation derived solely from the displayed source ports/tails/cover, while leaving all full temporal and cyclic compatibility questions open. The original240 edges can impose additional restrictions; no counterexample to a complete cap or to an unknown global theorem is asserted.

The first source choice normalizes its high third coefficient11 to carry1; the second choice normalizes coefficient1 to carry0. Both choices then normalize17 or12 and11 to the same prescribed high source port. The final scalar coefficient fixes the low exit independently. These facts explain why source exits alone cannot couple the three branch choices.

## Proof/API boundary

All11 own declarations and19 full called declarations are retained with complete types, bodies, source pins, and byte intervals. Five whole called sources are bound: Spec, Tail, correctedTwoCell, currentThreeCellFinite, currentThreeCellActual. No new generic physical transport is introduced.

The initial static comparison had two reviewer metadata-shape failures: the inherited norm record used start_byte/end_byte. Its full/type/body/source identities were already correct. The current metadata explicitly preserves that old span and supplies the equivalent char_start/char_end/byte_start/byte_end record. Current221 identity/interface checks pass. No Lean, physical predicate, query, fixture, object, or native invocation occurred.

The original minimal15 peer remains CLOSED2850/0 at689ea8816be15f74364505feb0699c8738a5ba9d. CorrectedTwoCell and the new pair remain native-pending suppliers. The unchanged25 original imports retain their raw-before-install qualifications. A hypothetical combined verification would contain four pending sources,25 original imports,29 modules,27 pending prints; no native cohort has been selected or altered.

## Remaining mathematical obligation

No nontrivial relation among the three actual phase73 branch choices has been derived. Such a relation must use temporal coupling beyond the displayed source conditions. Exact common-suffix equality is impossible, rather than an available premise. Frontier separately owns whole-row240-step arithmetic conservation; Root separately owns the three local depth3 inlet refinements. Neither lane is duplicated here.
