# Audit binder repair after actual run 51663098360

## Actual evidence

- Source commit: a0d08e52c2c4e33281030da5cef2814243c20a61.
- Evidence commit: 653ba665c7e3efb6297124f6e00a655e66b8728a.
- Evidence directory: reports/research/Serotine91OuterOneSupport/51663098360_1/.
- Scalar strict compilation: PASS; exit 0.
- Scalar official same-object replay: PASS; exit 0.
- Scalar imported type/axiom audit: FAIL; exit 1.
- Scalar object: 813912 bytes, SHA256 d9296675753264a0611131356af9ecfe186be6b5a3c5203d09ad44d19575e29b.
- Actual audit log SHA256: f40cd06cc6d0141bc48c50a2088ca0cd3eb7d7502deb1dc933f462123ccae050.
- Witness 和 Physical: not started. No module received full three-stage acceptance.

The four actual Scalar diagnostics report unused universally quantified hypothesis names hx, hc, hu, h in the imported examples. The audit printed the expected endpoint axioms: scalar_sound 和 scalar_complete use propext/Quot.sound; supportedPairs_count uses no axioms. The warning is treated as an error by the required strict audit command.

## Repair scope

Prefix every unused hypothesis binder name in the fifteen explicit audit examples with an underscore. The names are h, h0, hL, hN, ha, hc, hd, hg, hn, hsource, ht, htarget, hu, hx. The three audit files 和 their exact input.json type_examples change only by alpha-renaming these bound names. Mathematical types, imports, theorem names, axiom checks, compiler flags, warning policy, source files 和 source hashes are unchanged.

The repaired audits remain unexecuted. This is a source-only repair checkpoint, not native acceptance.

## Required retry semantics

The Scalar compile/replay object 和 actual receipts must be restored by exact immutable hash. Repeat only its corrected imported audit, then start the unchanged Witness 和 Physical stages in dependency order. No existing dependency compilation/replay is needed. This binder-only checkpoint retains the initial controller; a separately reviewed partial-stage reuse adapter must be composed before any launch. No branch ref or job was created by preparing this checkpoint.

Original audit failure files remain unchanged in the evidence commit above.

## Composed retry adapter

A descendant of this binder-only checkpoint now supplies exact Scalar compile/replay reuse. The historical status and evidence above remain unchanged. The adapter restores the object and fifteen immutable historical files from653ba665, keeps both original successful receipts byte-for-byte, preserves the failed audit, and performs one corrected Scalar audit before the six Witness/Physical stages. Result metadata records seven new native processes, two reused successful stages, and the distinct stage origins and audit hashes. Native acceptance remains pending the separately reviewed retry execution.

## Later actual acceptance and continuation

The note above records the earlier source-only checkpoint. Run51664926479 subsequently accepted Scalar completely; Witness compilation then failed at three proof sites. Carrier47bc2bc preserves that outcome. This continuation copies Scalar's complete accepted result verbatim and records zero current Scalar native calls in a separate reuse.json. Only repaired Witness and Physical launch new native stages.
