# Reachable filter36 candidate obstruction

The saved 2907-state reachable product has an intermediate alias at state 1026 and a forced/rejected collision at state 2773. This source uses 13 of the 30 saved cells; all other transitions, final labels and support lists remain arbitrary.

The first nine canonical Horn paths are copied exactly from the repaired firstproof source. The new step transports the forced final(None) value across the first alias and applies the saved root-0 path with edges 9, 60 and 445 and terminal 9. The existing exceptional bad monitor rejects [11,0,0,11]/None at the same final state.

Only the accepted SparseSafetySink0001 import and its 24-module closure are used. No uncompiled donor module is imported. The target source is UNCOMPILED; all actual invocation counters remain zero. P196 remains unresolved.

See source_API.json for exact statements and required fields, literal_mapping.json for saved witness provenance, and derivation/exact_source_derivation.json for all eight reversible source edits. The source-preparation parent is the exact diagnosis commit fa30f87269b099999083c6dff1195036386265af.
