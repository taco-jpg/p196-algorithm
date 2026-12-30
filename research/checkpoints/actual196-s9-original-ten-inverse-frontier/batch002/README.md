# Original10 focused frontier — batch002

Status: COMPUTATIONAL_ONLY_UNCOMPILED. Full resumable snapshot:21054 original10 rows,45279 nodes,91 computationally closed of213 original roots. The two new roots have a separate complete pure-original10 certificate in actual196-s9-two-further-tenth-exclusions/source-only in this same commit; they remain source-only until Lean succeeds.

This batch adds2500 fresh focused rows for16 previously small unresolved root components, followed by335 fresh original10 specializations of the new two-root certificate. All2835 appended rows have explicit Lean equality versions in checks/. Earlier rows0–18218 remain at the exact prior checkpoints referenced by20291e72b6eea7169e8b7d8ad2ccc6ed246f5192. Do not rerun them.

Use the original engine from b0a04ee6279d0db79f01835acc5327b660086ed6 batch000 and the FOCUSED_SCHEDULER.js.txt from20291e72b6eea7169e8b7d8ad2ccc6ed246f5192 batch001. Both focused sessions, their queues, cursors and seen IDs are retained in SNAPSHOT.json. The global queue remains append-only and can include already expanded nodes; inspect type0 to count pending nodes. The new specialization helper uses the identical engine classifier: export the existing private classify function when loading that engine; it does not alter inverse. Each overwritten terminal's former type, supplier and row index is retained in certificate_specializations. All raw ordered nongrowing/growing rows remain in rows.

No additional-width inverse, forward survivor-table evaluation, accepted-provider replay or native invocation occurred. P196 remains open.
