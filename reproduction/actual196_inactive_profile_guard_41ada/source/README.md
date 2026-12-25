# Existing Rc/raw guard adapter — pending proof acceptance

P196 remains **UNRESOLVED**. The narrow adapter source is pending independent review, strict ProfileWitness1/9 acceptance, 和 new controls. No clause emission, native query, or solver execution has occurred.

The exact existing keys are `('Rc', a, b, states[rep(i)])` 和 `('canonical_safety_raw', a, m)`. Both DFA coordinates of Rc receive separate cutoff guards; equal coordinates share the same clause. The native transducer index is never treated as a DFA coordinate. The adapter enumerates the27 accepted representative indices, uses dictionary lookups for existing IDs, 和 allocates zero atoms.

The intended clauses are `active(a) OR NOT Rc`, `active(b) OR NOT Rc`, 和 `active(a) OR NOT raw`. All original constraints 和 original candidate checks remain required. The cutoff remains unknown with20<=K<=N, including K=N. Collector clauses are one-way implications; automatic collector-zero propagation is not claimed.

Semantic source: ProfileWitness source66b19ba265c55e52a4e86a68796a3f1f2cc9d132, reviewed childab1e7cc12112cb89d333ca632227fe2ca780e33c, module `P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailProfileWitness`. Its nine endpoints are still UNCOMPILED at publication. Accepted InactiveTail1/14, NativeWitness1/5, incoming9/62, anchored4/16, 和 reachable4/10 gates remain separate.

The active distinct36-tail run51707123790 is unchanged. A future constructor requires completed acceptance, independent numeric correspondence review, new adapter controls, 和 a separate exact source packet. The local workspace went offline during the first source write; the failed write is recorded in `source_status.json`. No local file creation is assumed.
