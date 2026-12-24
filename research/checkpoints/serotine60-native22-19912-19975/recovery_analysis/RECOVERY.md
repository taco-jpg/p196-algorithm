# Actual first10 audit recovery

The retained artifacts from run `51656787785`, commit `16d7872e5461ef00363086f5400b3e5aeba31be7`, establish three local Lean modules with 28 public theorem endpoints. The run's overall conclusion remains `failure`.

The two direct modules, `SavedRupDirect19963` and `SavedRupDirect19950`, each passed compilation, same-object official replay, and imported endpoint/axiom audit. `SavedRupTransports19912_19919` passed compilation and official replay. Its imported audit process also returned zero; the wrapper then rejected the eight binder-bearing `localFormula_clausewise` headers using a name-followed-immediately-by-colon regular expression.

The failed audit receipt is preserved unchanged. `actual_audit_recovery.json` records a separate evidence-only recovery after exact source, audit, object, runtime, complete import-closure, command, endpoint, and axiom checks. No native stage was repeated.

## Mathematical statements

For each of the ten local actions 19912–19919, 19950, and 19963, the verified source defines `localFormula := savedHints ++ negUnits savedLearned` and provides:

```lean
saved_local_unsat : CNF.Unsat localFormula
saved_clause_entailment : EntailsClause savedHints savedLearned
```

Each of actions 19912–19919 also has the verified transport statement:

```lean
localFormula_clausewise :
  ∀ c ∈ renamedFormula, ∃ d ∈ localFormula, c.Perm d
```

The full endpoint names, printed imported types, source hashes, original archive members, object hashes, and all three stage receipts are retained in the recovery JSON. `source_statement_conformance.json` checks these exact source declarations against the accepted imported endpoints. Direct endpoints use only `propext` and `Quot.sound`; transport endpoints additionally use `Classical.choice`.

These results supply local clause entailments. Exact global `SavedTraceAssembly` bindings and the full P196 objective remain pending.

## Immutable evidence

- Actual artifact: `17797008510`, 1,925,201 bytes. ZIP SHA256 `3b356de2be4ea0fbcdedffd56766b92a67650aa46ae72084ab3eb4ac6344a5cf`.
- Executed profile SHA256 `3190e515c6be722126f37fbbf7504500cfa9426d39259a5a2dffc2fc52e0ac3d`.
- Direct19963 object SHA256 `0be610182655427bb56dfcaec597e154479bbd9e5f8ddfc0a0062f9f500d29a6`.
- Direct19950 object SHA256 `559ac6283bc05eeefa4a908231d698b2eac6ac11dfe7fe24a353e71b19cd17c3`.
- Transports19912_19919 object SHA256 `70f8d2cafea7e48ebb6f101797ce360c0e37cdc9e0fea272ee26dc731bde0a28`.

The recovery retains all nine original native stages and is intended to let continuation restore these three objects without repeating their accepted stages.
