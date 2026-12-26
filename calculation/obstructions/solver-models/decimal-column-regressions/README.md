# Rejected solver-model regression archive

**`REJECTED_model.smt2` is invalid as an invariant of the original relation.**
It is retained as reproducible diagnostic evidence. It establishes no p72
exclusion and no statement about the decimal conjecture.

The complete model was exported from the period72/even8a query in
`original_query.smt2`. The original fixedpoint query line is recorded exactly;
the Z3 Python API was used to supply the ground query during execution.

With Python and `z3-solver`, reproduce the independent ordinary-div/mod audit:

```sh
python3 audit_spacer.py REJECTED_model.smt2 --out replay.json
```

The known first-column obligation returns a counterexample. The literal
top-level conjunct `(not D)` is recorded in `compact_clause.smt2`; its AST
position, variable sorts, byte offset, source length, and SHA-256 are in
`compact_clause.json`. The full-model extraction is an external parsing step.

The mathematical diagnostic is in
`lean/P196/Certificates/Encoding/DecimalColumnEncoding/RejectedStartedClause.lean`. It kernel-proves
that the exact translated clause rejects the already verified reachable
destination and cannot be implied by any root-containing inductive invariant.
No repair is achieved by simply deleting one clause; the independent audit
also observed other failed conjuncts. No repaired model is included here.
