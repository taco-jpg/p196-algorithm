# Saved native22 reduction isolation

This diagnostic preserves the exact accepted imports and saved input data. It runs four bounded direct compiler processes, with the supported execution-only `-j1` worker cap. Compiler exits, timeouts and generated files are retained separately for import loading, one256-clause relabel block, the global relabel equality and the saved LRAT check.

These results are not canonical acceptance or an official kernel replay. The immutable canonical source gate remains separate. No solver, trajectory search, imported-module rebuild or main publication is performed. Failed compiler cases are recorded and the diagnostic continues to the next independent case; a successful workflow means only that the observations were retained.
