# Read-only recovery of completed cap evidence

The original RIGHT24 run51611664761 and complete LEFT5 run51603763782 have finished. Their frozen artifact IDs, advertised compressed hashes, original bootstrap/source commits, final canonical report hashes and intake hashes are pinned in targets.json.

The workflow reuses the repository's established actions/download-artifact@v4 pattern to read those completed artifacts. recover.py checks extracted member hashes, exact source/registry pins, every retained canonical report/build/bundle/publication binding and the native input/exit receipts. It exposes the retained JSON in the recovery job log so work can continue while the local executor is offline. It performs no Lean compilation, solver invocation or native census.

The compressed archive digest is a metadata pin; this Python reader does not independently hash the original compressed ZIP. Its output states that limit explicitly. The official downloader's digest output can be compared separately. Original artifacts remain referenced without invented ZIP bytes.

A native UNSAT or UNKNOWN receipt is not a Lean exclusion. Model rows, if present, still require their own canonical Lean witness certificate.
