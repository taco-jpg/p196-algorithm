# Original Fourth53 cache recovery

Status: AUTHENTICATED ORIGINAL CACHE OUTPUTS RECOVERED; NO NEW REPLAY.

Extraction run 51647422286 at f900e574 restored the exact original cache saved by run 51629654292, job 159585542209, on research/4363-outer-fourth53. The original source is ea260a2412f0c3f4a9020ee1436dffc15879547c. The original workflow failed after its successful mathematical verification; recovery preserves that distinction.

The original cache supplied both generated C files and their hash files, all six original olean/ilean/trace files, source/toolchain bytes, and the actual ten-entry replay ledger. Both selected replay keys were recomputed from the actual toolchain, olean, and trace bytes and matched the original receipt and saved ledger. All 21 packaged members match their recorded hashes. The ZIP digest matches the Actions artifact digest.

[original-artifact.zip](original-artifact.zip) is verbatim. [recovered-original-cache-outputs.tar.gz](recovered-original-cache-outputs.tar.gz) is newly packaged from genuine original cache members. [ARCHIVE_INVENTORY.json](ARCHIVE_INVENTORY.json) preserves the raw inventory; its lean/.lake paths denote archive members. [kernel-replay-ok.json](kernel-replay-ok.json) is the complete original ledger.

No compiler, checker, or verifier ran during extraction. No cache was saved, no object was regenerated, and no ledger entry was inserted. Later integration must preserve unrelated current ledger entries and use only matching actual keys. Historical resource costs remain in [original-build-replay-save.log](original-build-replay-save.log) and [original-verification.json](original-verification.json).

[AUTHENTICATION.json](AUTHENTICATION.json) and [local-authentication.py](local-authentication.py) record the read-only archive audit. No repository cache was installed. The earlier pre-job failure 51646815741 remains preserved in correction receipt 18d953000e8fbc3799f27a5f31b992b07f3f9afd; it did not test cache availability.
