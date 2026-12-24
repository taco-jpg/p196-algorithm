# Optional next-epoch low-carry units

Status: exact retained archive/model/mapping extraction complete. The new Lean
consumer is source-only 和 pending its canonical gate. The payload is INACTIVE.

The payload contains exactly three negative units on existing DIMACS variables:
-64595, -66155, -67713. Its exact header is "p cnf 306606 3".
The 42-byte lowcarry49-units.cnf has SHA-256
ef6a2621526548d0c5e8fecdae11a5c9356a2500a4a579feb34ba2fc25d9a23e.

These units encode the accepted actual lowCarry at times 49, 129, 209 after
coefficient index 2 being zero. Original CSP fields 17739, 19659, 21579 have
distinct native variable IDs. Both mapping layers are recorded in binding.json.

The accepted physical basis is SavedFiveCarry at
206313a85d4767fc65b4a8ffddc606aaa9f228fc, receipt
9d3abb0ab89f5ca88b57d07e4562769aa259aaaf.
The new consumer P196.W20ScalarT240.LowCarryUnits contains two endpoints.
It keeps both the original CSP-to-cap agreement 和 the three bit-to-CSP
agreements explicit. It does not prove the full CNF encoder.

Actual extraction ran in cloud V8 after the local workspace disconnected.
It verified the complete 4,961,675-byte ZIP SHA/Git blob, then nine selected
member hashes. Decompression used pako 2.1.0 from official nodeca/pako blob
587fbdd52115bb7d7215e0aeab5398280a4b1fdd. The exact ZIP helper used is saved in
zip-extraction-v8.js. The input-extraction.json receipt records its digest 和
all selected member digests. Full inputs remain in the immutable existing
archive referenced by binding.json; they are not duplicated here.

recover-inputs.py is a portable standard-library recovery/reproduction script.
Its source is prepared but was not run in the disconnected local environment.
Usage: python3 recover-inputs.py /path/to/cdcl-input52425.zip --output NEW_DIR
It only checks ZIP/hash/mapping data 和 writes a new isolated copy.

Current Generation3 source fa3d56f5 和 its Fourth1240 payload remain unchanged.
No native query, propagation, solver, live-input mutation, or new mathematical
census was performed. No phase50 restriction is included. Any future activation
remains with the constructor owner, as separately justified necessary clauses.
These units are not claimed to be old RUP-derived learning.
