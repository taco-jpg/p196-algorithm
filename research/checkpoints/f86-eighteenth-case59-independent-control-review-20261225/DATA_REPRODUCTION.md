# Exact Case59 control DATA reproduction

The candidate is commit 37d2becedd6edf10264de8d01178f8a08c0bff0a, packet root research/checkpoints/f86-eighteenth-case-exclusion-native-20261225. Read the 75 complete UTF-8 paths named in REVIEW_INPUT_BINDINGS.json from that immutable candidate. Preserve bytes, including terminal LF. The six Git input files and whole-read coverage are in this review packet.

Run only the pure DATA wrapper:

```text
node REPRODUCE_REVIEW.cjs CANDIDATE_PACKET REVIEW_PACKET OUTPUT_JSON
```

This reproduces 11,965 independent records and 31 final schema/ancestor checks byte-for-byte. It does not load or execute any Python controller/helper, Lean, model, or original endpoint. The wrapper is portable but was not run on the offline host; the identical independent functions were actually evaluated in Cloud JavaScript.

The 3,878-record author suite was separately executed once against its exact 66-path ordered recipe plus recipe file. Its complete byte-identical result is AUTHOR_REPRODUCED_DATA.json. The original 12,254-check Eighteenth native suite and the decoder fixture suite were not repeated. The seven final-map predicates were separately reproduced. Current Case native run, job, head and object remain unknown.

Control approval requires the exact main receipt maps. Root alone confirms live authority, checks the unused route, installs the genuine receipt, updates only the two permitted packet files and copies the identical workflow before any first native launch. This control review does not issue native admission.
