# Native prefix product custody

This verification package preserves the complete original common04/common05
product archives from the shared public Lean corpus. Its location groups the
cross-subject compiler evidence by its verification purpose. The partition names
remain literal identities from the producing workflow.

## Preserved bytes

| Original partition | Original artifact | Raw ZIP bytes | UTF8 carriers |
| --- | --- | ---: | ---: |
| common04 | 18473162564 | 37,598,204 | 55 |
| common05 | 18474654432 | 73,724,626 | 105 |

All 160 carrier blobs have acknowledged immutable CREATE results plus complete
matching readbacks. `PUBLICATION.json` joins both separately owned journals.
`MANIFEST.json` retains every raw ZIP, gzip, carrier, offset, size, digest.
Raw ZIP/gzip Git identities are computed identities, not hosted binary-object claims.
Both original download endpoints are closed; this reader makes no network request.

## Offline restoration

From the repository root, choose a new absent output directory:

```sh
python3 -B reproduction/verification/native-prefix-products/restore_products.py --manifest reproduction/verification/native-prefix-products/MANIFEST.json --carriers reproduction/verification/native-prefix-products --output /tmp/p196-prefix-products-restored
```

The output contains each exact `product.zip`, its exact `product.zip.gz`, plus a
new `RESTORATION.json`. Existing output paths are refused. No ZIP member is extracted.
The reader rechecks the complete part census, canonical base64, a single gzip
member, exact output bounds, complete whole identities, ordinary files, source
immutability. Partial failures remain explicit; there is no automatic retry.

The unchanged reader has 28 literal antecedent cases plus 16 selected-domain
cases. `LOCAL_EVIDENCE.json` records the executed commands, complete streams,
source identities; `ROUNDTRIP.json` records the completed two-ZIP restoration.
Tests write local case receipts, so run them in a disposable copy if required.

## Acceptance boundary

Byte recovery does not restore generated Lean objects into a build tree. It
does not grant official replay, public-query, audit, current-source, or final
repository acceptance. The separate completed product review covers 436 owned
compilations, conditional on the complete 871-module retained prerequisite
bridge. That prerequisite admission remains a distinct strict validation step.
`PROVENANCE.json` preserves this boundary plus the original run/source identities.
