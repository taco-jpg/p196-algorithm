# Source migration check archives

This package preserves four complete, already closed native-check ZIPs. The two
groups follow the purpose of the source change. Their original run numbers,
artifact names, source commits, control bodies, failure records, and independent
qualification remain distinct.

| Group | Archive kind | Original artifact | ZIP bytes | Carrier files |
| --- | --- | ---: | ---: | ---: |
| `later-additions` | Evidence | 18481256899 | 4,258,993 | 7 |
| `later-additions` | Objects | 18481765945 | 11,621,635 | 18 |
| `proof-repairs` | Evidence | 18482796450 | 660,910 | 1 |
| `proof-repairs` | Objects | 18483190240 | 17,628,780 | 26 |

The 52 UTF8 carriers encode four separate deterministic single-member gzip
streams. `MANIFEST.json` binds every complete original ZIP, gzip stream, part
range, decoded digest, carrier digest, original filename, run, and source.
`PUBLICATION.json` records the actual immutable CREATE acknowledgements and
complete readbacks. Raw ZIP and gzip Git identities are computed byte identities;
they are not claims that binary Git objects were remotely hosted.

## Restore the exact original bytes

From the repository root, choose an absent output directory whose parent exists:

```sh
python3 -B reproduction/verification/source-migration-checks/restore_archives.py --manifest reproduction/verification/source-migration-checks/MANIFEST.json --carriers reproduction/verification/source-migration-checks --output /tmp/p196-source-migration-archives
```

The output contains `product.zip` and `product.zip.gz` under each of the four
group/kind directories, plus `RESTORATION.json`. For example, the later-additions
evidence archive is restored at
`/tmp/p196-source-migration-archives/later-additions/evidence/product.zip`.
The reader checks the complete part census before creating output, checks exact
base64 and whole identities, accepts exactly one bounded gzip member, refuses
existing outputs, and preserves an explicit failure receipt after any partial
restoration. It does not extract ZIP members or make network requests.

The complete local roundtrip restored all 34,170,318 original bytes.
`ROUNDTRIP.json` and `recovery-evidence/` retain its actual command, interpreter,
complete streams, source measurements, and result. All 28 literal antecedent
reader cases and the 20 four-archive cases passed unfiltered. The exact preceding
adapter and its complete forward/inverse changes are in `READER_PAIR.json`.

## Preserve the original qualifications

Each group's `qualification/` directory contains the original passive reader,
Root decision, integrity census, complete selected native controls, and retained
observer corrections. Each `independent/` directory contains the separately
completed independent decision, exact result, reader, and complete replay
streams. Historical `independent_review_pending` fields in original Root records
remain literal; the independent decisions are separately joined in
`PROVENANCE.json`.

The later-additions native step checked eight new modules and thirteen exact
dependencies, with 21 fresh compilations and same-object official replays, 330
public endpoints, and 84 cases. Its workflow completed with a failure: the final
diagnostic display exceeded its two-minute step limit after the native step and
both artifact uploads succeeded. The whole workflow is not relabeled successful.
Its earlier checkout failure and the exact sparse-path correction remain under
`later-additions/history/`. The earlier failure archive's three-carrier locator
is retained as historical metadata; those three carriers are not part of this
four-new-archive restoration domain.

The proof-repairs run checked two proof-local repairs and 52 exact dependencies,
with 54 fresh compilations and same-object official replays, 23 public queries,
and 96 cases. That workflow completed successfully. Its diagnostic-display-only
allowance correction remains under `proof-repairs/history/`; native limits and
all runtime predicates remained separate and unchanged.

`current-source-binding/JOIN.json` is the separately supplied Root record joining
the unchanged identities of 74 distinct modules to canonical source
`a3ccd54e094235f8cd6a6a133ba63ef3c3851871`. One dependency is shared by the two
scopes. The record does not claim a fresh compilation of the entire current
repository. Preservation does not extend either native scope.

## Inspect the literal passive readers

The recorded passive readers are preserved without retargeting. To replay a
Root passive reader, copy its `qualification/` directory to a new scratch
directory, then copy the two restored ZIPs into that directory using their
original filenames. For later additions these filenames are
`p196-fresh21-run2-18481256899.zip` and
`p196-fresh21-run2-18481765945.zip`; for proof repairs they are
`p196-fresh54-18482796450.zip` and `p196-fresh54-18483190240.zip`.
Run `python3 -B review_closed_products.py` in the copied directory. This reads
retained native evidence and may write a new local passive result. It does not
compile Lean or reacquire artifacts. Keep the canonical historical records
unchanged. Independent reader scripts retain their original relative workspace
expectations and are documented by their original source and results.

This package grants byte recovery only. It neither installs generated objects
into a build tree nor grants full repository compilation, fresh replay,
current-source admission, main publication, or any new original endpoint request.
