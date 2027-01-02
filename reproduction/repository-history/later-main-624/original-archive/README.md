# Original archive for the later 624-commit history

This directory preserves the literal original history artifact from run `53321174136`, attempt `1`, artifact `18475288908`. The 60 files in [archive-parts/](archive-parts/) are independently encoded base64 carriers. [MANIFEST.json](MANIFEST.json) fixes every carrier, decoded byte range, and complete archive identity.

The carriers reconstruct one gzip member containing the exact original ZIP. This representation preserves the ZIP bytes, member ordering, metadata, compressed entries, and all original streams without rewriting or extracting them.

| Byte domain | Complete size | SHA-256 |
| --- | ---: | --- |
| 60 UTF8 carriers, including final LF | 166,730,864 | Individual identities in MANIFEST.json |
| One complete gzip stream | 125,048,042 | `0e403970e1a54476bbbf8e03f05bde3a879d97b5d7c62f1f91a2e34a97ab7054` |
| Literal original ZIP | 419,580,692 | `056f47eb652022fe39992987c42bb1a3768584cc0986818301317707e44943e0` |

## Restore the original bytes offline

Use Python 3 with the standard library. The output directory must not already exist; its parent must exist with at least 545 MiB available.

```bash
python3 -I -B /path/to/original-archive/recover_archive.py \
  --output /path/to/new-tail624-restoration
```

[recover_archive.py](recover_archive.py) verifies the fixed manifest, all 60 complete carrier identities, strict canonical base64, contiguous decoded ranges, and both complete archive identities. It writes bounded chunks, permits one gzip member only, and refuses malformed input, truncation, extra members, trailing data, decoded-size overruns, symlink inputs, and existing output paths. No network access is used.

A successful run creates `original-history-artifact.zip.gz`, `original-history-artifact.zip`, and a fresh `RESTORATION.json` in the selected output directory. Failure retains only the controlled partial output and an explicit refusal record. The reader never extracts archive members or runs the original programs.

## Retained recovery evidence

[RESTORATION.json](RESTORATION.json) is the exact recorded first offline restoration: all 60 carriers and decoded parts, complete gzip and ZIP readbacks, 31.52 seconds in the reader, and 27,788 KiB peak RSS. Its original scratch paths are retained as provenance. A separate controlled process receipt records return code zero, unchanged reader/test/manifest files, and 512 MiB address-space, 300-second CPU, and 600-second wall limits. The source packet also retains 28 passing local refusal cases.

The complete gzip and ZIP identities are logical whole-file identities. The durable Git representation is the 60 carrier blobs; neither large whole archive is represented as a hosted Git blob. Recovery evidence establishes exact byte preservation. Mathematical validation, history completeness, and native execution remain separate recorded decisions.
