> **English reading copy.** This is a translated presentation of [the preserved source](REFERENCE_RETENTION.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Partial workflow evidence: exact-byte retention

Both uploads are non-self-contained failure artifacts. They contain reports plus proof receipts; the repository source tree is outside each ZIP. No source file or other missing archive member is fabricated.

The original bytes are preserved using the existing accepted50 part/reassembler format. The first complete ZIP also remains in [its immutable historical commit](https://github.com/taco-jpg/p196-algorithm/blob/10adaeee4df00b24a178bb2ba7d35cf078146975/research/checkpoints/494839-w20-accepted50-publication/maintenance-repairs/51641492440/original-evidence.zip).

| Failed run | ZIP bytes | ZIP SHA-256 | Metadata |
| --- | ---: | --- | --- |
| 51641492440 | 558738 | `2536cb236af73679c89e1fd09fde3155f87b62c04e20da875df932842e1f64a0` | [ARCHIVES.json](51641492440/ARCHIVES.json) |
| 51643424902 | 560006 | `640047edc10be16b2630883bc61e74f4e100788eca14b7120523e78b4be66d5c` | [ARCHIVES.json](51643424902/ARCHIVES.json) |

From either attempt directory, use the byte-identical existing restorer:

```sh
python3 reassemble.py --output /tmp/p196-publication-artifact --only evidence
```

[First restoration](51641492440/RESTORE_CHECK.json) and [second restoration](51643424902/RESTORE_CHECK.json) actually passed byte equality, ZIP CRC verification and the exact 34-member count. Neither invocation installed a cache, changed a ledger, or ran Lean.

[SOURCE_LINKS.json](51641492440/SOURCE_LINKS.json) binds all 15 reported source links to existing immutable targets at original accepted-source commit `a7842ebfc74bd383b390c66d07fd2092c1526cfc`. All 14 file targets were fetched with exact Git-blob, byte-count and SHA-256 checks; the directory target has its exact Git-tree identity. This records the real repository provenance without claiming that the targets were inside the partial upload.

The archived report bytes, checker, accepted proof receipts and resource history remain unchanged. Both original publication runs remain failures. A successful maintenance retry is still required before a separate recovery receipt can be published.
