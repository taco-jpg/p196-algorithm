# Recovery2 synthetic12 source

Status: SOURCE_ONLY_NOT_INVOKED. Exactly12 cases are authored for the frozen reader d45eb7cd186b5b8ae2db7d4017031f25baf65093. This is a new fixture file, with no predecessor fixture or claimed fixture inverse. The complete current source and every complete declaration are preserved in the API descriptor.

The intended staged layout is `gate/tests.py`, `gate/reader.py`, `gate/INPUTS.json` and the three original metadata JSON files named by the reader. The workflow calls `tests.py --report <path>`. `--reader` is an optional fixture-only path override. The reader must match its complete byte/SHA/Git pin before import. Its top-level main guard prevents an original acquisition during import.

| Case | Meaningful behavior covered |
| --- | --- |
| 1 | Strict JSON, duplicate keys, invalid UTF8 and all three raw identity fields. |
| 2 | Frozen config and all three historical metadata bindings, including repinned semantic mutation rejection. |
| 3 | Exact cancelled original run/job identity and complete single-job selection. |
| 4 | Trusted HTTPS redirects, host spoofing/userinfo/port/fragment negatives and disabled automatic redirects. |
| 5 | Exact cap, empty stream, binary byte preservation and complete pins. |
| 6 | One-byte overflow retains only the bounded prefix; nonbyte response is refused. |
| 7 | Before-read, after-read, after-EOF and final deadlines, plus exact-deadline acceptance. |
| 8 | Interrupted prefix and the actual reader main failure path under mocks, preserving partial pins and the prior UNKNOWN outcome. |
| 9 | Final file-hash deadline, size cap and regular nonsymlink file validation. |
| 10 | Exclusive raw output, execution directory and acquisition latch; no log call after an existing latch. |
| 11 | The complete actual activation validator against seven mocked Git reads, with exact ready/workflow inverses and negative scope tests. |
| 12 | The actual API metadata/redirect/download helpers against one mocked opener, preserving exact raw bytes and stripping the API token before storage access. |

Network and subprocess entry points are denied throughout fixture execution. The only log-like bytes are small invented byte strings. No actual endpoint, old log, proof object or compressed payload is accessed. The three existing JSON history files are metadata only. The cases that call the real reader main replace its API and activation entry points explicitly; case11 independently exercises the unmodified activation validator with mocked Git metadata.

Author validation comprised141 static AST/source/API checks. Both Python files parsed and compiled to code objects without module import or execution. All12 case definitions, the exact test tuple, required count, report CLI, complete reader interfaces, mock confinement and original metadata pins were checked. These results are not a claim that the fixtures have passed execution; that gate remains owned by Runtime after independent review.

Two large authoring calls were aborted before dispatch by incoming coordination messages. Neither call mutated a file or invoked a reader. The sources were then saved in smaller blocks. No failed fixture run exists because no fixture was run.
