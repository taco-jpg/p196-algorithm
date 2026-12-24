# Trace734 source repair01

**Source-only repair, independently reviewed; actual compilation remains pending.**

The original hosted run51667493872 reported64 invalid dotted-constructor patterns,64 inaccessible-pattern follow-ons,64 dependent rewrite errors, 和 one documentation-comment parse error. The original source, logs, accepted dependencies, 和 frozen controller files remain unchanged.

The separate candidate qualifies64 LRAT constructor patterns, annotates their64 scrutinees with the accepted `Option Std.Tactic.BVDecide.LRAT.IntAction` type, 和 changes one unattached documentation marker to an ordinary comment. All734 theorem headers 和 proof bodies remain byte-identical. Original literals, coordinates, decoding, fallbacks, imports, axiom-print inventory, 和 bounds `65 <= j.val < 129` remain unchanged.

| Item | SHA256 | Bytes |
| --- | --- | ---: |
| Original failed source | `430dd03685808ef327e9a62d6e67a2902cbc57769ed1e3eaf117a71772f8f771` | 620934 |
| Repaired candidate | `03af4f1ee39a41dfc309c9069df7563af035829800da4d4887ddae794d2a791d` | 625861 |
| Exact diff `repair01.patch` | `4f8965044b44547a19933ecc1ac91765ad8c6107fa3f5378d4d6f0a06ea4332a` | 28376 |
| Source repair report | `59ac904872220a6da44c2c1a8dec8a12d35ec66de663ecea2c722aa20c9640ac` | 10079 |
| Deterministic repair script | `dfe04374005e633835d2156ab0f6ec0733596da4b736d3d1a64e67149583c655` | 8014 |

`independent_review/final_source_review.json` has status `PASS_STATIC_SOURCE_REPAIR_REVIEW`, SHA256 `dbb7b6f3d9fdd91e0231f133e7d2f8c110dff20b9c5381b1cb7d7043576eb5a1`. It independently checks the exact accepted action data, all64 decoder coordinates 和 sign conventions, the complete734 theorem texts, 和 the narrow diff. This establishes source-preservation review only. It does not establish compiler, official replay, axiom-audit, or mathematical acceptance.

`GENERATOR_REPAIR.md` records the exact emitter changes 和 the unavailable original generator's recorded identity. `evidence/` retains the exact accepted trace-block source 和 official LRAT type declarations used for the repair. No new native invocation, version query, remote mutation, theorem, assumption, or proof hole was introduced by this task.
