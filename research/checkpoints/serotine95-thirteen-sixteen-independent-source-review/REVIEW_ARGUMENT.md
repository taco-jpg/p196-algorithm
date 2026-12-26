# ThirteenSixteen independent source/API review

Current pair: `95930d26efd91479c43f958aac0c78fa745588cd`. Status: `SOURCE_API_PASS_NATIVE_PENDING`.

The complete public types are retained in COMBINED_REVIEW.json. Both use the same actual 196 canonical history. From `[13,16,1+9*f]`, the three nongrowing predecessors have prefixes `[6,18,4*f]`, `[3,9,2*f]`, and `[1,9,10+f]`. Their canonical witnesses, admissibility, widths, low/reflected carry cuts and complete output-column joins remain explicit. The second endpoint adds a growing fourth predecessor of width `W-1`, with prefix `[10,8+9*a,2+f+9*b]` and actual carry bits.

The third-row local cover retains both `[1,9+5*b,10+f-b]` branches. Accepted Global applies to the SAME canonical row at time `k-3`; its second-column bound selects `b=0`. The wrap arm survives. The ordinary-decide scalar witness records why dropping this arm would be invalid. No actual occurrence or final impossibility is claimed.

The current source differs from the original pair in one private helper. Its proof retains outer emission and separately proves `carry p 1 = p 0 / 10` directly from the carry recursion, then invokes `omega`. This matches Root's settled shared-failure diagnosis; the earlier explanation about a missing inequality was retracted. Complete forward/inverse checks preserve all 37 headers, both public proof bodies, every other declaration and the entire audit. Resources and safeguards are unchanged.

The independent binding checker passes 111 checks, with 15 manual source/math/API findings. Separate one-time bounded diagnostics cover 1240 assignments for nine new scalar implications and four retained witness cells. These diagnostics confer no native credit. Nineteen original donor declarations were authenticated: eighteen remain exact, while the shared helper is explicitly repaired. Accepted Foundation and Global are reused without proof reruns.

The first binding-checker invocation used two incorrect reviewer conventions: author raw spans omit one separator space before `:=`, and author API metadata uses `source_packet_commit`. The five initial failures and exact reviewer corrections are saved. Source/audit bytes were not changed; canonical types and direct source/audit raw equality were already exact.

Native compilation, official replay and full imported audits remain pending. This review did not access original endpoints or binary objects, run native processes, or alter refs or active gates.
