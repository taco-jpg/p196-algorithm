# Terminal generated-output decoder

This immutable packet preserves the exact pure-V8 decoder for generated-patch log framing in maintenance d7e40b3aa4db9e64d55578f80163026edb559334. It is tooling only. It changes no workflow, controller, proof source, runtime, or activation.

The selected decoder is a6882e630cca61cbaf4ccced27c333d554efde84. Its production inputs are checksum.js and unchanged pako 2.1.0 inflate code from pinned upstream commit 3c06216518c259b569a5168dee867e6dabbe5160. Both upstream license texts are included. The pako deflater is a test-only dependency.

## Use

Verify each body against the publication map, then evaluate in pure V8:

```js
const H = new Function(checksumBody)();
const m = {exports:{}};
new Function('module','exports',pakoInflateBody)(m,m.exports);
const D = new Function(decoderBody)()(H,m.exports);
const result = D.decode(logText, {context:{run_id,job_id}});
```

The result contains exact verified file payloads as data_base64, deletion records, and transport identities. Optional expectedLog, expectedRaw, expectedGzip, expectedRecords, and allowPaths constrain intake further. Missing or incomplete frames fail; they are not interpreted as an empty patch.

The original producer does not embed run, job, or commit identity. Context is an independently supplied provenance label, not authenticated by these frames. The decoder does not apply patches or infer maintenance/native readiness.

## Preserved evidence

The full synthetic suite actually passed 34/0 against the preserved pre-provenance decoder. The selected decoder changes only caller_supplied from unconditional true to context !== null; two actual focused provenance checks passed. This is not a claim that the complete suite was rerun against the selected body. The original focused checker source was not separately retained; its actual report is included.

The original fixture-header failure is preserved with zero check credit. Pako's forced fixed-Huffman fixture emitted XFL=4, while the pinned producer emits XFL=0. The repaired synthetic fixture changes that header byte only. The original and repaired test programs, exact failure record, all 34 outcomes, captured four-chunk synthetic log, and fixture manifest are included.

To reproduce the 34-check observation using verified text bodies, load pako_deflate.min.js into another CommonJS-style module object, evaluate checks/synthetic_tests.js with `new Function(testBody + '; return syntheticDecoderTests;')()`, and call it with history/decoder.before-provenance.js, H, pakoInflateExports, and pakoDeflateExports. The returned sample_fixture_log is the separately retained synthetic log; removing that field gives the recorded result JSON object. This description is an invocation guide, not a new execution receipt.

No original CI log or artifact was acquired for this tooling task. No host, native, provider replay, ref action, or additional synthetic test execution occurred during publication.

## Preservation

All payloads are exact text bodies. Historical diagnostics and qualifications remain separate from the selected decoder. The publication map binds every payload; the additive custody receipt records actual Git creates/reuse and complete remote readbacks without a self-reference cycle.
