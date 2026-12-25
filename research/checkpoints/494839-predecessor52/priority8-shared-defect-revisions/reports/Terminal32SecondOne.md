# Original32 second coefficient one

Status: independent source/API/math review passed; compilation, official replay 和 endpoint audit remain pending.

The sole endpoint in `P196.W20ScalarT240.Terminal32SecondOne` proves that the actual second coefficient of row32 is1 from original caps, independently at offsets0,80,160. The SAME moving28 edge bounds the actual second29 coefficient by17. The alternative actual second32=10 forces actual second31=15, then actual second30=18, then actual second29=18, giving a contradiction.

All five projected edges use the original rows 和 their actual inward carry at the corresponding depth. Only accepted foundation modules are imported. No added predecessor, width or carry premise is introduced; no whole-construction conclusion is claimed.

Exact source: Git blob `1cb96ead6c1494eaa0a38fbbc68d50fd934d3b3b`, SHA256 `c93d46955daad260b92c0ccaeaece273387ace5886304e42ea24eba12202029c`, 10423 bytes. Independent review: Git blob `cfc3b45f7551740dfadfb913fd0c574878375527`. The complete excluded source 和 mathematical argument are retained in the checkpoint packet.

## Exact proof-only source revision

Current canonical source: `6f4767a64bff2bc498076fad59f159eb7eabfd67`, SHA256 `cb64507b44f52ec102d915b327a5e24d9493a0eec56430eb0d4fc6e7e5d8d7d7`. The original reviewed source `1cb96ead6c1494eaa0a38fbbc68d50fd934d3b3b` remains preserved. Revision map `bcbaa13d799826430aa2e69684ec1d182d04ddff` and independent delta review `826a88d9f48a171cec1c82ad737594f53bec0a37` bind the targeted alias, unsupported-tactic and nested-take repairs. All mathematical statements, imports and options are unchanged. Actual compilation, official replay and endpoint audits remain pending.
