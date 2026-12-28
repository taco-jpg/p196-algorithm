# Fresh source-only parser for the 61ca project-edge retry

The current immutable native source is `61ca8711436764f3a547111ef92cff96b2f1cb18`, with actual binding `fc7520b66fffce29644920ddec2b8cba62df9e42`. This packet selects one module, four endpoints and three native stages over 124 retained providers. It does not increase the retained pool.

`PARSER_ADAPTATION.json` preserves the exact two reversible wrapper frames and two static-field changes. The entire generic parser and validation logic are literal. `reproduce.mjs` evaluates only synthetic inputs; all 77 synthetic checks pass. The separately supplied actual run/job/attempt/head, frozen scope and saved-original Git origin remain pending. Root owns the external one-shot latch.

The old run 52263498556 and its original/parser channels are closed. No original, archive, opaque body or native process was read or executed here. A full old parser can be reconstructed by inverting the two frames and checked against its pinned hash; the old static JSON is similarly recovered by inverting the two fields. Historical source controls are not activation authority for this repair.
