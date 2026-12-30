# Original16 bad-four source report

Status: PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED

The complete source excludes original16.take4=[17,2,14,10] 和 [17,11,5,1] under the original caps predicate with b0/80/160. It derives width>=6 from accepted WidthSix; no additional width, carry, or selected-history premise is introduced.

The SAME original15 edge forces predecessor [8,11,6,15] or [8,15,12,0]. The SAME original14 edge then bounds the required fourth output by<=13 or>=4, contradicting15 or0 respectively. The scalar proofs retain the coefficient9 crossings before applying the original output constraints.

The source has nine complete declarations: three exact accepted structural helpers, one exact earlier arithmetic helper, four new scalar lemmas, 和 one actual-cap endpoint. All complete bodies, public API calls, imports, scalar support identities, 和 nine packet siblings passed independent frontier_audit review.

Source: de4062c0766997a5247c4793bde3c159e047ff01
Independent review: 27bb7d90567e7c4aab67053a92176b1a0f989d8f
Review SHA256: eb2c082ce3b28e71f814dd38e0f248c580836267f444cfe6cfdf915322d8b46f

The original pending manifest 和 report are preserved as [history/pending-review/MANIFEST.json](../research/checkpoints/494839-predecessor82/phase16-bad-four-cells/history/pending-review/MANIFEST.json) 和 [history/pending-review/REPORT.source.md](../research/checkpoints/494839-predecessor82/phase16-bad-four-cells/history/pending-review/REPORT.source.md). Native compilation, kernel replay, 和 endpoint axiom audit remain pending. No whole A1 or global P196 conclusion is claimed.
