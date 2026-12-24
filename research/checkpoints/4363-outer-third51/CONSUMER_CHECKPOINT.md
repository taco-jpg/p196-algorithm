# Actual original-cap outer third coefficient at phases51,131,211

Status: complete Lean consumer source, compilation/replay pending the root-owned combined gate. No compiler, solver, graph enumeration or propagation was started by this lane.

Endpoint: W20ScalarT240.OuterThird51.caps_outer_third_ne_nine.
For every width>=3, original capsB width rows=true, and k:Fin3, the actual coefficient at original column2 of row51+80*k is not9. This is the outer prefix coefficient; it is not the inner thirdDigit at width-3.

The source imports the exact finite contract no_third_nine_five_edges from1c163053f3a759d09aeb169ad8045d210017c242, blob a1e567167c1f6d7446dff11facbd22617e4d7256. Root reports this dependency passed run51563529008/job159364348489:1 build,1 fresh official replay,1 audit, errors[], only propext/Quot.sound. Receipt branch head6264acc497222d2b86e847ddc266c1434bc87a42; accepted key2ef4ae6594c87311097b20f877494910ea500bb3098f4c4d31376e40e3e95b66. No dependency reproof or replay was performed here.

## Actual physical implication

The original head-domain theorem gives head6 at51+80*k. Original edge bounds and width>=3 turn the assumed outer third9 into the exact observed prefix[6,y,9], with y<=18. Existing edge_partial_prefix then supplies five actual edges, at51+80*k through55+80*k. Observed prefix lengths are3,3,2,2,2,2. Every inward carry is explicitly the original normalizer exit of the omitted reversed suffix; none is detached or chosen freely. Width3, including an empty omitted suffix at the first two edges, is covered by the existing prefix theorem.

Each target's head membership follows from caps_head_domain at the actual row, with getElem?_take_of_lt preserving the head. Fin3 bounds keep every used row through56+80*k below240. Only the fixed port clock is simplified; unknown rows are never identified80 or12 steps apart.

The proof uses no saved root mask, DFS assignment, computational GAC closure, or narrowed search premise. It targets the gap in issue481/8029230318 requested by owner494839 for the separate phase50 third5 implication.

## Dependencies and verification boundary

Read from accepted source ref fb4abfdf:
- PrefixPhysical.lean blob41f7049ca508e1a9258edc9f54837b3814585bd3.
- HeadDomains.lean blob4ff24bf0716b9f395b5ba8ef16223f320932193e.
- OuterHead.lean blob77b486505348da592d8383aae5a6f94d5a94be3a.
- Spec.lean blobde7351243e4138128234e625253cd72c0a45e6e8.

The sole remaining source obligation is the coordinated compiler/kernel acceptance of this consumer. The exact Fifth gate is independent and unchanged. No new unconditional result is claimed until that acceptance; no cap witness or P196 verdict is supplied.
