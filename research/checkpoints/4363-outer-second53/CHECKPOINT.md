# Outer second at53/133/213 — original-cap certificate

Status: LEAN-VERIFIED and published on main at94b921834d08a668fdba67f352c8781d37457b70. Original mathematical and separate successful publication receipts are preserved; the mainc326b932 reconciliation below is historical.

The exact source is staged in lean/P196/W20ScalarT240/OuterSecond53Finite.lean and OuterSecond53.lean. The actual endpoint caps_second_domain keeps original capsB width rows=true, width>=2, and independently indexed k:Fin3. Every omitted-suffix carry is computed from the same actual source row. The four observed lengths are2,2,2,2,1, including an empty omitted suffix when width=2.

The finite bound covers y:Fin19 and four independent carries:Fin2. Diagnostic counts19,19,20,16,2 with148transition attempts per offset; exactly{10,14} survive. Reproduction: invoke inspectOuterSecond53 from inspect-prefix.js with source-leftRows.json. The saved diagnostic need not be repeated.

trace_domain_four_edges retains c2=0 and (y,c0)=(10,0) or(14,1). two_relaxed_witnesses checks both branches for every binary c1,c3. The initially proposed c1=c2=c3=0 strengthening was rejected before compilation; its actual source and counterexample explanation remain in rejected-fullcarry.lean.txt and REJECTED_INLET_UNIQUENESS.md. Representative merged-path witnesses must not be treated as forced carries.

The adjacent57 source authored at5e10d26d126e7c19fb3a3a5d639d77859c4428a0 keeps the original capsB and four actual edges at57/137/217. Its independent source review is ad0c3930c749ee333cf558ce1a8a5deae7333bd8/research/checkpoints/4363-reviews/OuterSecond57-5e10d26d.json. Both windows share the unchanged canonical gate,3modules and9endpoints; no cap or solver verdict is inferred.

Accepted prerequisite main40851a9c3ef23e775739a109646ff48a26d58b90 includes Outer49 and Outer51. Resource limits remain8GiB/1200s per module. The current receipt belongs in reports/research/W20ScalarT240OuterSecondDomains/verification.json. Generation3 construction remains unchanged withFourth1240 only; the new restrictions are not active solver clauses.

The actual caps_second_trace endpoint exposes the joint same-row relation: inward carry at55 is0; the pair(second53,inward53) is(10,0) or(14,1); prefixes55 and56 are[7,6] and[14,12]. It leaves inward54 and inward56 unrestricted. The original domain theorem is a direct projection of this stronger actual statement. Frozen-model applicability was checked without propagation: all these unary domains already occur in the saved original root, so this is unconditional proof provenance, not new unary pruning.

The isolated workflow explicitly bounds each serial new-module build with timeout1200 and8GiB before the unchanged canonical verifier. Fresh replay and endpoint checks remain required; resource policy is not weakened.

The unchanged full verification command is additionally bounded to1200seconds total after those prebuilds, a conservative cap that also bounds every official replay without editing the verifier. This total bound is stricter than the per-module policy, not an acceptance shortcut.

Actual first gate89a0/run51576352459/job159407205186 failed in two_relaxed_witnesses: case-splitting Fin3 left the proof variable hk in the expected type for decide+kernel. The other finite declarations printed permitted axioms, but the module failed and no new theorem is accepted. Exact11.08s/574148KiB build and full log are retained in failures/. The repair reverts all k,a,b before the same closed kernel decision. No mathematical statement, bound, input or policy changes.

Actual second gate11fb/run51576949560/job159409200117 compiled both53modules successfully(10.06s/574168KiB and1.23s/458180KiB), then failed in57's hyb extraction: simp unfolded the nested getD representation before using hrow. No official replay ran, so no new full acceptance is inferred. Repair replaces that one simp with congrArg(fun q:List Nat=>q.getD1 0)hrow. All statements and physical assumptions remain unchanged. Full failed log and the original57source remain preserved by this commit's parent.

Source6a38/run51577645546/job159411539256 passed3fresh official kernel replays and9endpoint audits. The remaining failure was exactly5 unresolved literal paths in the duplicate workflow preview. That preview is now a redirect to the real executable workflow, with full old bytes retained at6a38. Original artifact17762999631 and436319byte accepted-object archive are bound and preserved before the repair gate. The repair must reuse all3 accepted keys with0fresh repeats, while retaining separate original and integration receipts.

Publication recovery8b53201f/run51579569667/job159417973110 passed every step. Receipt commit98c2dca674c1df7e57efb8b83bea8198954536ff preserves the original6a mathematical receipt and accepted-object archive, plus the separate integration receipt: exactly3accepted keys reused,0fresh repeated replays,9audits. Independent recovery review58069c0088b617379e93d644d77f508ffc1a0131 found no source-level blocker. The reconciliation changes no Lean source, toolchain, verifier or policy, retains all newly published Fifth and metadata work on mainc326b932, and reruns the current14catalog/reference/checkpoint/preservation gates.

Current publication status: the original53/57 package was published at main94b921834d08a668fdba67f352c8781d37457b70, with exact readback. The original6a38 receipt, later98c2dca recovery receipt and earlier failed attempts above remain unchanged historical evidence. The reconciliation described above has completed.
