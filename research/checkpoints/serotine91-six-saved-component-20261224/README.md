# Six-column lifts of the saved recurrent component

Status: complete computational certificate 和 Lean source; UNCOMPILED.

The saved five-column graph has one cyclic strongly connected component of31 vertices. This computational description concerns only the saved21010 expanded vertices; unexpanded boundaries remain unknown. This packet does not assert completeness of the broader graph.

For each of the31 literal five-words p, all19 words p++[s] were included.76 six-row sets were reused verbatim before restricting their successors to this region.513 missing restricted row sets were obtained solely by extending the saved exact fifth-row carry ports. No old four/five inverse query or orbit step was repeated. The resulting589-vertex relation has602 distinct edges and836 carry-port rows.

The complete lifted relation is acyclic. Heights computed from sinks are at most18; four vertices attain18. The Lean certificate is a balanced RankTree containing every589 literal word 和 its height. Its checked_rows theorem checks the entire executable prefixPredecessors result, filtered ONLY by successor.take5 membership in the explicit31-word region. It does not trust the supplied edge list. checked_initials covers every region word 和 sixth value0..18.

The generic accepted initial_backPath_length_le then bounds every path that stays in this region by18 edges. The no_positive_cycle endpoint uses accepted backPath_rank 和 equality of the initial/final lookup, obtaining n+r≤r 和 contradicting n>0. Both public mathematical endpoint audits expand the region 和 the restricted relation.

This strengthens the earlier accepted obstruction of two specified21-edge itineraries: every six-column path remaining in this entire saved cyclic component is bounded. It does NOT exclude paths leaving the component, any of the five focused roots, any ordinary orbit, or P196. Ordinary196 remains unresolved.

## Reproduction

Read computations/inputs.json, call liftComponent(five,cached_six,vertices), 和 compare computations/complete_lift.json. This performs only the declared513 missing restricted extensions. The saved result suffices for subsequent reviews; do not rerun original inverse searches. scc_inspect.mjs analyzes a supplied existing graph without new edges. Full immutable source locators 和 query accounting are in computations/provenance.json.

The source uses only previously accepted PrefixInverse 和 PrefixCertificate imports. No native stage has yet run. Source 和 audit are outside the verified main build. The numerical rank generator is untrusted; only successful Lean checking plus official same-object replay 和 full intended-type/axiom audits can establish the four exported endpoints.
