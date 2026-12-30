// Read-only identities and declared API scope; no Lean or table/orbit evaluation.
const checks=[];const need=(name,p)=>checks.push({name,pass:p===true});
const api=JSON.parse(F["api/coverage_api.json"]),rows=JSON.parse(F["reference/selected_source_object_rows.json"]);
for(const [m,r] of Object.entries(rows)){const p=H.pin(F["sources/"+m.replaceAll(".","/")+".lean.txt"]);for(const k of ["bytes","sha256","git_blob"])need(m+" "+k,p[k]===r.source[k]);}
const S=F["sources/P196/Direct196Overflow/ForwardPrefix.lean.txt"],G=F["sources/P196/Agent124ForwardInvariant/Agent124Forward.lean.txt"],C=F["sources/P196/Agent124ForwardInvariant/A124W3Final.lean.txt"];
need("eleven exact coverage sources",Object.keys(rows).length===11);
need("complete late type",S.includes(api.primary.complete_type_verbatim+" := by"));
need("late namespace",S.includes("namespace "+api.primary.namespace));
need("late open context",S.includes(api.primary.source_open_context));
need("explicit time guard",api.primary.complete_type_verbatim.includes("(ht : 100 ≤ t)"));
need("width in conclusion",api.primary.complete_type_verbatim.includes("3 ≤ L ∧"));
need("no palindrome/carry premise",!/(Palindrome|carry)/.test(api.primary.complete_type_verbatim));
need("exact Mem definition",G.includes(api.membership.definition));
for(const x of api.existing_proof_chain)need(x.qualified_name,(x.source.git_blob===api.membership.source.git_blob?G:C).includes(x.complete_type_verbatim));
need("equation-style type boundary",api.existing_proof_chain[0].complete_type_verbatim.endsWith("∀ s, Mem t (wordPrefix (iterPairs q L s).2 k)"));
need("concrete closure and init consumed",S.includes("invariant (by decide) (by decide) Agent124.FwdW3.closed")&&S.includes("Agent124.FwdW3.init s"));
need("same actual representation transfer",S.includes("canonical_unique hcan' he")&&S.includes("hcolumns"));
for(const x of api.different_all_time_claims)need(x.qualified_name,(x.source.git_blob===api.primary.source.git_blob?S:C).includes(x.complete_type_verbatim));
const L=F["sources/P196/Foundations/LychrelDigitSums.lean.txt"];
need("finite check predicate",L.includes("theorem finite_check_196 : noPalindromeFor 101 196 = true := by"));
need("exact early palindrome type",L.includes("theorem no_palindrome_through_100 :\n    ∀ k : Nat, k ≤ 100 → ¬ Palindrome (orbit 196 k) := by"));
need("generic early case requires palindrome",G.includes("no_palindrome_through_100 T hT hP.1"));
need("overflow early case requires palindrome",S.includes("no_palindrome_through_100 (t + 1) ht hpal"));
const E=F["early_sources/retained_all_time1213.lean.txt"].replaceAll(" ","");
need("other finite scope is12133/121312",E.includes("[12,13,3]")&&E.includes("[12,13,12]"));
const Q=JSON.parse(F["reference/original_static_lookup.json"]);
need("original exact eight heads",JSON.stringify(Q.queries.map(x=>x.head))===JSON.stringify([[11,14,2],[11,14,11],[5,17,0],[5,17,5],[2,18,10],[2,18,12],[1,9,5],[1,9,6]]));
need("copy of eight absent results",Q.queries.every(x=>x.present===false));
for(const x of Q.source_identities){const p=rows[x.module].source;need(x.module+" lookup identity",p.git_blob===x.pin.blob&&p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256);}
const P=JSON.parse(F["provenance/provenance.json"]);
need("26 inherited records",P.providers.length===26);need("105 original metadata checks",P.checks.passed===105&&P.checks.failed===0);
need("raw report gap preserved",P.status==="EXACT_INHERITED_ACCEPTANCE_BINDINGS_LOCATED_RAW_RECEIPT_BODIES_NOT_OBTAINED");
need("404 remains unresolved",P.original_ancestor_lookup.body_obtained===false&&P.original_ancestor_lookup.retry===false);
const R=JSON.parse(F["early_review.json"]);
need("bounded early conclusion",R.status==="NO_REUSABLE_GENERIC_EARLY_EIGHT_KEY_EXCLUSION_LOCATED_IN_BOUNDED_INPUTS");
for(const r of R.search_records){const b=F[r.original_response_file],j=JSON.parse(JSON.parse(b).structuredContent.content);need(r.query+" response pin",H.pin(b).git_blob===r.original_response_pin.git_blob);need(r.query+" result identities",r.total_count===j.total_count&&JSON.stringify(r.items.map(x=>[x.path,x.git_blob]))===JSON.stringify(j.items.map(x=>[x.path,x.sha])));}
need("original extraction report retained",H.pin(F["api/coverage_api.original.json"]).git_blob==="2fd7470293aa0cfb056d541b319562d825f78b3a");
need("extraction-only correction disclosed",api.reporting_correction.kind==="TYPE_EXTRACTION_ONLY");
const failed=checks.filter(x=>!x.pass).length;
return {schema:"p196.fwdw3-read-only-recovery-checks.v1",status:failed?"FINDING":"PASS_SOURCE_IDENTITY_AND_DECLARED_SCOPE",passed:checks.length-failed,failed,checks,
qualifications:["Text/identity checks only; no new Lean proof or original native-action verification.","Static lookup report copied without reevaluation.","Raw historical Gate12/history-ledger bodies remain unavailable."],native_actions:0,object_reads:0,table_recomputation:0,orbit_recomputation:0,coverage_reproof:0,ref_mutations:0};