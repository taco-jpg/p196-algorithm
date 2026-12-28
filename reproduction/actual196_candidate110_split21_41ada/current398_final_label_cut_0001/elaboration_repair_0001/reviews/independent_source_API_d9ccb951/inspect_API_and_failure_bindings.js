return function bindFinalCut5067AcceptedAPI(input,H) {
"use strict";
const {dfaRaw,dfaPin,mapping,mappingPin,request,delta,deltaPin,oldRaw,newRaw}=input,checks=[];
function eq(id,a,e){checks.push({id,status:JSON.stringify(a)===JSON.stringify(e)?"PASS":"FAIL",actual:a,expected:e});}
const expectedDefinition="def accepts {N : Nat} (M : DFA N) (w : Word) : Prop :=\n  M.final (M.run M.start w.pairs) w.center = true";
eq("accepted-DFA-pin",dfaPin,{bytes:2727,sha256:"ac7c5cc82fdbcafb2229ca7408b187da16cb261debe3ef1c2d22ccd4e4c3c202",git_blob:"a5c788f968bbc0d3b77ac908a7276a69bf0a0727"});
eq("exact-accepts-definition-present",dfaRaw.includes(expectedDefinition+"\n"),true);
eq("accepted-final-is-Bool",dfaRaw.includes("  final : Fin N → Option Nat → Bool\n"),true);
eq("accepted-run-foldl-interface",dfaRaw.includes("def run {N : Nat} (M : DFA N) (a : Fin N) (xs : List Nat) : Fin N :=\n  xs.foldl M.step a\n"),true);
eq("mapping-accepted-source",mapping.accepted_definition.source,dfaPin);
eq("mapping-exact-definition",mapping.accepted_definition.exact_text,expectedDefinition);
eq("mapping-exact-repair-expression",mapping.repair_expression,delta.operations[0].insert);
eq("mapping-record-pin",mappingPin,{bytes:request.failure_mapping.bytes,sha256:request.failure_mapping.sha256,git_blob:request.failure_mapping.git_blob});
eq("mapping-prior-source",mapping.prior_source,request.previous_source);
eq("mapping-current-source",mapping.current_proposed_source,request.source);
eq("mapping-exact-delta",mapping.exact_delta,deltaPin);
eq("mapping-Root-accepted-failure-custody",mapping.custody.commit,request.actual_failure_parent.commit);
eq("mapping-custody-tree",mapping.custody.tree,request.actual_failure_parent.tree);
eq("mapping-custody-manifest",mapping.custody.manifest,request.actual_failure_parent.manifest);
eq("mapping-compiler-log-reference",mapping.compiler_log,request.actual_failure_parent.compiler_log);
eq("mapping-compiler-receipt-reference",mapping.compiler_receipt,request.actual_failure_parent.compiler_receipt);
eq("mapping-old-operations",mapping.actual.operations_parent,"fa51c02771817b26373c65522f65e295e42b4b80");
eq("mapping-five-errors",mapping.five_errors.length,5);
eq("mapping-distinct-indices",mapping.five_errors.map(x=>x.incoming_index).slice().sort((a,b)=>a-b),[0,1,2,3,4]);
for(const e of mapping.five_errors){
 const i=e.incoming_index;
 eq("error."+i+".diagnostic-proposition",e.diagnostic.includes("Decidable (M.accepts (incomingWord "+i+"))"),true);
 eq("error."+i+".same-repair-operation",e.repair_operation,0);
 eq("error."+i+".exact-old-source-site",oldRaw.split("\n")[e.old_line-1].trim(),e.unchanged_branch_text);
 eq("error."+i+".current-site-after-three-lines",newRaw.split("\n")[e.old_line+2].trim(),e.unchanged_branch_text);
}
eq("failed-compiler-not-accepted",mapping.compiler.returncode,1);
eq("old-official-helper-not-entered",mapping.previous_actual_calls.official_helper,0);
eq("old-scope-counts",[mapping.previous_original_requests,mapping.previous_decoder_invocations,mapping.previous_archive_requests],[1,1,0]);
eq("old-scope-permanently-closed",mapping.previous_original_and_decoder_permanently_closed,true);
eq("old-proof-object-rejected",mapping.prior_object_or_proof_accepted,false);
eq("repair-not-yet-compiled",mapping.source_repair_compiled,false);
eq("no-proof-finite-replay",mapping.proof_or_finite_certificate_replayed,false);
eq("two-rejected-endpoint-reports",mapping.printed_failed_axiom_reports.length,2);
eq("same-audited-endpoint-identities",mapping.printed_failed_axiom_reports.map(x=>x.endpoint),request.endpoints.map(x=>x.name));
for(const a of mapping.printed_failed_axiom_reports){eq(a.endpoint+".sorryAx-rejected",a.accepted,false);eq(a.endpoint+".contamination-preserved",a.axioms.includes("sorryAx"),true);}
const failed=checks.filter(x=>x.status!=="PASS");
return {schema:"p196.independent.final_cut5067.accepted_API_and_failure_mapping_checks.v1",status:failed.length?"FAIL_CURRENT_API_BINDING":"PASS_CURRENT_API_BINDING",passed:checks.length-failed.length,failed:failed.length,checks,actual_failure_evidence_scope:"Saved author mapping bound to already adopted Root failure custody; no original log or proof replay.",subject_calls:0,provider_calls:0};
};