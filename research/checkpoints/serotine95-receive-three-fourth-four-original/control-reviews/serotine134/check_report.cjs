"use strict";

function checkReport(I,K,Q,H){
 const c=[],ck=(name,pass)=>c.push({name,pass:!!pass}),canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const R=Object.fromEntries(I.references.map(x=>[x.alias,x])),B=JSON.parse(R["bound-contract"].text),C=JSON.parse(R["core:"+I.expected.case_path].text);
 for(const name of B.required_report_fields)ck("required:"+name,Object.prototype.hasOwnProperty.call(Q,name));
 ck("current-schema",Q.schema===B.report_schema&&Q.status==="PASS");
 ck("actual-core",Q.source_commit===B.reviewed_source_commit&&Q.source_commit===I.identity.core&&Q.source_tree===I.identity.tree);
 ck("current-binding",Q.binding_commit===I.identity.binding&&Q.binding_tree===I.identity.binding_tree);
 ck("actual-author-parent",Q.author_final===I.identity.author_final&&Q.publication_parent===I.identity.author_final);
 ck("distinct-non-author",Q.reviewer===I.identity.reviewer&&Q.reviewer!==I.identity.author&&Q.source_author===I.identity.author&&Q.independent_review===true);
 ck("source-check-result",Q.checks_passed===K.checks_passed&&Q.checks_passed>0&&Q.checks_failed===K.checks_failed&&Q.checks_failed===0&&K.checks.every(x=>x.pass));
 for(const[k,f]of[["receiver","receive_originals.py"],["validator","validate_originals.py"],["workflow","workflow_candidate.yml.txt"],["prepared_plan","RECEIVE_PLAN.json"]])ck("exact-reviewed:"+k,Q[k+"_sha256"]===H(R["core:"+f].text).sha256&&eq(Q.program_pins[k],H(R["core:"+f].text)));
 ck("stage-pin",eq(Q.program_pins.stage,H(R["core:NativeGate.stage.py.txt"].text)));
 ck("scope",eq(Q.scope,I.expected.counts));
 ck("archive-unspent",eq(Q.archive_latch,C.archive_latch)&&Q.archive_latch.state==="UNREQUESTED0"&&Q.archive_latch.requests===0);
 ck("current-original",eq(Q.original,C.original)&&eq(Q.original_external_accounting,C.original_parser_entry_accounting));
 ck("complete-maps",eq(Q.full_type_inventory,K.derived.full_type_maps)&&Object.values(Q.full_type_inventory).reduce((n,m)=>n+m.endpoints.length,0)===7);
 ck("actual-origin-strings",eq(Q.source_audit_origins,K.derived.source_audit_origins)&&Q.source_audit_origins.every(x=>["source","audit"].every(k=>/^[0-9a-f]{40}$/.test(x[k].commit)&&x[k].path.startsWith("research/checkpoints/"))));
 ck("nine-receipts",eq(Q.serialized_stage_pins,K.derived.serialized_stage_pins)&&Q.serialized_stage_pins.length===9);
 ck("24-selected-members",eq(Q.selected_member_paths,K.derived.selected_members)&&Q.selected_member_paths.length===24);
 ck("bounded-cap",eq(Q.limits,C.limits)&&Q.derived_caps.selected_cap===9045662);
 ck("six-freeze-fields",eq(Q.allowed_activation_fields,I.expected.allowed_activation_fields));
 ck("findings-complete",Q.findings.length===18&&Q.findings.every(x=>x.status==="PASS"&&x.finding.length>50));
 ck("input-manifest",Q.input_manifest.complete_references===I.references.length&&Q.input_manifest.reference_bytes===I.references.reduce((n,r)=>n+r.pin.bytes,0)&&eq(Q.input_manifest.references,I.references.map(({alias,url,pin})=>({alias,url,pin}))));
 ck("author-baseline-separate",Q.attribution.current_author.executed_by_this_review===false&&Q.attribution.historical_baseline_controls.executed_by_this_review===false&&Q.attribution.saved_native_result.replayed===false);
 ck("no-current-root-copy",Q.attribution.root_current_control==="Not used or copied.");
 ck("all-review-operations-zero",eq(Q.operations,I.operations)&&Object.values(Q.operations).every(x=>x===0));
 ck("observer-correction-disclosed",Q.observer_corrections.length===1&&Q.observer_corrections[0].candidate_changed===false&&Q.observer_corrections[0].initial.checks_failed===9);
 return {schema:"p196-serotine134-three-fourth-four-report-contract-checks-v1",checks_passed:c.filter(x=>x.pass).length,checks_failed:c.filter(x=>!x.pass).length,checks:c};
}

module.exports={checkReport};
