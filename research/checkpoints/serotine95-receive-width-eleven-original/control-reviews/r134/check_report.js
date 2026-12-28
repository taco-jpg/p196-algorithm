function checkWidthElevenReceiverReport(P,I,B,C,K,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),test=(name,f)=>{try{rows.push({name,pass:!!f()});}catch(e){rows.push({name,pass:false,error:String(e)});}},contract=JSON.parse(B.ordinary_files.bound_contract.body);
 test("current receiver control schema and PASS",()=>P.schema===contract.report_schema&&P.status==="PASS");
 test("all required report fields",()=>contract.required_report_fields.every(k=>Object.hasOwn(P,k)));
 test("actual source core current binding",()=>P.source_commit===I.source_commit&&P.reviewed_commit===I.source_commit&&contract.reviewed_source_commit===I.source_commit);
 test("independent reviewer and source author",()=>P.reviewer==="R134 /root/verification_access"&&P.author===contract.author&&P.reviewer!==P.author&&JSON.parse(B.ordinary_files.root_report.body).reviewer!==P.reviewer);
 test("177 source plus28 binding only",()=>P.current_source_checks===C.checks_passed&&C.checks_passed===177&&P.current_binding_checks===K.checks_passed&&K.checks_passed===28&&P.checks_passed===C.checks_passed+K.checks_passed&&P.checks_failed===C.checks_failed+K.checks_failed&&P.checks_failed===0);
 test("both whole current programs exact",()=>P.receiver_sha256===contract.receiver_pin.sha256&&P.validator_sha256===contract.validator_pin.sha256&&eq(P.receiver_pin,contract.receiver_pin)&&eq(P.validator_pin,contract.validator_pin));
 test("whole plan and workflow exact",()=>P.workflow_sha256===contract.workflow_pin.sha256&&P.prepared_plan_sha256===contract.prepared_plan_pin.sha256&&eq(P.workflow_pin,contract.workflow_pin)&&eq(P.prepared_plan_pin,contract.prepared_plan_pin));
 test("exact one provider two endpoints ten members",()=>P.selected_scope.providers===1&&P.selected_scope.groups===1&&P.selected_scope.full_endpoints===2&&P.selected_scope.selected_members===10&&P.selected_scope.historical_provider_count===117);
 test("original accepted object exact",()=>P.selected_object.bytes===312672&&P.selected_object.sha256==="771fa29c16dbff06974a5db14838dd2ff5a6df5ada0561be7057db7cb8006aea"&&P.selected_provider_native_status==="PREVIOUSLY_ACCEPTED");
 test("fourteen retained findings and original receipt reconstructions",()=>P.findings_count===14&&P.findings.length===14&&eq(P.receipt_reconstructions,C.receipt_reconstructions));
 test("actual current contract and author final pins",()=>P.bound_contract.commit===B.bound_meta.sha&&P.bound_contract.git_blob===B.ordinary_files.bound_contract.pin.git_blob&&P.author_final.commit===B.author_final_meta.sha);
 test("Root report complete pin and current parent",()=>P.root_current_control.commit===B.root_report_meta.sha&&P.root_current_control.git_blob===B.ordinary_files.root_report.pin.git_blob&&P.review_parent===B.root_final_meta.sha);
 test("sibling documentary ancestry preserved explicitly",()=>P.lineage_qualification===B.lineage_qualification&&P.author_final.sole_parent===B.bound_meta.sha);
 test("author checks separate no new proof credit",()=>P.author_checks_attributed.source===331&&P.author_checks_attributed.documentary===49&&P.author_checks_attributed.independent_credit===0&&P.author_checks_attributed.reexecuted_by_reviewer===false);
 test("whole binding input pin exact",()=>eq(P.binding_input_pin,H(JSON.stringify(B,null,2)+"\n")));
 test("prior R134 authorship and current native117_retry disclosed",()=>P.authorship_disclosure.includes("R134 authored")&&P.authorship_disclosure.includes("Native117_retry authored"));
 test("original access remains Root-owned and unrequested",()=>P.original_archive_latch==="UNREQUESTED0_ROOT_OWNED"&&P.original_terminal_latch==="CLOSED_SPENT1"&&P.saved_parser_latch==="CLOSED_SPENT1"&&P.activation_authority==="Root95");
 test("no current receiving native or ref action",()=>P.receiver_executed===false&&P.current_original_bundle_acquired===false&&P.actual_carrier_commit===null&&P.actual_descriptor_commit===null&&P.workflow_active===false&&Object.values(P.operations).every(x=>x===0));
 return{schema:"p196-r134-width-eleven-receiver-report-contract-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows};
}
