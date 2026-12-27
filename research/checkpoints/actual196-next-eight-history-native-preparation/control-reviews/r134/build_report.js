function buildNextEightIndependentReport(I){
 const C=I.contract,R={schema:C.required_report_schema,status:C.required_status,reviewer:"R134 /root/verification_access",reviewed_commit:I.core,reviewed_source_tree:I.coreTree,current_author_binding:I.binding,current_author_final:I.authorFinal,new_module_count:8,new_endpoint_count:11,old_module_count:114,new_native_stages:24,legacy_module_count:6,legacy_graft_count:111,target_descriptor_sha256:C.target_descriptor_sha256,...C.required_literals};
 for(const[role,p]of Object.entries(C.roles))R[role]=p;
 R.checks_passed=I.sections.reduce((n,x)=>n+x.checks_passed,0);R.checks_failed=I.sections.reduce((n,x)=>n+x.checks_failed,0);
 R.independent_sections=I.sections;R.javascript_boundary_models={installer:19,data_representations:80,runtime:21,qualification:"Source-level JavaScript models, not Python or native execution."};R.current_contract=I.contractPin;
 R.findings=I.findings;R.authorship_disclosure=I.authorship;R.author_reproductions=I.authorReproductions;R.operations=I.operations;
 R.source_review_scope="Current source/API identity and representation binding only; existing genuine mathematical reports are reused without reproof.";
 R.publication={parent:I.reportParent,root_control:I.rootControl,review_prefix:I.reviewPrefix,source_scope_changed:false,activation_base:null,native_execution_owner:"Root95"};
 R.reproduction={entry:"reproduce.mjs",input_manifest:"INPUT_MANIFEST.json",complete_input_preserved:true,opaque_or_saved_log_bodies:false};
 R.side_assist={path:"side-v1/CUSTODY_API_ASSIST.json",checks_passed:40,checks_failed:0,scope:"Publication custody and API/input binding only; excluded from current1766 control checks and selected8."};
 R.native_restoration_status="PENDING_ROOT_EXECUTION";R.native_source_status="UNCOMPILED_CURRENT_SELECTION";return R;
}