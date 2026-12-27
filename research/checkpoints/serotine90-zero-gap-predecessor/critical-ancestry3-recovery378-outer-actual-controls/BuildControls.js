function buildCriticalRecovery378OuterControls(input,U){
const checks=[],req=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
const identity=s=>U.rawIdentity(U.utf8Encode(s));
const unwrap=(x,label)=>{req(x&&typeof x.body==="string",label+" complete body");U.assertIdentity(identity(x.body),x.record,label);return x.body;};
const donor=unwrap(input.donor_verifier,"Donor outer verifier");
const donorTemplateRaw=unwrap(input.donor_template,"Donor outer template");
req(identity(donor).computed_git_blob==="cf8b6ad263f7a81d6b9e291d178c2c591dd3f9ba","Exact historical donor reader");
req(identity(donorTemplateRaw).computed_git_blob==="ab463e06ee15cc0f3c8127dbc1d4bc53d5f3b899","Exact historical donor template");
const expectedRoles=["host_source","host_spec","host_workflow","inactive_activation","component_source","component_scope","component_binding_template","foundation_authority","prior_failure_authority","prior_failure_root","prior_failure_peer","runtime_companion_authority"];
req(Object.keys(input.selected).sort().join("\n")===expectedRoles.slice().sort().join("\n"),"Exact twelve fixed selected roles");
const fixed={};for(const name of expectedRoles){const body=unwrap(input.selected[name],"Selected "+name);fixed[name]={record:identity(body),body};}
const pins=Object.fromEntries(expectedRoles.map(k=>[k,fixed[k].record]));
req(pins.host_source.computed_git_blob==="b41fb1d3885b58ea5642a230ca7b8829f599f9bd"&&pins.host_spec.computed_git_blob==="a94ba51e8fc3bcdce28e92d2d0fcb9ff0beb36e2","Final exact recovery runtime");
req(pins.host_workflow.computed_git_blob==="0b01c920f04a6a7a331dcb2f94f5bc560b80531b"&&pins.inactive_activation.computed_git_blob==="3599163c1e634247776a6717fc12ae8134dd07b0","Final exact workflow and inactive");
req(pins.component_source.computed_git_blob==="23171a2b62bc9615f18fd5247d7c6cab1a32bf49"&&pins.component_scope.computed_git_blob==="2954c40d8094ef00e4cf3baa2aaef87c3f2f3039"&&pins.component_binding_template.computed_git_blob==="0def1b6c561bbd86a81fb493fc534d6f5deb6f38","Exact repaired component selection");
const scope=JSON.parse(fixed.component_scope.body),spec=JSON.parse(fixed.host_spec.body),inactive=JSON.parse(fixed.inactive_activation.body);
req(spec.state==="ROOT_BOUND_FAILED378_PRIMARY_FOR_ANCESTRY3_RETRY"&&spec.parent.artifact.id===17982840804&&spec.parent.regular_files===107,"One future new378 primary");
req(spec.source_preflight_count===26&&spec.source_files.length===23,"Exact26 source gate");
req(JSON.stringify(scope.prior_native_costs)===JSON.stringify(spec.native_prior_debits),"Source prior costs agree");
req(scope.prior_native_costs.attempts===1&&scope.prior_native_costs.wall_seconds===154&&scope.prior_native_costs.cpu_seconds===141,"One charged prior154/141");
req(inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.base_commit===null&&inactive.root_host_review===null&&inactive.fresh_carrier_clearance===null,"No current activation supplied");
const start=donor.indexOf("const same=(a,b,m)=>"),end=donor.indexOf("\n\nconst SELECTED_BOUND=");
req(start>0&&end>start,"Complete literal utility block");
const helper=donor.slice(start,end);
const retainedStart=donor.indexOf("const runtimeAuthority=authored("),tailStart=donor.indexOf("\n\nconst e=I.execution;");
req(retainedStart>0&&tailStart>retainedStart,"Complete retained376 provenance block");
const retained=donor.slice(retainedStart,tailStart);
let tail=donor.slice(tailStart);
const changes=[];
function once(a,b,label){const at=tail.indexOf(a);req(at>=0&&tail.indexOf(a,at+a.length)<0,label+" unique");changes.push({label,before:a,after:b});tail=tail.slice(0,at)+b+tail.slice(at+a.length);}
once('const titles={checkout:"Checkout exact isolated sources",source:"Verify literal ancestry3 and genuine copy authority before any request",native:"Authenticate one runtime companion copy exact Foundation and run ancestry3",collect:"Preserve whole companion and complete or partial current originals",upload:"Upload whole runtime companion and current ancestry3 evidence"};',
'const titles={checkout:"Checkout exact isolated sources",source:"Verify exact ancestry retry and failed378 authority before any request",native:"Authenticate one failed378 primary and run the exact ancestry retry",collect:"Preserve whole current378 and complete or partial retry originals",upload:"Upload whole current378 primary and ancestry retry evidence"};',"Exact current workflow step names");
once('state:"ROOT_BOUND_ONE_SELECTED_RUNTIME_COMPANION_FOR_ANCESTRY3"','state:"ROOT_BOUND_FAILED378_PRIMARY_FOR_ANCESTRY3_RETRY"',"Recovery activation state");
once('const source=marker("ANCESTRY3_RUNTIME_COMPANION_SOURCE"),custody=marker("ANCESTRY3_RUNTIME_COMPANION_CUSTODY"),hostFailure=marker("ANCESTRY3_RUNTIME_COMPANION_HOST_FAILURE"),attemptMarker=marker("CRITICAL_ANCESTRY3_ATTEMPT");',
'const source=marker("ANCESTRY3_RECOVERY378_SOURCE"),custody=marker("ANCESTRY3_RECOVERY378_CUSTODY"),hostFailure=marker("ANCESTRY3_RECOVERY378_HOST_FAILURE"),attemptMarker=marker("CRITICAL_ANCESTRY3_ATTEMPT");',"Exact recovery source/custody/failure markers");
once('s.selected_files===22','s.selected_files===26',"Complete26 recovery source records");
once('"Exact18 supplied sources plus host/spec/workflow/current Root authority passed before intake"','"Exact23 supplied sources plus host/spec/workflow passed before intake"',"Source gate qualification");
once('primary.name==="critical-ancestry3-runtime-"+e.run_id+"-"+e.attempt','primary.name==="critical-ancestry3-recovery378-"+e.run_id+"-"+e.attempt',"Current primary artifact prefix");
once('primary.id!==p.artifact.id&&primary.id!==p.primary_artifact.id','primary.id!==p.artifact.id&&primary.id!==spec.retained_companion.artifact.id&&primary.id!==spec.retained_companion.primary_artifact.id',"Current output differs from all retained artifacts");
once('foundation_copy_receipt_record:b.foundation_copy_receipt_record};','foundation_copy_receipt_record:b.foundation_copy_receipt_record,current_native_prior_attempts:1};',"Current binding retains charged prior attempt");
once('"runtime_companion_authority_record","companion_manifest_record"','"runtime_companion_authority_record","current_recovery_authority_record","current_primary_binding_record","retained_companion_record","retained_companion_virtual","companion_manifest_record"',"Exact expanded copy receipt fields");
once('norm(p.manifest_record),"Copy retains exact parent selection identity"','norm(spec.retained_companion.manifest_record),"Copy retains exact original376 selection identity"',"Retained original selection provenance");
once('norm(p.primary_binding_record),"Copy retains exact parent complete binding identity"','norm(spec.retained_companion.primary_binding_record),"Copy retains exact original376 complete binding identity"',"Retained original376 binding provenance");
once('for(const k of ["other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","current_native_prior_attempts"])req(r[k]===0,"Exact copy-only zero "+k);',
'for(const k of ["other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests"])req(r[k]===0,"Exact copy-only zero "+k);\n req(r.current_native_prior_attempts===1&&r.retained_companion_virtual===true,"One genuine prior attempt and virtual retained companion");\n U.assertIdentity(norm(r.current_recovery_authority_record),norm(I.fixed.prior_failure_authority.record),"Copy joins exact Root failed378 recovery authority");\n U.assertIdentity(norm(r.current_primary_binding_record),norm(p.primary_binding_record),"Copy joins authenticated current378 complete binding");\n U.assertIdentity(norm(r.retained_companion_record),norm(spec.current_parent_producer.whole_companion_record),"Copy preserves closed96dc virtually");',"Separate old zero operations from one charged prior attempt");
once('same(attempt.prior_native_costs,scope.prior_native_costs,"Native attempt original zero prior debit");',
'same(attempt.prior_native_costs,scope.prior_native_costs,"Native attempt exact charged prior154/141");\n same(attempt.prior_native_history,scope.retry_history,"Native attempt complete genuine prior failure history");',"Attempt exact prior failure join");
once('same(acceptance.prior_native_costs,scope.prior_native_costs,"Acceptance retains prior0");',
'same(acceptance.prior_native_costs,scope.prior_native_costs,"Acceptance retains charged prior154/141");\n same(acceptance.prior_native_history,scope.retry_history,"Acceptance complete genuine prior failure history");',"Acceptance exact prior failure join");
once('c.whole_current_companion_verified===true&&c.exact_runtime_archive_verified===true','c.whole_current378_verified===true&&c.exact_runtime_archive_verified===true',"Complete current378 physical custody");
once('return {\n schema:"p196-critical-ancestry3-actual-host-boundary-review-v1",','const result = {\n schema:"p196-critical-ancestry3-recovery378-actual-host-boundary-review-v1",',"Versioned recovery result and final check accounting");
once('runtime_companion_authority_record:norm(I.runtime_companion_authority.record),parent_companion_artifact:p.artifact,parent_producer_primary_artifact:p.primary_artifact,',
'runtime_companion_authority_record:norm(I.runtime_companion_authority.record),recovery_authority_record:norm(I.fixed.prior_failure_authority.record),parent_current378_artifact:p.artifact,parent_companion_artifact:spec.retained_companion.artifact,parent_producer_primary_artifact:spec.retained_companion.primary_artifact,charged_prior_native_costs:scope.prior_native_costs,',"Recovery and retained provenance remain distinct in result");
once('complete_custody:completeCustody,whole_current_companion_verified:c?c.whole_current_companion_verified:false,',
'complete_custody:completeCustody,whole_current378_verified:c?c.whole_current378_verified:false,retained_companion_virtual:true,',"Current physical carrier result");
once('native_full_originals_require_separate_verifier:"66bcbd42ae96d944edc79f02e3f726e00729099d",',
'native_full_originals_require_separate_verifier:"dcdcfc102917176e3b22eea17efac0a24e820350",',"Exact revised native actual verifier");
once('qualification:"This reader authenticates genuine outer provenance and interfaces only. A failed or incomplete batch receives no full admission. Runtime-companion custody grants one existing Foundation copy, not new mathematical credit. Complete67 native verification and independent admission remain separate. No missing original body is synthesized."',
'qualification:"This reader authenticates genuine current378 recovery provenance and interfaces only. A failed or incomplete batch receives no full admission. The new physical primary retains the closed old companion virtually. Only one accepted Foundation pair is copied. Prior154/141 are charged positive ceilings, not new measurements. Complete67 native verification and independent admission remain separate. No missing original body is synthesized."',"Precise recovery qualification");
req(tail.endsWith("};\n}\n")||tail.endsWith("};\n}"),"Exact donor return boundary");
tail=tail.replace(/\};\n\}\n?$/,"};\nresult.check_count=checks.length;\nreturn result;\n}\n");
const prefix=input.prefix_body;
req(typeof prefix==="string"&&prefix.includes("/* RECOVERY378_EXACT_AUTHORITY */"),"Complete authored recovery authority prefix");
const source='function verifyCriticalAncestry3Recovery378ActualHostBoundary(I,U){\nconst checks=[];const req=(v,m)=>{if(!v)throw Error("Critical ancestry3 recovery378 host: "+m);checks.push(m);};\nreq(I&&I.schema==="p196-critical-ancestry3-recovery378-actual-host-input-v1","Exact recovery378 actual host input schema");\nconst FIXED='+JSON.stringify(pins)+';\n'+helper+'\n'+prefix+'\n{\nconst p=spec.retained_companion;\n'+retained+'\n}\n'+tail;
const f=Function(source+";return verifyCriticalAncestry3Recovery378ActualHostBoundary;");
req(typeof f()==="function","Revised reader parses without invocation");
const template=JSON.parse(donorTemplateRaw);
template.schema="p196-critical-ancestry3-recovery378-actual-host-input-v1";
template.status="SOURCE_ONLY_EXACT_FAILED378_AUTHORITY_FIXED_CURRENT_EXECUTION_NULL";
template.fixed=fixed;
for(const k of ["host_source","host_spec","host_workflow","inactive_activation","runtime_companion_authority"])template[k]=fixed[k];
template.source_verifier=identity(source);template.source_entry="verifyCriticalAncestry3Recovery378ActualHostBoundary(input,U)";
template.qualification={current_fields:template.qualification.current_fields,native_scope:{modules:3,endpoints:6,arguments:27,stages:9,success_native_originals:67,separate_host_originals:2},fixed_full_statement_audit_interfaces_unchanged:true,selected_repaired_sources_unattempted:true,physical_current_carrier:spec.parent.artifact,closed_retained_companion:spec.retained_companion.artifact,closed_retained_companion_virtual_only:true,charged_prior:scope.prior_native_costs,charged_integers_are_measurements:false,native_verifier:input.native_verifier.record,native_template:input.native_template.record,native_entry:"verifyCriticalAncestry3Recovery378Actual(input,U)",binding_decoder:input.binding_decoder.record,generic_decoder:input.generic_decoder.record,actual_verifier_invocations:0,decoder_invocations:0,synthetic_fixtures:0,provider_requests:0,native_actions:0,current_execution_observed:false,parent_archive_payloads_held:false,observation_rule:"No absent raw body is reconstructed. Complete output bindings and binary payloads remain artifact-only unless separately supplied."};
req(template.qualification.current_fields.every(k=>template[k]===null),"All current observations remain NULL");
unwrap(input.native_verifier,"Native verifier");unwrap(input.native_template,"Native template");unwrap(input.binding_decoder,"Separate decoder");unwrap(input.generic_decoder,"Generic decoder");
req(input.native_verifier.record.computed_git_blob==="dcdcfc102917176e3b22eea17efac0a24e820350"&&input.native_template.record.computed_git_blob==="bab8c5782820ea039b83d0f27a0df644ca271116","Exact revised native controls");
req(input.binding_decoder.record.computed_git_blob==="065a09909b05da35a0b5f8e36ac347858bde07e8"&&input.generic_decoder.record.computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1","Both decoders reused literally without invocation");
const templateRaw=JSON.stringify(template,null,2)+"\n";
const pairs=[{label:"outer actual reader",before:{body:donor,record:identity(donor)},after:{body:source,record:identity(source)}},{label:"outer actual input template",before:{body:donorTemplateRaw,record:identity(donorTemplateRaw)},after:{body:templateRaw,record:identity(templateRaw)}}];
return {schema:"p196-critical-recovery378-outer-controls-construction-v1",status:"PASS_SOURCE_ONLY_ACTUAL_UNINVOKED",checks,check_count:checks.length,source,template:templateRaw,pairs,tail_changes:changes,retained_provenance_block:{body:retained,record:identity(retained)},native_invocations:0,actual_verifier_invocations:0,decoder_invocations:0,provider_requests:0};
}
