
const I=typeof input==="string"?JSON.parse(input):input;
const {H,U}=new Function(I.prelude+"return {H,U};")(),R=I.raws;
const template=JSON.parse(R.template),foundation=JSON.parse(R.foundation_authority);
const author=JSON.parse(R.author_report),peer=JSON.parse(R.report),oldMeta=JSON.parse(R.metadata),history=JSON.parse(R.history);
const module="P196.Direct196Nongrowth.SevenFourNextOlderProfiles",endpoint="four_nongrowing_nine_ten_eleven_profiles";
const sig=U.signature(R.source,endpoint),aud=U.signature(R.audit,"example","example");
const sourcePath="work/P196/Direct196Nongrowth/SevenFourNextOlderProfiles.lean";
const auditPath="audits/SevenFourNextOlderProfiles/ImportedAudit.lean";
const literalExample=R.audit.slice(aud.start,R.audit.indexOf("#print axioms",aud.start)).trimEnd()+"\n";
const publics=[{name:endpoint,fully_qualified_name:module+"."+endpoint,argument_count:sig.names.length,arguments:sig.names,
 argument_groups:sig.groups.map(g=>{const z=g.slice(1,-1),i=z.indexOf(":");return{names:z.slice(0,i).trim().split(/\s+/),type:z.slice(i+1).trim()};}),
 statement:sig.source_type,header:sig.header,return_type:sig.returnType,literal_example:literalExample}];
const endpointMetadata={
 schema:"p196-seven-four-next-older-inactive-full22-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",
 module,source:H.textPin(R.source),audit:H.textPin(R.audit),public_endpoints:1,full_arguments:[22],explicit_arguments:22,
 top_level_conditional_conclusions:3,publics,
 conclusion_scope:"K9 and K10 implications plus K11 with its following-K-reflected-zero condition; following J/C/B reflected bits remain free exactly as in the complete literal type.",
 source_queries:1,audit_queries:1,source_edits_here:0,audit_edits_here:0,
 author_metadata:H.textPin(R.metadata),author_reproduction:H.textPin(R.reproduction),
 peer_reproduction:H.textPin(R.peer_reproduction),peer_report:H.textPin(R.report),
 source_history:{source_edits:0,audit_edits:0,author_preexecution_assembly:H.textPin(R.history),raw_history:history},
 current_execution:null,current_claim:null,current_plan:null,current_ACT:null,current_cost:null,native:0
};
const metadata=U.json(endpointMetadata);
const archive=U.json({schema:"p196-exact-inactive-utf8-source-archive-v1",status:"INACTIVE_SOURCE_ARCHIVE_ONLY",module,encoding:"utf-8",
 files:[{path:sourcePath,role:"unchanged source",...H.textPin(R.source),raw:R.source},
 {path:auditPath,role:"unchanged full22 imported audit",...H.textPin(R.audit),raw:R.audit},
 {path:"ENDPOINTS.json",role:"complete inactive caller metadata",...H.textPin(metadata),raw:metadata}],
 native:null,execution:null,claim:null,plan:null,ACT:null,cost:null});
const context=[{module:foundation.module,source:foundation.source,accepted_object:foundation.object,copy_authority:H.textPin(R.foundation_authority),
 admitted_parent:foundation.admitted_parent,
 policy:"Copy only the exact already accepted Foundation source and object through the existing authenticated owner route. Preserve an actual installed-copy receipt before use. Do not compile, replay, audit, reacquire or reset the accepted dependency in this preparation."}];
const nullBindings={
 execution:null,execution_id:null,session:null,session_id:null,activation:null,claim:null,claim_id:null,plan:null,plan_id:null,execution_plan:null,ACT:null,act_id:null,cost:null,cost_binding:null,scope_debit:null,
 run_id:null,job_id:null,attempt_id:null,source_owner_commit:null,current_source_path:null,current_audit_path:null,current_carrier:null,
 installed_foundation_copy_receipt:null,installed_runtime_receipt:null,control:null,selected_cpu:null,target_object:null,original_result:null,admission:null
};
const handoff={
 schema:"p196-seven-four-next-older-inactive-native-handoff-v1",status:"INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY",
 repository:"taco-jpg/p196-algorithm",preparer:388,requested_by:370,proposed_owner:365,
 module:{module,source_path:sourcePath,audit_path:auditPath,path_status:"PROPOSED_PATHS_ONLY_CURRENT_COPY_RECEIPTS_UNBOUND",
 source:{...H.textPin(R.source),raw:R.source},audit:{...H.textPin(R.audit),raw:R.audit},
 endpoint_metadata:{...H.textPin(metadata),raw:metadata},source_archive:H.textPin(archive),
 source_packet:H.textPin(R.packet),author_metadata:H.textPin(R.metadata),author_reproduction:H.textPin(R.reproduction),
 full_publics:publics,axiom_reports:{compile:1,audit:1},preservation:{source_byte_identical:true,audit_byte_identical:true,source_edits:0,audit_edits:0}},
 scope:{new_modules:1,public_endpoints:1,full_arguments:[22],explicit_arguments:22,maximum_fresh_stages:3,
 proposed_stage_labels:["unchanged new source compile","same resulting object kernel replay","complete literal imported full22 audit"],
 stage_policy:"Three proposed stages only. Existing owner365 must reconcile the current queue and all prior source/native attempts before any separate authorization. This inactive handoff does not activate, queue, execute, retry, or authorize any stage."},
 independent:{report:H.textPin(R.report),reproduction:H.textPin(R.peer_reproduction),checks:568,findings:18,source_corrections:0,audit_corrections:0,reviewer_corrections:0,status:peer.status,peer_replayed_here:false,whole_readback:true},
 author:{report:H.textPin(R.author_report),reproduction:H.textPin(R.reproduction),checks:330,findings:14,author_replayed_here:false,history:H.textPin(R.history)},
 context,historical_runtime_identity:foundation.runtime,runtime_reference:H.textPin(R.runtime_descriptor),
 source_owner_commit:null,source_owner_notice:"Current immutable source-owner commit remains unbound. No ref or source mutation is performed.",
 native_bindings:nullBindings,execution:null,claim:null,plan:null,ACT:null,cost:null,session:null,activation:null,
 existing_queue:{status:"UNBOUND_REQUIRES_EXISTING_OWNER365_REGISTRY_RECONCILIATION",
 collision_policy:"Reconcile exact source/audit identities against queued, active and completed attempts before any execution. Preserve all earlier failures, receipts and scope/cost debits. No queue write or budget reset is performed."},
 accounting:{preparer_native:0,accepted_dependency_native:0,new_execution_authority:false,new_execution_identity:false,new_native_route:false,
 current_scope_debit:null,current_cost_binding:null,prior_attempts_binding:null,prior_debits_binding:null,
 preservation:"Existing owner accounting is unchanged and must be reconciled by365; this record does not assert that no earlier attempt exists."},
 previous_copy_only_pattern:{handoff:H.textPin(R.template),pattern_only:true,new_execution_authority:false},
 preserved_source_history:{selected:H.textPin(R.source),source_edits:0,audit_edits:0,author_preexecution_assembly:H.textPin(R.history),raw_history:history,peer_corrections:0},
 authority_files:{foundation_copy:H.textPin(R.foundation_authority),historical_runtime_descriptor:H.textPin(R.runtime_descriptor)},
 preparation_activity:I.activity,whole_P196:"UNDECIDED"
};
return{metadata,source_archive:archive,handoff:U.json(handoff)};
