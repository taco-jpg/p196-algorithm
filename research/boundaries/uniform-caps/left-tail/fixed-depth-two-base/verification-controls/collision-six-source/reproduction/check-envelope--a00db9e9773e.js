function checkFullCollisionEnvelope(q,id){
 const E=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 function canon(x){return Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;}
 const rows=[],C=(n,ok)=>{rows.push({name:n,passed:!!ok});if(!ok)throw Error(n);};
 const {manifest:m,catalog:c,providers:p,templates:t,activation:a,scope:s,pins,budget:b,graph:g}=q;
 for(const [k,v]of Object.entries(q.texts)){C("full_text_identity:"+k,E(id(v),pins[k]));}
 C("manifest_prepared",m.status==="PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_CONTROL");
 C("review_pending_only",m.review_evidence.current_distinct_control_review.status==="PENDING_ROOT_DISTINCT_CONTROL"&&m.review_evidence.Root_freeze_review.status==="PENDING_ROOT_FINAL_STATIC_BINDING");
 C("scope_prefix_marker",m.prefix===s.prefix&&m.claim_marker===s.claim_marker&&m.workflow_path===s.workflow);
 for(const[k,r]of Object.entries({controller_identity:"controller",launcher_identity:"launcher",action_identity:"action",workflow_identity:"workflow",source_catalog:"catalog",provider_catalog:"providers"}))C("manifest_pin:"+k,E(m[k],pins[r]));
 C("schema",m.schema==="FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1");
 C("source_order",E(m.source_selection.source_order.map(x=>x.source),c.sources.map(x=>x.source_identity)));
 C("six_fresh",c.sources.length===6&&m.source_selection.source_count===6&&c.sources.every(x=>x.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&x.native_entries_at_preparation===0));
 C("all_source_peers",c.sources.every(x=>x.source_review.status==="CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING"));
 C("exact_audits",E(c.audit_vector,[5,1,4,7,4,4])&&E(m.source_selection.inline_audit_vector,c.audit_vector)&&E(m.source_selection.imported_audit_vector,c.audit_vector)&&c.ordered_inline_audits.length===25);
 C("five_edges",E(c.selected_target_dependencies,s.selected_edges)&&E(m.source_selection.selected_target_dependencies,s.selected_edges)&&E(g.selected_edges,s.selected_edges)&&s.selected_edges.length===5);
 C("copied15",p.count===15&&p.accepted_pairs.length===12&&p.compiled_proof_providers.length===3&&p.native_inline_providers.length===0&&p.donors.length===0);
 C("same_provider_catalog",E(p,q.literal_four_providers));
 C("required15_unused0_after21",m.provider_policy.required_union===15&&m.provider_policy.retained_unused===0&&m.provider_policy.full_union_after_all_selected_PASS===21&&g.total_after_all_six_PASS===21);
 C("copied_dependencies_per_subject",E(g.per_target_closure.map(x=>x.copied_count),[14,6,14,15,2,15]));
 C("fresh_dependencies_per_subject",E(g.per_target_closure.map(x=>x.selected_count),[0,0,0,2,0,5]));
 C("no_original_continuations",E(m.unentered_original_admissions,[])&&t.no_continuations_selected===true);
 C("global_original_prefix_literal",m.global_source_entry_prefix===q.base_manifest.global_source_entry_prefix);
 C("freeze_only_three",E(m.activation_policy.permitted_freeze_fields,["status","review_evidence.current_distinct_control_review","review_evidence.Root_freeze_review"]));
 C("frozen_literal",m.activation_policy.required_frozen_status_literal==="ROOT_FROZEN_FOR_ONE_EXECUTION");
 for(const k of ["runtime","checker","limits","allowed_axioms","root_binding_policy","root_binding_wait_seconds","root_binding_max_polls","fresh_dependency_policy","preservation","cohort_budget_seconds","job_timeout_seconds","current_snapshots","never_enter_source_ids","legacy_unknown_source_ids"])C("unchanged_manifest_guard:"+k,E(m[k],q.base_manifest[k]));
 C("same_native_entry_caps",m.maximum_artifacts===16&&m.repository_api_mutations===0&&b.limits.artifact_controller_cap===15&&b.limits.artifact_total_cap===16&&b.limits.request_cap===750&&b.limits.entry_request_reserve===150);
 C("response_compression_bound",b.transport_payloads.conservative_largest_base64_JSON_response_bytes<8388608&&b.transport_payloads.foundation_decoding_limit===13922985);
 C("255_GET_budget",m.read_only_route.normal_all_PASS_GETs===92&&m.read_only_route.conservative_ungated_GET_bound===255&&b.normal_all_PASS_GETs===92&&b.conservative_all_entered_GETs===255);
 C("artifact_equality_bound",m.artifact_accounting.all6_target_artifacts===12&&m.artifact_accounting.maximum_modeled_controller_artifacts===15&&m.artifact_accounting.maximum_modeled_total_artifacts===16);
 C("18_process_bound",m.execution_budget.target_native_process_maximum===18&&b.maximum_project_processes===18);
 C("budget_identity",E(m.execution_budget.model,pins.budget)&&E(m.review_evidence.budget,pins.budget)&&E(b.controller,pins.controller));
 C("graph_identity",E(m.review_evidence.dependency_graph,pins.graph));
 C("copied_context_identity",E(m.provider_policy.current15_copy_context,pins.copy_context));
 C("renderer_identity",E(m.root_binding_details.typed_renderer,pins.renderer)&&E(t.renderer,pins.renderer));
 C("current_template_label",t.status==="PREPARED_TYPED_SIX_FRESH_BINDINGS_EXACT_CURRENT_FIFTEEN_COPIES");
 C("templates_manifest",E(t.prepared_manifest,pins.manifest)&&t.renderer_function===s.renderer_function);
 C("binding31",t.binding_count===6&&t.binding_field_count===31&&t.binding_field_names.length===31&&new Set(t.binding_field_names).size===31);
 C("admission7",t.admission_field_count===7&&E(t.admission_field_names,["schema","repository","run_id","run_attempt","head","manifest","entries"])&&t.admission_manifest_key==="manifest");
 C("original_run_types",t.admission_run_id_type==="STRING"&&t.admission_run_attempt_type==="INTEGER");
 const cp=new Map([...p.accepted_pairs,...p.compiled_proof_providers].map(x=>[x.module,x])),sel=new Map(c.sources.map((x,i)=>[x.module,[i+1,x]]));
 for(let i=0;i<6;i++){const x=c.sources[i],z=t.bindings[i];C("binding_source:"+i,E(z.source,x.source_identity)&&z.module===x.module&&z.target_index===i+1);C("binding_path:"+i,z.path===m.global_source_entry_prefix+"/"+x.source_identity.git_blob+".json");C("binding_audits:"+i,E(z.ordered_audits,x.exact_ordered_audit_names));
 const plan=x.imports.filter(y=>y.startsWith("P196.")).map(module=>{if(cp.has(module)){const v=cp.get(module);return{kind:"COPIED_EXACT_PROVIDER",module,source:v.source,object:v.object};}const[j,v]=sel.get(module);return{kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:v.source_identity,target_index:j,ordered_audits:v.exact_ordered_audit_names,verification_scope:v.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};});C("binding_exact_plan:"+i,E(z.exact_direct_project_dependency_plan,plan));
 C("binding_once:"+i,z.maximum_original_compiler_entries===1);C("native_audit_identity:"+i,E(id(x.imported_audit_source_utf8),pins["audit"+(i+1)]));}
 C("template_fixtures",t.fixtures.negative_rejections===56&&E(t.fixtures.typed_binding_field_counts,[31,31,31,31,31,31])&&E(t.fixtures.complete_checks,pins.typed_checks));
 C("activation_template_only",a.schema==="FFBA_PADDED_ARTIFACT_ONLY_ACTIVATE_ONLY_V1"&&typeof a.manifest.bytes==="string"&&a.manifest.git_blob.startsWith("REPLACE_")&&a.staging_commit.startsWith("REPLACE_"));
 C("activation_sources",E(a.source_git_blobs,c.sources.map(x=>x.source_identity.git_blob))&&E(a.controller,pins.controller)&&a.owner_anchor===8211901373);
 C("workflow_exact_ACTIVATE",q.texts.workflow.includes("      - "+s.prefix+"/ACTIVATE.json")&&q.texts.workflow.includes("timeout-minutes: 360")&&q.texts.workflow.includes("cancel-in-progress: false"));
 C("workflow_six_bindings_label",q.texts.workflow.includes("Wait for six exact Root bindings")&&!q.texts.workflow.includes("Wait for four exact Root bindings"));
 C("workflow_no_dispatch",!q.texts.workflow.includes("workflow_dispatch"));
 C("action_current_scope",q.texts.action.includes("Six fresh")&&q.texts.action.includes("twenty-five exact audits")&&q.texts.action.includes("fifteen qualified"));
 C("protocol_names_current_scope",q.texts.protocol.includes("full depth-two collision SIX")&&q.texts.protocol.includes("15 controller artifacts and16 total artifacts")&&q.texts.protocol.includes("255"));
 C("source_control_unchanged_data_only",q.core_report.status==="ALL_STATIC_CHECKS_PASS"&&q.core_report.declarations.literal===63&&q.core_report.declarations.adapted.length===4&&q.core_report.declarations.added.length===0);
 C("no_native_preparation",["object_payloads_acquired","accepted_provider_compiles","accepted_provider_replays","native_processes","source_entry_claims","ref_mutations"].every(k=>m.preparation[k]===0));
 return{schema:"ORIGINAL196_CURRENT15_SIX_ENVELOPE_AUTHOR_CHECKS_V1",status:"PASS",comparisons:rows.length,checks:rows,python_executed:false,native_processes:0,source_claims:0,repository_mutations:0};
}
