function checkCausalLedgerRepairEnvelope(x,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(label,v)=>checks.push({label,passed:v===true});
 const oldM=JSON.parse(x.old_manifest),m=JSON.parse(x.manifest),cat=JSON.parse(x.catalog),providers=JSON.parse(x.providers),d=JSON.parse(x.delta),cfg=JSON.parse(x.config),t=JSON.parse(x.templates),at=JSON.parse(x.activation_template);
 const subset=i=>({bytes:i.bytes,sha256:i.sha256,git_blob:i.git_blob});
 ck("exact baseline controller",eq(H(x.old_controller),d.before));ck("exact selected controller",eq(H(x.controller),d.after)&&eq(d.after,m.controller_identity));
 let f=x.old_controller,b=x.controller;
 for(const r of [...d.spans].reverse()){ck("original literal span "+r.old_offset,x.old_controller.slice(r.old_offset,r.old_offset+r.before.length)===r.before);ck("current literal span "+r.new_offset,x.controller.slice(r.new_offset,r.new_offset+r.after.length)===r.after);f=f.slice(0,r.old_offset)+r.after+f.slice(r.old_offset+r.before.length);b=b.slice(0,r.new_offset)+r.before+b.slice(r.new_offset+r.after.length);}
 ck("seven spans forward/inverse",d.spans.length===7&&f===x.controller&&b===x.old_controller);
 const functions=s=>{const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((r,i)=>[r[1],s.slice(r.index,i+1<ms.length?ms[i+1].index:s.length)]));},of=functions(x.old_controller),nf=functions(x.controller);
 ck("same68 declaration order",Object.keys(of).length===68&&eq(Object.keys(of),Object.keys(nf)));
 const changed=Object.keys(of).filter(k=>of[k]!==nf[k]);ck("only helper and upload namespace adapted",eq(changed,["validate_zero_entry_evidence","upload_package"]));
 for(const k of Object.keys(of).filter(k=>!changed.includes(k)))ck("literal function "+k,of[k]===nf[k]);
 const semantic=cfg.replacements.find(r=>r.kind==="measured predicate");
 ck("helper body only measured comparison",of.validate_zero_entry_evidence.replace(semantic.before,semantic.after)===nf.validate_zero_entry_evidence);
 ck("complete corrected helper embedded",x.controller.includes(x.helper.trimEnd()));
 const ns=cfg.replacements.filter(r=>r.kind!=="measured predicate"),sub=s=>ns.reduce((v,r)=>v.split(r.before).join(r.after),s);
 ck("upload only artifact prefix",sub(of.upload_package)===nf.upload_package);
 ck("renderer only namespace/delimiter",sub(x.old_renderer)===x.renderer);
 ck("workflow only namespace/job names",sub(x.old_workflow)===x.workflow);
 ck("action only job name",sub(x.old_action)===x.action);
 ck("launcher literal",x.old_launcher===x.launcher);
 for(const [field,body] of [["controller_identity",x.controller],["workflow_identity",x.workflow],["action_identity",x.action],["launcher_identity",x.launcher],["source_catalog",x.catalog],["provider_catalog",x.providers]])ck("manifest exact "+field,eq(m[field],H(body)));
 for(const k of ["schema","status","repository","branch","owner_anchor","runtime","checker","limits","allowed_axioms","audit_probe","publication_transport","repository_api_mutations","maximum_artifacts","root_binding_policy","root_binding_wait_seconds","root_binding_max_polls","global_source_entry_prefix","global_continuation_entry_prefix","fresh_dependency_policy","unentered_original_admissions","excluded_prior_source_ids","never_enter_source_ids","legacy_unknown_source_ids","source_selection","provider_policy","zero_entry_continuation_policy","read_only_route","artifact_accounting","cohort_budget_seconds","job_timeout_seconds"])ck("literal manifest boundary "+k,eq(m[k],oldM[k]));
 ck("same exact four-source catalog",eq(H(x.catalog),oldM.source_catalog)&&cat.sources.length===4&&eq(cat.audit_vector,[17,22,6,6]));
 ck("same exact twelve-provider catalog",eq(H(x.providers),oldM.provider_catalog)&&providers.count===12&&providers.accepted_pairs.length===10&&providers.compiled_proof_providers.length===2);
 for(const row of cat.sources){
 ck("full source "+row.module,eq(H(row.full_source_utf8),row.source_identity));
 const audit="import "+row.module+"\n\n"+row.exact_ordered_imported_audit_names.map(n=>"#print axioms "+n).join("\n\n")+"\n";
 ck("literal runtime audit builder "+row.module,row.audit_bindings.every(v=>v.declaration_visibility==="public")&&row.imported_type_check_names.length===0&&audit===row.imported_audit_source_utf8&&eq(H(audit),row.imported_audit_source_identity));
 }
 ck("prepared template manifest/renderer",eq(t.prepared_manifest,H(x.manifest))&&eq(t.renderer,H(x.renderer)));
 ck("typed31/36/36/36 and eight-field admission",eq(t.binding_field_counts,[31,36,36,36])&&t.admission.field_count===8&&eq(t.admission.field_names,["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"]));
 ck("original adoption remains the authority",t.admission.zero_entry_adoption.git_blob==="61ba9a16afd4398b8c81e01d04eb78064acfde63"&&eq(t.original_policy,m.review_evidence.original_zero_entry_policy));
 ck("new dedicated marker pair",t.admission.begin==="<!-- FFBA_ROOT_CAUSAL12_LEDGER_REPAIR01_FIRST_ENTRY_ADMISSIONS_V1 -->"&&t.admission.end==="<!-- /FFBA_ROOT_CAUSAL12_LEDGER_REPAIR01_FIRST_ENTRY_ADMISSIONS_V1 -->"&&m.root_binding_details.admission_delimiters.begin===t.admission.begin&&m.root_binding_details.admission_delimiters.end===t.admission.end);
 ck("activation controller/source order exact",eq(at.controller,H(x.controller))&&eq(at.source_git_blobs,cat.sources.map(v=>v.source_identity.git_blob)));
 const ob=JSON.parse(x.old_budget),nb=JSON.parse(x.budget);ob.controller=H(x.controller);
 ck("finite budget changes only controller identity",eq(ob,nb)&&eq(H(x.budget),m.execution_budget.model)&&eq(nb.limits,JSON.parse(x.old_budget).limits));
 const budget=JSON.parse(x.budget_checks),typed=JSON.parse(x.typed_checks),pc=JSON.parse(x.predicate_checks);
 ck("291 finite budget checks reproduced",budget.comparisons===291&&budget.failures===0&&budget.outcomes===16&&budget.stage_patterns===256&&budget.normal_GETs===150&&budget.conservative_GETs===267);
 ck("91 typed negative fixtures reject",typed.positive_fixture===true&&typed.negative_count===91&&typed.all_negative_fixtures_rejected===true&&typed.fixture_is_actual_authority===false);
 ck("exact runtime predicate regression",pc.status==="PASS"&&pc.comparisons===23&&pc.negative_rejections===24&&pc.old_runtime_truth_table.slice(12).every(v=>v[1]===false)&&pc.corrected_runtime_truth_table.every(v=>v[1]===true));
 const failure=JSON.parse(x.failure_adoption);
 ck("actual failed namespace has no source authority",failure.status==="MEASURED_PREFLIGHT_FAILURE_FOUR_UNENTERED"&&failure.current_original_create_calls===0&&failure.current_source_or_continuation_bindings.length===0&&failure.native_source_invocations===0&&failure.targets.length===4&&failure.targets.every(v=>v.invocations===0&&v.original_entry===null)&&failure.old_global_bindings_unchanged===true&&failure.source_repair_needed===false);
 ck("new failure is review evidence only",eq(H(x.failure_adoption),m.review_evidence.measured_control_repair.measured_zero_entry_adoption)&&m.review_evidence.measured_control_repair.new_authority_granted===false&&m.zero_entry_continuation_policy.pins.adoption.git_blob==="61ba9a16afd4398b8c81e01d04eb78064acfde63");
 const failures=checks.filter(c=>!c.passed);
 return {schema:"CAUSAL_LEDGER_REPAIR01_ENVELOPE_CHECKS_V1",status:failures.length?"FAIL":"PASS",comparisons:checks.length,failures,checks,declarations:68,literal_declarations:66,adapted_declarations:changed,controller_spans:7,renderer_changes:"Namespace only",native_execution:false,source_entry_mutations:0};
}
