// Pure static author verification. No process, network, source entry or repository action.
function reviewOriginal196Mod11CountNine(ctx, identityOf) {
 const checks=[];
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 function ok(topic,label,test,detail=null){checks.push({topic,label,pass:!!test,detail});if(!test)throw Error(topic+": "+label);}
 const {base,controller,delta,prepared,catalog,providers,graph,budget,templates,fixture_result,adoption,held9a,source_reviews}=ctx;
 ok("controller_delta","baseline exact",eq(identityOf(base),delta.baseline));
 ok("controller_delta","selected exact",eq(identityOf(controller),delta.selected));
 let f=base;
 for(const [i,s]of delta.spans.entries()){
  ok("controller_delta","forward span "+(i+1),f.slice(s.offset_utf16,s.offset_utf16+s.old.length)===s.old,s.label);
  f=f.slice(0,s.offset_utf16)+s.new+f.slice(s.offset_utf16+s.old.length);
 }
 ok("controller_delta","complete forward",f===controller);
 let r=controller;
 for(const[i,s]of [...delta.spans].reverse().entries()){
  ok("controller_delta","inverse span "+(delta.spans.length-i),r.slice(s.offset_utf16,s.offset_utf16+s.new.length)===s.new,s.label);
  r=r.slice(0,s.offset_utf16)+s.old+r.slice(s.offset_utf16+s.new.length);
 }
 ok("controller_delta","complete inverse",r===base);
 function declarations(s){const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)(?:\(|:)/gm)];return ms.map((m,i)=>({name:m[1],text:s.slice(m.index,ms[i+1]?.index??s.length)}));}
 const bd=declarations(base),cd=declarations(controller);
 ok("declaration_partition","64 declarations",bd.length===64&&cd.length===64);
 const adapted=[];
 for(let i=0;i<bd.length;i++){
  ok("declaration_partition","same declaration order "+bd[i].name,bd[i].name===cd[i].name);
  if(bd[i].text!==cd[i].text)adapted.push(bd[i].name);
 }
 ok("declaration_partition","only two adapted bodies",eq(adapted,["preflight","upload_package"]),adapted);
 for(const name of ["api","live_claim","root_file_creation_authority","await_root_bindings","read_root_binding","root_binding_expected","validate_legacy_copy_catalog","hydrate_providers","build_imported_audit","require_entry_budget"]){
  const a=bd.find(x=>x.name===name),b=cd.find(x=>x.name===name);
  ok("guard_preservation","literal "+name,!!a&&!!b&&a.text===b.text);
 }
 const literalManifest=["repository","branch","owner_anchor","launcher_identity","provider_catalog","standard_object_catalog","runtime","checker","limits","allowed_axioms","audit_probe","publication_transport","repository_api_mutations","maximum_artifacts","root_binding_policy","root_binding_wait_seconds","root_binding_max_polls","global_source_entry_prefix","fresh_dependency_policy","unentered_original_admissions","never_enter_source_ids","legacy_unknown_source_ids","current_snapshots","preservation","cohort_budget_seconds","job_timeout_seconds","read_only_route","artifact_accounting"];
 for(const key of literalManifest)ok("guard_preservation","manifest literal "+key,eq(prepared[key],ctx.base_manifest[key]));
 ok("selection","two exact fresh sources",eq(catalog.sources.map(t=>t.source_identity.git_blob),["1da8e621ef4539a14761c2170cda665835745d38","eda26e97646a6d1f77c2c2c3af0a0022a7d1461b"]));
 ok("selection","audit vector6/4",eq(catalog.audit_vector,[6,4]));
 ok("selection","no selected dependency edges",eq(catalog.selected_target_dependencies,[])&&eq(graph.selected_edges,[])&&eq(budget.selected_edges,[]));
 ok("selection","manifest source order",eq(prepared.source_selection.source_order.map(t=>t.source),catalog.sources.map(t=>t.source_identity)));
 ok("selection","exact full source catalog",eq(identityOf(ctx.catalog_utf8),prepared.source_catalog));
 ok("selection","exact provider catalog literal",ctx.providers_utf8===ctx.base_providers_utf8&&eq(identityOf(ctx.providers_utf8),prepared.provider_catalog));
 const protectedSet=new Set([...prepared.never_enter_source_ids,...prepared.legacy_unknown_source_ids,...prepared.excluded_prior_source_ids,...providers.accepted_pairs.map(p=>p.source.git_blob)]);
 for(const[i,t]of catalog.sources.entries()){
  ok("source_identity","source "+(i+1),eq(identityOf(t.full_source_utf8),t.source_identity));
  const imports=[...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  const scope=[...t.full_source_utf8.matchAll(/^namespace\s+(\S+)\s*$/gm)].map(m=>m[1]);
  ok("source_identity","single audited namespace "+(i+1),scope.length===1);
  const inline=[...t.full_source_utf8.matchAll(/^\s*#print\s+axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  const audits=inline.map(n=>scope[0]+"."+n);
  ok("public_audits","literal inline directives "+(i+1),eq(inline.map(n=>"#print axioms "+n),t.literal_audit_directives));
  ok("source_identity","imports "+(i+1),eq(imports,t.imports)&&eq(imports,["P196.Agent107FoldedTransducer.Agent107TransducerDefs"]));
  ok("source_identity","source path "+(i+1),t.relative_source===t.module.replaceAll(".","/")+".lean");
  ok("source_identity","topological slot "+(i+1),t.full_topological_sequence===i+1&&t.original_catalog_sequence===null);
  ok("source_identity","inline names "+(i+1),eq(audits,t.exact_ordered_audit_names)&&audits.length===[6,4][i]);
  ok("source_identity","imported names "+(i+1),eq(audits,t.exact_ordered_imported_audit_names));
  const lines=["import "+t.module,""];
  for(const a of t.audit_bindings){ok("public_audits","public "+a.qualified_name,a.declaration_visibility==="public"&&a.qualified_name===a.user_qualified_name);lines.push("#print axioms "+a.user_qualified_name,"");}
  ok("public_audits","literal imported template "+(i+1),lines.join("\n")===t.imported_audit_source_utf8);
  ok("public_audits","imported identity "+(i+1),eq(identityOf(t.imported_audit_source_utf8),t.imported_audit_source_identity));
  ok("public_audits","counts "+(i+1),t.expected_audit_count===[6,4][i]&&t.expected_imported_audit_count===[6,4][i]&&t.audit_bindings.length===[6,4][i]);
  ok("source_identity","fresh not protected "+(i+1),!protectedSet.has(t.source_identity.git_blob));
  ok("source_identity","no forbidden construct "+(i+1),!(/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8)));
  ok("source_identity","no unplanned evaluation "+(i+1),!(/^\s*#(?:eval|reduce|check)\b/m.test(t.full_source_utf8)));
  ok("source_identity","zero preparation entries "+(i+1),t.native_entries_at_preparation===0);
  ok("source_reviews","catalog peer binding "+(i+1),eq(t.source_review,source_reviews[i])&&source_reviews[i].status==="CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING");
 }
 const opt="set_option maxHeartbeats 2000000\n\n",s1=catalog.sources[0].full_source_utf8;
 ok("measured_cost_repair","exact sole finite insertion",s1.split(opt).length===2&&s1.replace(opt,"")===ctx.failed_source_utf8);
 ok("measured_cost_repair","source count-nine full author identity",eq(identityOf(ctx.count9_full_api),source_reviews[1].complete_API));
 ok("measured_cost_repair","source mod11 full author identity",eq(identityOf(ctx.mod11_full_api),source_reviews[0].complete_API));
 ok("measured_cost_repair","prior result actual1PASS1reject",adoption.targets.length===2&&adoption.targets[0].source.git_blob==="f45d1b6ca5cabe9b817a59caeab27f319796bee2"&&adoption.targets[0].status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&adoption.targets[1].source.git_blob==="da9eff3b22736311c3ce335633a875bfdb211e65"&&adoption.targets[1].status==="COMPILE_OR_INLINE_AUDIT_REJECTED");
 ok("measured_cost_repair","prior two original invocations",adoption.targets.every(t=>t.original_invocations===1));
 ok("measured_cost_repair","new source exclusions append only",eq(prepared.excluded_prior_source_ids,[...ctx.base_manifest.excluded_prior_source_ids,"f45d1b6ca5cabe9b817a59caeab27f319796bee2","da9eff3b22736311c3ce335633a875bfdb211e65"]));
 ok("held_consumer","9a unchanged original authority",held9a.source.git_blob==="9a24550d2de2a7721d012966a395d3d244a88d6b"&&held9a.original_binding.git_blob==="4b0c138989a6895fca07803e42d473dc3b4c2a3f"&&held9a.original_creation_commit==="5433242fb722ff6ca554ea5e8c4e26dda6ee2283");
 ok("held_consumer","9a still zero-entry unreserved",held9a.compiler_invocations===0&&held9a.original_entry===null&&held9a.sole_continuation_reserved===false&&held9a.current_scope_authority===false);
 ok("held_consumer","9a source excluded",prepared.excluded_prior_source_ids.includes(held9a.source.git_blob));
 const moduleMap=new Map(providers.accepted_pairs.map(p=>[p.module,p]));
 ok("copied_graph","two exact accepted pairs",providers.count===2&&moduleMap.size===2&&providers.compiled_proof_providers.length===0&&providers.native_inline_providers.length===0&&providers.donors.length===0);
 const need=new Set(),visiting=new Set();
 function visit(mod){if(need.has(mod))return;ok("copied_graph","acyclic "+mod,!visiting.has(mod));const p=moduleMap.get(mod);ok("copied_graph","qualified "+mod,!!p);visiting.add(mod);for(const q of p.imports.filter(x=>x.startsWith("P196.")))visit(q);visiting.delete(mod);need.add(mod);}
 for(const t of catalog.sources)for(const mod of t.imports.filter(x=>x.startsWith("P196.")))visit(mod);
 ok("copied_graph","exact required union",eq([...need],graph.selected_required_union)&&need.size===2&&graph.retained_unused===0&&graph.total_if_all_PASS===4);
 ok("copied_graph","no accepted f45d copy",!providers.accepted_pairs.some(p=>p.source.git_blob==="f45d1b6ca5cabe9b817a59caeab27f319796bee2"));
 const lim={per_process_seconds:1200,address_space_bytes:8589934592,threads:1,cohort_budget_seconds:19800,job_timeout_seconds:21600,artifact_controller_cap:15,artifact_total_cap:16,request_cap:750,entry_request_reserve:150,binding_wait_seconds:600,binding_max_polls:20,response_bytes:8388608};
 ok("finite_budget","fixed limits",eq(budget.limits,lim));
 ok("finite_budget","4 masks16 stages3 cutoffs",budget.outcome_masks.length===4&&budget.stage_patterns.length===16&&budget.cutoff_prefixes.length===3);
 for(let mask=0;mask<4;mask++){
  const row=budget.outcome_masks[mask],ps=[!!(mask&1),!!(mask&2)];
  ok("finite_budget","mask "+mask,row.mask===mask&&eq(row.pass_choices,ps)&&eq(row.entered,[true,true])&&eq(row.effective_passes,ps)&&row.project_native_processes_maximum===6&&row.controller_artifacts_maximum===7&&row.normal_GETs===35&&row.conservative_GETs===106);
 }
 for(let pat=0;pat<16;pat++){
  const st=[pat%4,Math.floor(pat/4)],row=budget.stage_patterns[pat],n=st.reduce((sum,k)=>sum+Math.min(k+1,3),0);
  ok("finite_budget","stage "+pat,row.pattern===pat&&eq(row.stages,st)&&row.project_processes===n&&row.controller_artifacts===7&&row.normal_GETs===35&&row.conservative_GETs===106);
 }
 for(let n=0;n<3;n++){const row=budget.cutoff_prefixes[n];ok("finite_budget","cutoff "+n,row.entered===n&&row.unentered===2-n&&row.project_processes_maximum===3*n&&row.controller_artifacts_maximum===3+2*n&&row.normal_GETs===25+5*n&&row.conservative_GETs===88+9*n);}
 ok("finite_budget","GET arithmetic35/106",13+4+5+6+7===budget.normal_all_PASS_GETs&&13+4+62+6+21===budget.conservative_all_entered_GETs);
 ok("finite_budget","artifact7/8 within15/16",budget.artifacts.controller_maximum===7&&budget.artifacts.total_maximum===8&&7<=15&&8<=16);
 ok("finite_budget","provider payload cap literal",eq(budget.transport_payloads,ctx.base_budget.transport_payloads));
 ok("typed_authority","31/31 and7 fields",eq(fixture_result.positive_binding_field_counts,[31,31])&&eq(fixture_result.admission_field_names,["schema","repository","run_id","run_attempt","head","manifest","entries"]));
 for(const q of fixture_result.negative)ok("typed_authority","reject "+q.name,q.rejected,q.error);
 ok("typed_authority","exact53 negatives",fixture_result.negative.length===53);
 ok("typed_authority","manifest matches template",eq(templates.prepared_manifest,identityOf(ctx.manifest_utf8)));
 ok("typed_authority","workflow path and job",templates.actual_run_constraints.workflow_path===prepared.workflow_path&&templates.actual_run_constraints.job_name===prepared.workflow_job_name);
 for(let i=0;i<2;i++)ok("typed_authority","binding source/path "+(i+1),eq(templates.bindings[i].source,catalog.sources[i].source_identity)&&templates.bindings[i].path===prepared.global_source_entry_prefix+"/"+catalog.sources[i].source_identity.git_blob+".json");
 ok("freeze","only3 permitted fields",eq(prepared.activation_policy.permitted_freeze_fields,["status","review_evidence.current_distinct_control_review","review_evidence.Root_freeze_review"]));
 ok("freeze","inactive exact status",prepared.status==="PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_REVIEW_AND_EXACT_ACTIVATION"&&prepared.activation_policy.required_frozen_status_literal==="ROOT_FROZEN_FOR_ONE_EXECUTION");
 ok("freeze","unique ACTIVATE path",prepared.activation_policy.sole_added_activation_file===prepared.prefix+"/ACTIVATE.json"&&ctx.workflow.includes(prepared.prefix+"/ACTIVATE.json"));
 ok("freeze","workflow read-only permissions",ctx.workflow.includes("contents: read")&&ctx.workflow.includes("actions: read")&&ctx.workflow.includes("issues: read")&&!ctx.workflow.includes("contents: write"));
 ok("freeze","workflow600s output policy inherited",ctx.workflow.includes("cancel-in-progress: false")&&ctx.workflow.includes("timeout-minutes: 360")&&ctx.workflow.includes("overwrite: false"));
 ok("preparation","no mutation or native action",fixture_result.repository_mutations===0&&fixture_result.native_processes===0);
 return {schema:"ORIGINAL196_MOD11_COUNT_NINE_AUTHOR_CHECKS_V1",status:"ALL_PASS",check_count:checks.length,topic_count:new Set(checks.map(c=>c.topic)).size,checks,fixture_summary:{negative_rejections:53,binding_fields:[31,31],admission_fields:7},no_native_processes:true,no_repository_ref_or_source_entry_actions:true};
}
