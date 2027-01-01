// Static author review only: no Python, native process, object payload, network or repository action.
function reviewCarryEnvelope(ctx, identityOf){
 const checks=[],canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const ck=(topic,label,test,detail=null)=>{checks.push({topic,label,passed:test===true,detail});if(test!==true)throw Error(topic+": "+label);};
 const {base,controller,delta,manifest:m,base_manifest:bm,catalog:c,providers:p,graph:g,budget:b,templates:t,typed_fixtures:f,qualifier_checks:q,qualifier_negatives:qn}=ctx;
 ck("exact_delta","baseline identity",eq(identityOf(base),delta.base));
 ck("exact_delta","selected identity",eq(identityOf(controller),delta.current));
 let s=base;
 for(const [i,d]of delta.ordered_replacements.entries()){
  ck("exact_delta","before identity "+(i+1),eq(identityOf(s),d.before));
  ck("exact_delta","forward occurrence count "+(i+1),s.split(d.old_text).length-1===d.occurrences);
  s=s.split(d.old_text).join(d.new_text);
  ck("exact_delta","after identity "+(i+1),eq(identityOf(s),d.after));
 }
 ck("exact_delta","full forward",s===controller);
 for(const [i,d]of [...delta.ordered_replacements].reverse().entries()){
  ck("exact_delta","inverse occurrence count "+(delta.ordered_replacements.length-i),s.split(d.new_text).length-1===d.occurrences);
  s=s.split(d.new_text).join(d.old_text);
  ck("exact_delta","inverse exact identity "+(delta.ordered_replacements.length-i),eq(identityOf(s),d.before));
 }
 ck("exact_delta","full inverse",s===base);
 function defs(s){const mm=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)(?:\(|:)/gm)];return mm.map((m,i)=>({name:m[1],text:s.slice(m.index,mm[i+1]?.index??s.length)}));}
 const bd=defs(base),cd=defs(controller),adapted=[];
 ck("declarations","64 retained",bd.length===64&&cd.length===64);
 for(let i=0;i<bd.length;i++){
  ck("declarations","order "+bd[i].name,bd[i].name===cd[i].name);
  const row=delta.declaration_partition[i],literal=bd[i].text===cd[i].text;
  ck("declarations","exact partition "+bd[i].name,row.name===bd[i].name&&row.literal===literal&&eq(row.before,identityOf(bd[i].text))&&eq(row.after,identityOf(cd[i].text)));
  if(!literal)adapted.push(bd[i].name);
 }
 ck("declarations","six declared adaptations",eq(adapted,["validate_legacy_copy_catalog","hydrate_providers","preflight","upload_package","preserve_initial_context","await_root_bindings"]));
 for(const name of ["api","observe_http_failure","network_allowed","live_claim","run_process","limit_child","assert_runtime_integrity","setup_runtime","assert_provider_integrity","build_imported_audit","check_target","direct_dependency_plan","resolve_direct_dependencies","root_binding_expected","root_file_creation_authority","read_root_binding","reserve_original","require_entry_budget","configure_deadline","run_cohort"]){
  ck("literal_guards",name,bd.find(x=>x.name===name).text===cd.find(x=>x.name===name).text);
 }
 const literalKeys=["schema","repository","branch","owner_anchor","launcher_identity","standard_object_catalog","runtime","checker","limits","allowed_axioms","audit_probe","publication_transport","repository_api_mutations","maximum_artifacts","root_binding_policy","root_binding_wait_seconds","root_binding_max_polls","global_source_entry_prefix","fresh_dependency_policy","unentered_original_admissions","never_enter_source_ids","legacy_unknown_source_ids","current_snapshots","preservation","cohort_budget_seconds","job_timeout_seconds","artifact_accounting"];
 for(const key of literalKeys)ck("literal_manifest",key,eq(m[key],bm[key]));
 ck("live_cardinality","wait10",cd.find(x=>x.name==="await_root_bindings").text.includes("len(INITIAL_PROVIDER_MODULES) != 10"));
 ck("live_cardinality","hydrate10",cd.find(x=>x.name==="hydrate_providers").text.includes("len(PROVIDER_PINS) != 10 or len(INITIAL_PROVIDER_MODULES) != 10"));
 ck("live_cardinality","hydrateMetadata10",cd.find(x=>x.name==="hydrate_providers").text.includes('"accepted": 10'));
 ck("live_cardinality","contextMetadata10",cd.find(x=>x.name==="preserve_initial_context").text.includes('"accepted_providers": 10'));
 ck("live_cardinality","inputMetadata10",cd.find(x=>x.name==="preflight").text.includes('"accepted": 10'));
 ck("live_cardinality","sourceAuthorityStill2",cd.find(x=>x.name==="root_file_creation_authority").text.includes("len(ids) > 2"));
 ck("source_selection","fixed exact order",eq(c.sources.map(x=>x.source_identity.git_blob),["4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3","bcc6e37845e38b79d19f76624d9a71be148ff7c9"]));
 ck("source_selection","audit3/4",eq(c.audit_vector,[3,4])&&eq(m.source_selection.inline_audit_vector,[3,4])&&eq(m.source_selection.imported_audit_vector,[3,4]));
 ck("source_selection","one selected edge",c.selected_target_dependencies.length===1&&c.selected_target_dependencies[0].consumer_index===2&&c.selected_target_dependencies[0].provider_index===1&&eq(c.selected_target_dependencies,g.selected_edges)&&eq(c.selected_target_dependencies,b.selected_edges));
 const protectedSet=new Set([...m.excluded_prior_source_ids,...m.never_enter_source_ids,...m.legacy_unknown_source_ids,...p.accepted_pairs.map(v=>v.source.git_blob)]);
 function strings(v,out=[]){if(typeof v==="string")out.push(v);else if(v&&typeof v==="object")for(const a of Object.values(v))strings(a,out);return out;}
 const oldSnapshotStrings=new Set(ctx.exclusion_authority_values.flatMap(v=>strings(v)));
 for(let i=0;i<2;i++){
  const x=c.sources[i],full=x.full_source_utf8,ns=[...full.matchAll(/^namespace\s+(\S+)\s*$/gm)].map(m=>m[1]),raw=[...full.matchAll(/^\s*#print\s+axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),audits=raw.map(n=>ns[0]+"."+n);
  ck("source_identity","full source"+i,eq(identityOf(full),x.source_identity));
  ck("source_identity","namespace"+i,ns.length===1&&ns[0]==="Agent107.FoldedTransducer.CarryParityFactor");
  ck("source_identity","literal imports"+i,eq([...full.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),x.imports));
  ck("source_identity","exact audits"+i,eq(audits,x.exact_ordered_audit_names)&&eq(audits,x.exact_ordered_imported_audit_names)&&raw.length===[3,4][i]);
  ck("source_identity","public endpoints"+i,x.audit_bindings.length===raw.length&&x.audit_bindings.every((a,j)=>a.declaration_visibility==="public"&&a.user_qualified_name===audits[j]&&a.qualified_name===audits[j]&&a.source_directive==="#print axioms "+raw[j]));
  const imp=["import "+x.module,"",...audits.flatMap(n=>["#print axioms "+n,""])].join("\n");
  ck("source_identity","imported script"+i,imp===x.imported_audit_source_utf8&&eq(identityOf(imp),x.imported_audit_source_identity));
  ck("source_identity","author script commands"+i,JSON.stringify(imp.split("\n").filter(Boolean))===JSON.stringify(ctx.author_audit_texts[i].split("\n").filter(Boolean)));
  ck("source_identity","fresh unprotected"+i,!protectedSet.has(x.source_identity.git_blob)&&!oldSnapshotStrings.has(x.source_identity.git_blob)&&!oldSnapshotStrings.has(x.source_identity.sha256));
  ck("source_identity","forbidden constructs absent"+i,!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(full)&&!/^\s*#(?:eval|reduce|check)\b/m.test(full));
  ck("source_identity","catalog topological index"+i,x.full_topological_sequence===i+1&&x.original_catalog_sequence===null&&x.native_entries_at_preparation===0&&x.predecessor===null);
  ck("source_identity","manifest vector"+i,eq(m.source_selection.source_order[i].source,x.source_identity)&&eq(m.source_selection.source_order[i].ordered_audits,audits)&&eq(m.source_selection.source_order[i].imports,x.imports));
  ck("source_identity","closed source gate"+i,x.source_review.status==="CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING"&&eq(x.source_review,ctx.source_reviews.sources[i]));
 }
 const nodes=new Map([...p.accepted_pairs,...c.sources.map(x=>({module:x.module,source:x.source_identity,object:null,imports:x.imports}))].map(x=>[x.module,x]));
 const need=new Set(),visiting=new Set(),done=new Set(),selected=new Set(c.sources.map(x=>x.module));
 function visit(mod){if(done.has(mod))return;ck("closure","no cycle "+mod,!visiting.has(mod));const n=nodes.get(mod);ck("closure","bound "+mod,!!n);visiting.add(mod);for(const a of n.imports.filter(x=>x.startsWith("P196.")))visit(a);visiting.delete(mod);done.add(mod);if(!selected.has(mod))need.add(mod);}
 visit(c.sources[1].module);
 ck("closure","10 exact copied required",need.size===10&&p.count===10&&g.required_copied_union===10&&c.actual_selected_required_union===10);
 ck("closure","12 total",done.size===12&&g.total_union_if_all_selected_FULL_PASS===12&&m.provider_policy.full_union_after_all_selected_PASS===12);
 ck("closure","no unused",p.unused_providers===0&&g.retained_unused===0&&c.retained_unused_providers===0);
 ck("closure","no old TablesChecks",!p.accepted_pairs.some(x=>x.module.includes("TablesChecks")||x.source.git_blob==="a5c788f968bbc0d3b77ac908a7276a69bf0a0727"));
 for(const row of q.checks)ck("qualified_copy",row.label,row.passed);
 for(const row of qn)ck("qualified_copy_negative",row.name,row.rejected);
 ck("qualified_copy","246 selected-copy predicates",q.count===246&&q.failed===0);
 ck("qualified_copy","20 negative fixtures",qn.length===20);
 const limit={per_process_seconds:1200,address_space_bytes:8589934592,threads:1,cohort_budget_seconds:19800,job_timeout_seconds:21600,artifact_controller_cap:15,artifact_total_cap:16,request_cap:750,entry_request_reserve:150,binding_wait_seconds:600,binding_max_polls:20,response_bytes:8388608};
 ck("finite_budget","unchanged hard caps",eq(b.limits,limit));
 ck("finite_budget","32 immutable GETs",eq(b.immutable_GETs,{source_catalog:1,provider_catalog:1,copy_authorities:7,standard_catalog:1,nonproject_probe_sources:2,copied_sources:10,copied_payloads:10,total:32}));
 ck("finite_budget","54/125 arithmetic",32+4+5+6+7===b.normal_all_PASS_GETs&&32+4+62+6+21===b.conservative_all_entered_GETs);
 ck("finite_budget","4/16/3 finite cases",b.outcome_masks.length===4&&b.stage_patterns.length===16&&b.cutoff_prefixes.length===3);
 for(let mask=0;mask<4;mask++){const a=[!!(mask&1),!!(mask&2)],entered=[true,a[0]],n=entered.filter(Boolean).length,r=b.outcome_masks[mask];ck("finite_budget","mask"+mask,r.mask===mask&&eq(r.pass_choices,a)&&eq(r.entered,entered)&&eq(r.effective_passes,[a[0],a[0]&&a[1]])&&r.entries===n&&r.project_native_processes_maximum===3*n&&r.controller_artifacts_maximum===3+2*n&&r.normal_GETs===44+5*n&&r.conservative_GETs===107+9*n);}
 for(let pattern=0;pattern<16;pattern++){const stages=[pattern%4,Math.floor(pattern/4)],entered=[true,stages[0]===3],n=entered.filter(Boolean).length,r=b.stage_patterns[pattern];ck("finite_budget","stage"+pattern,r.pattern===pattern&&eq(r.stages,stages)&&eq(r.entered,entered)&&r.project_processes===Math.min(stages[0]+1,3)+(entered[1]?Math.min(stages[1]+1,3):0)&&r.controller_artifacts===3+2*n&&r.normal_GETs===44+5*n&&r.conservative_GETs===107+9*n);}
 for(let n=0;n<3;n++){const r=b.cutoff_prefixes[n];ck("finite_budget","cutoff"+n,r.entered===n&&r.unentered===2-n&&r.project_processes_maximum===3*n&&r.controller_artifacts_maximum===3+2*n&&r.normal_GETs===44+5*n&&r.conservative_GETs===107+9*n);}
 ck("finite_budget","transport bound",b.transport_payloads.largest_RAW_GIT_bytes===2103728&&b.transport_payloads.conservative_largest_base64_JSON_response_bytes<8388608&&b.transport_payloads.foundation_decoding_limit===13922985);
 ck("typed_authority","31/31 and7",eq(f.positive_binding_field_counts,[31,31])&&eq(f.admission_field_names,["schema","repository","run_id","run_attempt","head","manifest","entries"]));
 ck("typed_authority","56 negatives",f.negative.length===56);
 for(const x of f.negative)ck("typed_authority",x.name,x.rejected);
 ck("typed_authority","template manifest and renderer",eq(t.prepared_manifest,identityOf(ctx.manifest_utf8))&&eq(t.renderer,identityOf(ctx.renderer)));
 ck("typed_authority","copiedDefs plan",t.bindings[0].exact_direct_project_dependency_plan[0].kind==="COPIED_EXACT_PROVIDER"&&t.bindings[0].exact_direct_project_dependency_plan[0].module==="P196.Agent107FoldedTransducer.Agent107TransducerDefs");
 ck("typed_authority","planned earlier parent",t.bindings[1].exact_direct_project_dependency_plan[0].kind==="PLANNED_EARLIER_FRESH_TARGET"&&t.bindings[1].exact_direct_project_dependency_plan[0].target_index===1&&!Object.hasOwn(t.bindings[1].exact_direct_project_dependency_plan[0],"object"));
 ck("typed_authority","semantics copied Lists plan",t.bindings[1].exact_direct_project_dependency_plan.length===2&&t.bindings[1].exact_direct_project_dependency_plan[1].kind==="COPIED_EXACT_PROVIDER"&&t.bindings[1].exact_direct_project_dependency_plan[1].module==="P196.OriginalForwardImage.TransducerLists");
 ck("freeze","three declared fields",eq(m.activation_policy.permitted_freeze_fields,["status","review_evidence.current_distinct_control_review","review_evidence.Root_freeze_review"]));
 ck("freeze","prepared only",m.status==="PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_CONTROL"&&m.review_evidence.current_distinct_control_review.status==="PENDING_ROOT_DISTINCT_CONTROL");
 ck("freeze","full status exact",m.activation_policy.required_frozen_status_literal==="ROOT_FROZEN_FOR_ONE_EXECUTION");
 ck("freeze","single ACTIVATE path",m.activation_policy.sole_added_activation_file===m.prefix+"/ACTIVATE.json"&&ctx.workflow.includes(m.prefix+"/ACTIVATE.json"));
 ck("freeze","workflow branch limits",ctx.workflow.includes("contents: read")&&ctx.workflow.includes("actions: read")&&ctx.workflow.includes("issues: read")&&ctx.workflow.includes("cancel-in-progress: false")&&ctx.workflow.includes("timeout-minutes: 360")&&!ctx.workflow.includes("contents: write"));
 ck("freeze","workflow exact job",ctx.workflow.includes("name: "+m.workflow_job_name));
 ck("freeze","action current10",ctx.action.includes("ten qualified Git-copied providers"));
 ck("separate_scope","held9a excluded",m.excluded_prior_source_ids.includes("9a24550d2de2a7721d012966a395d3d244a88d6b")&&t.held9a_not_selected===true);
 ck("separate_scope","currentpair protected",m.excluded_prior_source_ids.includes("1da8e621ef4539a14761c2170cda665835745d38")&&m.excluded_prior_source_ids.includes("eda26e97646a6d1f77c2c2c3af0a0022a7d1461b"));
 ck("preparation","zero author actions",m.preparation.native_processes===0&&m.preparation.object_payloads_acquired===0&&m.preparation.source_entry_claims===0&&m.preparation.ref_mutations===0&&f.repository_mutations===0&&f.native_processes===0);
 return{schema:"ORIGINAL196_CARRY_CURRENT10_AUTHOR_CHECKS_V1",status:"ALL_PASS",check_count:checks.length,topic_count:new Set(checks.map(x=>x.topic)).size,checks,negative_fixtures:qn.length+f.negative.length,controller_declarations:{total:64,literal:58,adapted},no_native_processes:true,no_accepted_replay:true,no_source_entry_or_ref_actions:true};
}
