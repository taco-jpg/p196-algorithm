// Pure-JS static control review. This performs no Python, Lean, object acquisition, endpoint request or ref action.
function reviewCarryIndependentTwo(ctx, identityOf) {
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const checks=[],ck=(topic,label,test)=>{checks.push({topic,label,passed:test===true});if(test!==true)throw Error(topic+": "+label);};
 const {base,controller,delta,manifest:m,base_manifest:bm,catalog:c,providers:p,base_providers:bp,graph:g,budget:b,templates:t,typed_fixtures:f,factor_checks:fc,factor_negatives:fn}=ctx;
 ck("delta","base identity",eq(identityOf(base),delta.base));ck("delta","current identity",eq(identityOf(controller),delta.current));
 let x=base;
 for(const [i,d]of delta.ordered_replacements.entries()){
  ck("delta","before "+i,eq(identityOf(x),d.before));ck("delta","occurrences "+i,x.split(d.old_text).length-1===d.occurrences);
  x=x.split(d.old_text).join(d.new_text);ck("delta","after "+i,eq(identityOf(x),d.after));
 }
 ck("delta","full forward",x===controller);
 for(const [i,d]of [...delta.ordered_replacements].reverse().entries()){
  ck("delta","inverse occurrences "+i,x.split(d.new_text).length-1===d.occurrences);
  x=x.split(d.new_text).join(d.old_text);ck("delta","inverse identity "+i,eq(identityOf(x),d.before));
 }
 ck("delta","full inverse",x===base);ck("delta","thirteen groups",delta.ordered_replacements.length===13);
 function defs(s){const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)(?:\(|:)/gm)];return ms.map((v,i)=>({name:v[1],text:s.slice(v.index,ms[i+1]?.index??s.length)}));}
 const bd=defs(base),cd=defs(controller),byBase=new Map(bd.map(v=>[v.name,v.text])),byCurrent=new Map(cd.map(v=>[v.name,v.text]));
 ck("declarations","64 to65",bd.length===64&&cd.length===65);
 ck("declarations","retained order",eq(cd.filter(v=>byBase.has(v.name)).map(v=>v.name),bd.map(v=>v.name)));
 const changed=[],added=[];
 for(const [i,v]of cd.entries()){
  const old=byBase.get(v.name),status=old===undefined?"ADDED":old===v.text?"LITERAL_UNCHANGED":"CHANGED",row=delta.declaration_partition[i];
  ck("declarations",v.name,row.name===v.name&&row.status===status&&eq(row.identity,identityOf(v.text))&&eq(row.base_identity,old===undefined?null:identityOf(old)));
  if(status==="ADDED")added.push(v.name);else if(status==="CHANGED")changed.push(v.name);
 }
 ck("declarations","only one new helper",eq(added,["validate_accepted_factor"]));
 ck("declarations","six adaptations",eq(changed,["validate_legacy_copy_catalog","hydrate_providers","preflight","upload_package","preserve_initial_context","await_root_bindings"]));
 for(const name of ["api","observe_http_failure","network_allowed","live_claim","run_process","limit_child","assert_runtime_integrity","setup_runtime","assert_provider_integrity","install_provider","build_imported_audit","check_target","direct_dependency_plan","resolve_direct_dependencies","root_binding_expected","root_file_creation_authority","read_root_binding","reserve_original","require_entry_budget","configure_deadline","run_cohort"]){
  ck("literal_guards",name,byBase.get(name)===byCurrent.get(name));
 }
 const unchangedManifest=["schema","repository","branch","owner_anchor","launcher_identity","standard_object_catalog","runtime","checker","limits","allowed_axioms","audit_probe","publication_transport","repository_api_mutations","maximum_artifacts","root_binding_policy","root_binding_wait_seconds","root_binding_max_polls","global_source_entry_prefix","fresh_dependency_policy","unentered_original_admissions","never_enter_source_ids","legacy_unknown_source_ids","current_snapshots","preservation","cohort_budget_seconds","job_timeout_seconds","artifact_accounting"];
 for(const key of unchangedManifest)ck("literal_manifest",key,eq(m[key],bm[key]));
 ck("protected_history","original pair appended",eq(m.excluded_prior_source_ids,[...bm.excluded_prior_source_ids,"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3","bcc6e37845e38b79d19f76624d9a71be148ff7c9"]));
 ck("live_cardinality","binding wait eleven",byCurrent.get("await_root_bindings").includes("len(INITIAL_PROVIDER_MODULES) != 11")&&!byCurrent.get("await_root_bindings").includes("len(INITIAL_PROVIDER_MODULES) != 10"));
 ck("live_cardinality","hydrate eleven",byCurrent.get("hydrate_providers").includes("len(PROVIDER_PINS) != 11 or len(INITIAL_PROVIDER_MODULES) != 11"));
 ck("live_cardinality","original factor context",byCurrent.get("preserve_initial_context").includes('"accepted_providers": 10, "original_FULL_PASS_providers": 1'));
 ck("live_cardinality","two bindings remain",byCurrent.get("root_file_creation_authority").includes("len(ids) > 2"));
 const literalProvider=["accepted_pairs","native_inline_providers","donors","authorities","canonical_provider_records","original_first_eight_qualified_receipts","runtime","standard_roots","unused_providers"];
 for(const key of literalProvider)ck("legacy_qualification",key,eq(p[key],bp[key]));
 ck("legacy_qualification","ten legacy plus one factor",p.count===11&&p.accepted_pairs.length===10&&p.compiled_proof_providers.length===1);
 const factor=p.compiled_proof_providers[0],copied=[...p.accepted_pairs,factor],cm=new Map(copied.map(v=>[v.module,v]));
 ck("legacy_qualification","factor exact",eq(factor,ctx.factor_provider));
 ck("legacy_qualification","no unused context",p.unused_providers===0&&p.required_union===11);
 ck("legacy_qualification","metadata full first10",eq(p.topological_order,[...bp.topological_order,factor.module])&&eq(p.project_edges,[...bp.project_edges,...factor.imports.map(dependency=>({module:factor.module,dependency}))]));
 ck("factor_qualification","all actual evidence checks",fc.status==="ALL_PASS"&&fc.count===68&&fc.checks.every(x=>x.passed));
 ck("factor_qualification","semantic negatives",fn.all_rejected===true&&fn.negative_count===30&&fn.negative.every(x=>x.rejected));
 ck("factor_qualification","metadata embedded",eq(p.accepted_factor_evidence,ctx.factor_evidence));
 ck("source_selection","exact new order",eq(c.sources.map(t=>t.source_identity.git_blob),["4352d49a986003e9fe1dab52714233109faf099a","3909b7a1d8a2e90fd84dc0aa376965aa60342407"]));
 ck("source_selection","two independent",c.source_count===2&&c.sources.length===2&&eq(c.selected_target_dependencies,[])&&eq(g.selected_edges,[])&&eq(b.selected_edges,[])&&eq(m.source_selection.selected_target_dependencies,[]));
 ck("source_selection","audit4/5",eq(c.audit_vector,[4,5])&&eq(m.source_selection.inline_audit_vector,[4,5])&&eq(m.source_selection.imported_audit_vector,[4,5]));
 const protectedSet=new Set([...m.excluded_prior_source_ids,...m.never_enter_source_ids,...m.legacy_unknown_source_ids,...copied.map(v=>v.source.git_blob)]);
 const allAudits=[];
 for(const [i,s]of c.sources.entries()){
  ck("source_exact","identity"+i,eq(identityOf(s.full_source_utf8),s.source_identity));
  ck("source_exact","fresh"+i,!protectedSet.has(s.source_identity.git_blob)&&s.native_entries_at_preparation===0);
  const imports=[...s.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  ck("source_exact","imports"+i,eq(imports,s.imports)&&imports.every(n=>!n.startsWith("P196.")||cm.has(n)));
  ck("source_exact","no source peer dependency"+i,!imports.includes(c.sources[1-i].module));
  ck("source_exact","path"+i,s.relative_source===s.module.replaceAll(".","/")+".lean");
  ck("source_exact","sequence"+i,s.full_topological_sequence===i+1&&s.original_catalog_sequence===null);
  const raw=[...s.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(v=>v[1]);
  ck("source_exact","literal directives"+i,eq(raw,s.literal_audit_directives)&&raw.length===[4,5][i]);
  ck("source_exact","audit names"+i,eq(s.exact_ordered_audit_names,s.exact_ordered_imported_audit_names)&&s.audit_bindings.every((a,j)=>a.declaration_visibility==="public"&&a.user_qualified_name===s.exact_ordered_audit_names[j]&&a.qualified_name===a.user_qualified_name&&a.source_directive===raw[j]));
  const lines=["import "+s.module,""];
  for(const a of s.audit_bindings){if(s.imported_type_check_names.includes(a.qualified_name)){ck("source_exact","public typecheck"+a.qualified_name,a.type_check_command==="#check @"+a.qualified_name);lines.push(a.type_check_command);}lines.push("#print axioms "+a.qualified_name,"");}
  const script=lines.join("\n");
  ck("source_exact","runtime audit bytes"+i,script===s.imported_audit_source_utf8&&eq(identityOf(script),s.imported_audit_source_identity));
  ck("source_exact","audit counters"+i,s.expected_audit_count===[4,5][i]&&s.expected_imported_audit_count===[4,5][i]&&eq(s.imported_api_bindings,[]));
  ck("source_exact","no forbidden construct"+i,!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(s.full_source_utf8)&&!/^\s*#(?:eval|reduce|check)\b/m.test(s.full_source_utf8));
  ck("source_exact","closed distinct peer"+i,s.source_review.status.startsWith("CLOSED_DISTINCT"));
  allAudits.push(...s.exact_ordered_audit_names);
 }
 ck("source_exact","nine ordered audits",allAudits.length===9&&eq(c.ordered_inline_audits,allAudits)&&eq(c.ordered_imported_audits,allAudits));
 const ready=new Set();for(const v of copied){ck("graph","copied closed "+v.module,v.imports.every(n=>!n.startsWith("P196.")||ready.has(n)));ready.add(v.module);}
 const required=new Set();function visit(n){if(required.has(n))return;const p=cm.get(n);if(!p)throw Error("Unbound dependency "+n);required.add(n);for(const j of p.imports)if(j.startsWith("P196."))visit(j);}
 for(const s of c.sources)for(const n of s.imports)if(n.startsWith("P196."))visit(n);
 ck("graph","exact required union",required.size===11&&[...ready].every(n=>required.has(n)));
 ck("graph","copied identities",eq(g.copied_nodes,copied.map(v=>({module:v.module,source:v.source,object:v.object,imports:v.imports})))&&eq(g.copied_edges,p.project_edges));
 ck("graph","13 nodes15 edges",g.copied_count===11&&g.selected_nodes.length===2&&g.copied_edges.length===12&&c.sources.reduce((n,s)=>n+s.imports.filter(i=>i.startsWith("P196.")).length,0)===3&&g.total_union_if_all_selected_FULL_PASS===13);
 ck("graph","current variant",ready.has("P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA")&&!ready.has("P196.OriginalForwardImage.FiniteNFA")&&!ready.has("P196.OriginalForwardImage.Recognizer"));
 for(const [i,s]of c.sources.entries()){const plan=s.imports.filter(n=>n.startsWith("P196.")).map(n=>({kind:"COPIED_EXACT_PROVIDER",module:n,source:cm.get(n).source,object:cm.get(n).object}));ck("typed_authority","literal dependency plan"+i,eq(t.bindings[i].exact_direct_project_dependency_plan,plan)&&t.bindings[i].path===m.global_source_entry_prefix+"/"+s.source_identity.git_blob+".json");}
 ck("typed_authority","31 fields",eq(f.positive_binding_field_counts,[31,31])&&t.binding_field_count===31);
 ck("typed_authority","seven fields",eq(f.admission_field_names,["schema","repository","run_id","run_attempt","head","manifest","entries"])&&t.admission_manifest_key==="manifest");
 ck("typed_authority","56 negatives",f.negative.length===56&&f.negative.every(x=>x.rejected));
 ck("typed_authority","no selected parent",t.selected_parent_edges===0&&f.selected_parent_edges===0&&f.direct_dependency_plan_kinds.flat().every(x=>x==="COPIED_EXACT_PROVIDER"));
 ck("budget","34 immutable GETs",b.immutable_GETs.total===34&&b.immutable_GETs.copied_sources===11&&b.immutable_GETs.copied_payloads===11);
 ck("budget","all four outcome masks",b.outcome_masks.length===4&&b.outcome_masks.every(r=>eq(r.entered,[true,true])&&r.entries===2&&r.normal_GETs===56&&r.conservative_GETs===127));
 ck("budget","all sixteen stage patterns",b.stage_patterns.length===16);
 for(const [i,r]of b.stage_patterns.entries())ck("budget","stage pattern"+i,r.pattern===i&&eq(r.stages,[i%4,Math.floor(i/4)])&&eq(r.entered,[true,true])&&r.project_processes===r.stages.reduce((a,z)=>a+Math.min(z+1,3),0)&&r.controller_artifacts===7&&r.normal_GETs===56&&r.conservative_GETs===127);
 for(const [i,r]of b.cutoff_prefixes.entries())ck("budget","cutoff"+i,r.entered===i&&r.unentered===2-i&&r.project_processes_maximum===3*i&&r.controller_artifacts_maximum===3+2*i&&r.normal_GETs===46+5*i&&r.conservative_GETs===109+9*i);
 ck("budget","request and artifact caps",b.normal_all_PASS_GETs===56&&b.conservative_all_entered_GETs===127&&b.limits.request_cap===750&&b.limits.entry_request_reserve===150&&b.artifacts.total_maximum===8&&b.limits.artifact_total_cap===16);
 ck("budget","exact copy sums",p.source_bytes===copied.reduce((n,v)=>n+v.source.bytes,0)&&p.object_bytes===copied.reduce((n,v)=>n+v.object.bytes,0)&&b.transport_payloads.total_source_bytes===p.source_bytes&&b.transport_payloads.total_exact_decoded_object_bytes===p.object_bytes&&b.transport_payloads.total_payload_bytes===copied.reduce((n,v)=>n+v.transport.payload.bytes,0));
 ck("freeze","prepared only",m.status==="PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_CONTROL"&&m.review_evidence.current_distinct_control_review.status==="PENDING_ROOT_DISTINCT_CONTROL");
 ck("freeze","three permitted fields",eq(m.activation_policy.permitted_freeze_fields,["status","review_evidence.current_distinct_control_review","review_evidence.Root_freeze_review"]));
 ck("freeze","ACTIVATE-only",m.activation_policy.sole_added_activation_file===m.prefix+"/ACTIVATE.json"&&ctx.workflow.includes(m.prefix+"/ACTIVATE.json")&&ctx.workflow.includes("cancel-in-progress: false"));
 ck("freeze","read-only workflow",ctx.workflow.includes("contents: read")&&ctx.workflow.includes("actions: read")&&ctx.workflow.includes("issues: read")&&!ctx.workflow.includes("contents: write"));
 ck("freeze","exact job",ctx.workflow.includes("name: "+m.workflow_job_name)&&ctx.action.includes("name: "+m.workflow_job_name));
 ck("freeze","exact current identities",eq(identityOf(controller),m.controller_identity)&&eq(identityOf(ctx.catalog_text),m.source_catalog)&&eq(identityOf(ctx.providers_text),m.provider_catalog)&&eq(identityOf(ctx.renderer),m.root_binding_details.typed_renderer));
 ck("preparation","zero actions",m.preparation.native_processes===0&&m.preparation.object_payloads_acquired===0&&m.preparation.source_entry_claims===0&&m.preparation.ref_mutations===0&&f.repository_mutations===0&&f.connector_create_file_calls===0);
 return{schema:"B581_CARRY_CURRENT11_TWO_AUTHOR_CHECKS_V1",status:"ALL_PASS",count:checks.length,topics:new Set(checks.map(x=>x.topic)).size,checks,controller_declarations:{total:65,literal:58,adapted:changed,added},negative_fixture_count:86,qualification:"Pure-JS full-text/metadata checks only. Actual source/native proof acceptance remains entirely separate."};
}