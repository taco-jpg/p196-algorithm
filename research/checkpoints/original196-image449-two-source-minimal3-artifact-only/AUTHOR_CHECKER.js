// Complete inert text/JSON assembly checks. This is not a Python or Lean execution.
function checkImage449Envelope(x,identityOf) {
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),checks=[];
 const ck=(topic,label,test)=>{checks.push({topic,label,passed:test===true});if(test!==true)throw Error(topic+": "+label);};
 const {controller:s,basis:old,minimal_controller:min,delta:d,catalog:C,providers:P,manifest:M,graph:G,budget:B,templates:T,fixtures:F}=x;
 const decls=t=>{const ms=[...t.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)(?:\(|:)/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],t.slice(m.index,i+1<ms.length?ms[i+1].index:t.length)]));};
 const a=decls(old),b=decls(s);
 ck("delta","exact executed basis identity",eq(identityOf(old),d.basis));
 ck("delta","exact new controller identity",eq(identityOf(s),d.current)&&eq(d.current,M.controller_identity));
 let forward=old;
 for(const q of d.spans){ck("delta","before "+q.index,eq(identityOf(forward),q.before));ck("delta","occurrence "+q.index,forward.split(q.old_utf8).length-1===q.occurrences);forward=forward.split(q.old_utf8).join(q.new_utf8);ck("delta","after "+q.index,eq(identityOf(forward),q.after));}
 ck("delta","all thirteen groups",d.spans.length===13&&forward===s);
 for(const q of [...d.spans].reverse()){ck("delta","inverse occurrence "+q.index,forward.split(q.new_utf8).length-1===q.occurrences);forward=forward.split(q.new_utf8).join(q.old_utf8);}
 ck("delta","exact inverse",forward===old);
 ck("declarations","65 identical declaration names",eq(Object.keys(a),Object.keys(b))&&Object.keys(a).length===65);
 const changed=["validate_legacy_copy_catalog","hydrate_providers","preflight","upload_package","preserve_initial_context","await_root_bindings"];
 for(const n of Object.keys(a))ck("declarations",n,changed.includes(n)?a[n]!==b[n]:a[n]===b[n]);
 let validator=decls(min).validate_legacy_copy_catalog;
 for(const q of d.minimal_legacy_validator_local_changes){ck("legacy reuse","unique local change "+q.old_utf8.slice(0,40),validator.split(q.old_utf8).length===2);validator=validator.replace(q.old_utf8,q.new_utf8);}
 ck("legacy reuse","exact successful minimal2 validator join",validator===b.validate_legacy_copy_catalog);
 ck("legacy reuse","unchanged accepted factor function",a.validate_accepted_factor===b.validate_accepted_factor);
 ck("legacy reuse","bounded decompression present",b.hydrate_providers.includes('decoder.decompress(payload, transport["maximum_decoded_bytes"])')&&b.hydrate_providers.includes("not decoder.eof")&&b.hydrate_providers.includes("decoder.unused_data or decoder.unconsumed_tail"));
 ck("legacy reuse","context exactly three",b.hydrate_providers.includes("len(PROVIDER_PINS) != 3")&&b.await_root_bindings.includes("len(INITIAL_PROVIDER_MODULES) != 3"));
 ck("sources","exact source count",C.source_count===2&&C.sources.length===2);
 const sourceOrder=["34e8cd7bd95fe8e7196968bf8ef1e61c319d7545","edc12135a0c1f8452ca63e717840a561e29d4426"];
 ck("sources","exact selected order",eq(C.sources.map(t=>t.source_identity.git_blob),sourceOrder));
 const specs=JSON.parse(s.match(/TARGET_SPECS = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
 const prior=JSON.parse("["+old.match(/^EXCLUDED_PRIOR_SOURCES = \((.*)\)$/m)[1]+"]");
 ck("sources","exact protected additions",eq(M.excluded_prior_source_ids,[...prior,"4352d49a986003e9fe1dab52714233109faf099a","3909b7a1d8a2e90fd84dc0aa376965aa60342407"]));
 const all=[...P.accepted_pairs,...P.compiled_proof_providers],mods=new Map(all.map(p=>[p.module,p]));
 let names=[];
 for(let i=0;i<2;i++){
  const t=C.sources[i],sp=specs[i];
  ck("sources","full exact source "+i,eq(identityOf(t.full_source_utf8),t.source_identity));
  ck("sources","literal source imports "+i,eq([...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),t.imports));
  ck("sources","exact source path "+i,t.relative_source===t.module.replaceAll(".","/")+".lean");
  ck("sources","native zero "+i,t.native_entries_at_preparation===0&&t.predecessor===null&&t.original_catalog_sequence===null&&t.full_topological_sequence===i+1);
  ck("sources","fresh entry kind "+i,t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION");
  ck("sources","unstripped forbidden construct scan "+i,!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8)&&!/^\s*#(?:eval|reduce|check)\b/m.test(t.full_source_utf8));
  ck("sources","not in consumed set "+i,!M.excluded_prior_source_ids.includes(t.source_identity.git_blob)&&!M.never_enter_source_ids.includes(t.source_identity.git_blob)&&!M.legacy_unknown_source_ids.includes(t.source_identity.git_blob));
  ck("sources","specification "+i,eq(sp,{module:t.module,source:t.source_identity,imports:t.imports,audits:t.exact_ordered_audit_names,type_checks:t.imported_type_check_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:null}));
  ck("audits","literal inline list "+i,eq([...t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(m=>m[1]),t.literal_audit_directives));
  ck("audits","exact counts "+i,t.expected_audit_count===[3,5][i]&&t.expected_imported_audit_count===[3,5][i]&&t.audit_bindings.length===[3,5][i]);
  ck("audits","only public bindings "+i,t.audit_bindings.every(z=>z.declaration_visibility==="public"));
  ck("audits","imported order "+i,eq(t.exact_ordered_imported_audit_names,t.exact_ordered_audit_names)&&eq(t.audit_bindings.map(z=>z.qualified_name),t.exact_ordered_audit_names));
  const lines=["import "+t.module,""];for(const z of t.audit_bindings){ck("audits","public identity "+z.qualified_name,z.qualified_name===z.user_qualified_name);if(t.imported_type_check_names.includes(z.qualified_name)){ck("audits","public type check "+z.qualified_name,z.type_check_command==="#check @"+z.qualified_name);lines.push(z.type_check_command);}lines.push("#print axioms "+z.qualified_name,"");}
  const audit=lines.join("\n");ck("audits","exact runtime builder "+i,audit===t.imported_audit_source_utf8&&eq(identityOf(audit),t.imported_audit_source_identity));
  ck("audits","type-check vector "+i,t.imported_type_check_names.length===[3,0][i]);
  ck("sources","distinct closed review "+i,t.source_review.status==="CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING"&&typeof t.source_review.PEER.git_blob==="string");
  ck("graph","no selected import "+i,t.imports.every(m=>!m.startsWith("P196.")||mods.has(m)));names.push(...t.exact_ordered_audit_names);
 }
 ck("audits","ordered vector",eq(C.audit_vector,[3,5])&&eq(C.ordered_inline_audits,names)&&eq(C.ordered_imported_audits,names));
 ck("graph","source independence",C.selected_target_dependencies.length===0&&G.selected_edges.length===0);
 ck("graph","exact Std-only first import",eq(C.sources[0].imports,["Std"]));
 ck("graph","exact factor-only second import",eq(C.sources[1].imports,["P196.OriginalCountObserver.CarryParityFactor"]));
 const used=new Set();function visit(m){if(used.has(m))return;const p=mods.get(m);ck("graph","closed required module "+m,!!p);used.add(m);for(const q of p.imports)if(q.startsWith("P196."))visit(q);}
 for(const t of C.sources)for(const m of t.imports)if(m.startsWith("P196."))visit(m);
 ck("graph","minimal exact copied union",used.size===3&&mods.size===3&&all.every(p=>used.has(p.module))&&P.unused_providers===0&&G.required_copied_union===3);
 const entered=new Set();for(const p of all){ck("graph","topological copy "+p.module,p.imports.every(m=>!m.startsWith("P196.")||entered.has(m)));entered.add(p.module);}
 ck("graph","edge counts",G.copied_edges.length===2&&G.selected_to_copied_edges.length===1&&G.total_union_if_all_selected_FULL_PASS===5);
 ck("manifest","exact prepared status",M.status==="PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_CONTROL");
 for(const [field,key]of [["controller_identity","controller"],["source_catalog","catalog"],["provider_catalog","providers"],["launcher_identity","launcher"],["action_identity","action"],["workflow_identity","workflow"]])ck("manifest","identity "+field,eq(M[field],identityOf(x.texts[key])));
 for(const field of ["runtime","checker","limits","allowed_axioms","audit_probe","publication_transport","repository_api_mutations","maximum_artifacts","root_binding_policy","root_binding_wait_seconds","root_binding_max_polls","global_source_entry_prefix","fresh_dependency_policy","unentered_original_admissions","never_enter_source_ids","legacy_unknown_source_ids","current_snapshots","preservation","cohort_budget_seconds","job_timeout_seconds","artifact_accounting"])ck("manifest","unchanged gate "+field,eq(M[field],x.base_manifest[field]));
 ck("manifest","exact source selection",eq(M.source_selection.source_order.map(t=>t.source),C.sources.map(t=>t.source_identity))&&eq(M.source_selection.inline_audit_vector,[3,5]));
 ck("manifest","no current control credit",M.review_evidence.current_distinct_control_review.status==="PENDING_ROOT_DISTINCT_CONTROL");
 ck("manifest","three freeze fields",eq(M.activation_policy.permitted_freeze_fields,["status","review_evidence.current_distinct_control_review","review_evidence.Root_freeze_review"]));
 ck("budget","immutable request sum",Object.entries(B.immutable_GETs).filter(([k])=>k!=="total").reduce((n,[,v])=>n+v,0)===15);
 ck("budget","normal request sum",15+4+5+6+7===B.normal_all_PASS_GETs&&B.normal_all_PASS_GETs===37);
 ck("budget","conservative request sum",15+4+62+6+21===B.conservative_all_entered_GETs&&B.conservative_all_entered_GETs===108);
 ck("budget","request caps",B.limits.request_cap===750&&B.limits.entry_request_reserve===150&&B.conservative_all_entered_GETs<600);
 ck("budget","outcome masks",B.outcome_masks.length===4&&new Set(B.outcome_masks.map(z=>z.mask)).size===4);
 for(const z of B.outcome_masks)ck("budget","mask "+z.mask,z.entered.every(Boolean)&&z.entries===2&&z.project_native_processes_maximum===6&&z.normal_GETs===37&&z.conservative_GETs===108);
 ck("budget","stage pattern count",B.stage_patterns.length===16);
 for(const z of B.stage_patterns)ck("budget","stage "+z.pattern,z.project_processes===z.stages.reduce((n,v)=>n+Math.min(v+1,3),0)&&z.project_processes<=6&&z.controller_artifacts===7&&z.conservative_GETs===108);
 for(const z of B.cutoff_prefixes)ck("budget","cutoff "+z.entered,z.normal_GETs===27+5*z.entered&&z.conservative_GETs===90+9*z.entered&&z.project_processes_maximum===3*z.entered);
 ck("budget","object/source/payload sums",B.transport_payloads.total_source_bytes===224640&&B.transport_payloads.total_payload_bytes===5121657&&B.transport_payloads.total_exact_decoded_object_bytes===14421280);
 ck("budget","Foundation bounded decode",B.transport_payloads.foundation_expected_raw_bytes===13922984&&B.transport_payloads.foundation_decoding_limit===13922985);
 ck("budget","transport JSON bound",B.transport_payloads.conservative_largest_base64_JSON_response_bytes<B.transport_payloads.maximum_JSON_response_bytes&&B.transport_payloads.largest_RAW_GIT_bytes===360240);
 ck("typed authority","56 negatives",F.negative.length===56&&F.negative.every(z=>z.rejected===true));
 ck("typed authority","31-field bindings",eq(F.positive_binding_field_counts,[31,31]));
 ck("typed authority","seven-field admission",eq(F.admission_field_names,["schema","repository","run_id","run_attempt","head","manifest","entries"]));
 ck("typed authority","exact empty/factor plans",eq(F.direct_dependency_plan_kinds,[[],["COPIED_EXACT_PROVIDER"]]));
 ck("typed authority","template identity",eq(T.prepared_manifest,identityOf(x.texts.manifest))&&eq(T.renderer,identityOf(x.texts.renderer)));
 for(let i=0;i<2;i++)ck("typed authority","template selected source "+i,eq(T.bindings[i].source,C.sources[i].source_identity)&&T.bindings[i].path===M.global_source_entry_prefix+"/"+C.sources[i].source_identity.git_blob+".json");
 ck("workflow","inert ACTIVATE-only trigger",x.texts.workflow.includes(M.activation_policy.sole_added_activation_file)&&!x.texts.workflow.includes("workflow_dispatch")&&x.texts.workflow.includes("cancel-in-progress: false"));
 ck("workflow","read-only permissions",x.texts.workflow.includes("contents: read")&&x.texts.workflow.includes("actions: read")&&x.texts.workflow.includes("issues: read")&&!x.texts.workflow.includes("contents: write"));
 ck("workflow","unchanged launcher",x.texts.launcher===x.base_launcher);
 ck("qualification","60 legacy checks",x.legacy_checks.count===60&&x.legacy_checks.checks.every(z=>z.passed));
 ck("qualification","68 factor checks",x.factor_checks.count===68&&x.factor_checks.checks.every(z=>z.passed));
 ck("qualification","30 factor negatives",x.factor_negatives.negative_count===30&&x.factor_negatives.all_rejected===true);
 return {schema:"B581_IMAGE449_TWO_ENVELOPE_AUTHOR_CHECKS_V1",status:"ALL_STATIC_CHECKS_PASS",count:checks.length,checks,topics:[...new Set(checks.map(z=>z.topic))],Python_execution:false,Lean_execution:false,native_processes:0,network_calls:0,source_entries:0,qualification:"Source/control text assembly and synthetic fixtures only. Original native/copy qualification comes solely from the exact retained receipts. Root distinct CONTROL and freeze remain required."};
}