function checkCount3InverseFibreCore(input, identityOf) {
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),checks=[],ck=(label,ok)=>{checks.push({label,passed:ok===true});if(ok!==true)throw Error(label);};
 const {base,base_identity,current,delta,config,base_catalog,catalog,base_provider_text,provider_text,manifest,budget,graph,renderer,templates,fixtures,expected_source_rows}=input;
 ck("base full identity",eq(identityOf(base),base_identity));ck("current full identity",eq(identityOf(current),delta.current));
 ck("exact nine spans",delta.spans.length===9&&delta.span_count===9);let rebuilt=base;
 for(const [i,s]of delta.spans.entries()){ck("span"+i+" before identity",eq(identityOf(s.before),s.before_identity));ck("span"+i+" after identity",eq(identityOf(s.after),s.after_identity));const at=rebuilt.indexOf(s.before);ck("span"+i+" unique stage offset",at===s.offset_characters&&rebuilt.indexOf(s.before,at+1)===-1);rebuilt=rebuilt.slice(0,at)+s.after+rebuilt.slice(at+s.before.length);}
 ck("complete forward equality",rebuilt===current);
 for(const s of delta.spans.slice().reverse()){ck("inverse "+s.index,rebuilt.slice(s.offset_characters,s.offset_characters+s.after.length)===s.after);rebuilt=rebuilt.slice(0,s.offset_characters)+s.before+rebuilt.slice(s.offset_characters+s.after.length);}
 ck("complete inverse equality",rebuilt===base);
 const decl=t=>{const a=Array.from(t.matchAll(/^(?:def|class) ([A-Za-z_]\w*)/gm),m=>({name:m[1],at:m.index}));return Object.fromEntries(a.map((e,i)=>[e.name,t.slice(e.at,a[i+1]?.at||t.length)]));};
 const oldD=decl(base),newD=decl(current);
 ck("same65 declaration names",Object.keys(oldD).length===65&&eq(Object.keys(oldD),Object.keys(newD)));
 for(const n of Object.keys(oldD))if(!["preflight","upload_package"].includes(n))ck("literal declaration "+n,oldD[n]===newD[n]);
 const oldSlug="original196-image449-two-source-minimal3-artifact-only";
 ck("artifact scope only",newD.upload_package===oldD.upload_package.replaceAll(oldSlug,config.slug));
 let expected=oldD.preflight;
 const vector=catalog.sources.map(r=>r.expected_audit_count),total=vector.reduce((a,b)=>a+b,0);
 for(const[a,b]of [["FRESH_IMAGE449_QUOTIENT_AND_DIRECT_OBSTRUCTION_EXACT_LEGACY_TWO_PLUS_ACCEPTED_FACTOR_NO_REPLAY",config.disposition],["Exact independent Image449 quotient and direct obstruction catalog","Exact independent count3 and inverse-fibre source catalog"],["Exactly the two fresh reviewed Image449 sources are selected","Exactly the two fresh reviewed count3 and inverse-fibre sources are selected"],['CATALOG["audit_vector"] != [3,5]','CATALOG["audit_vector"] != ['+vector.join(",")+']'],['"targets": 2, "inline_audits": 8, "imported_audits": 8,','"targets": 2, "inline_audits": '+total+', "imported_audits": '+total+',']]){ck("unique preflight scope field "+a,expected.indexOf(a)>=0&&expected.indexOf(a)===expected.lastIndexOf(a));expected=expected.replace(a,b);}
 ck("preflight only declared scope substitutions",newD.preflight===expected);
 const raw=(t,n)=>{const r=new RegExp(n+" = json\\.loads\\(r'''([\\s\\S]*?)'''\\)").exec(t);if(!r)throw Error(n);return r[1];};
 for(const n of ["PROVIDER_SPECS","COPY_AUTHORITIES","COPY_RUNTIME","FACTOR_PROVIDER","FACTOR_EVIDENCE_PINS","FACTOR_TRANSPORT_CONTROLLER"])ck("literal runtime/provider constant "+n,raw(base,n)===raw(current,n));
 ck("literal complete provider bytes",provider_text===base_provider_text);const providers=JSON.parse(provider_text),all=[...providers.accepted_pairs,...providers.compiled_proof_providers];
 ck("exact3/no donor count",providers.count===3&&all.length===3&&providers.accepted_pairs.length===2&&providers.compiled_proof_providers.length===1&&!providers.donors.length&&!providers.native_inline_providers.length);
 ck("source rows exactly adopted",eq(catalog.sources,expected_source_rows));
 ck("fixed count3 first",catalog.sources[0].source_identity.git_blob==="d5aa2fbf5ee81716b538f9458dbfbfc3e457a5a1"&&vector[0]===5);
 ck("Std-only second",eq(catalog.sources[1].imports,["Std"]));
 ck("only accepted factor first",eq(catalog.sources[0].imports,["P196.OriginalCountObserver.CarryParityFactor"]));
 const specs=JSON.parse(raw(current,"TARGET_SPECS")),available=new Set(all.map(p=>p.module));
 ck("source vector2",specs.length===2&&catalog.source_count===2);
 for(const [i,r]of catalog.sources.entries()){
  const s=specs[i];ck("source"+i+" full byte identity",eq(identityOf(r.full_source_utf8),r.source_identity));
  ck("source"+i+" module and source",r.module===s.module&&eq(r.source_identity,s.source));
  ck("source"+i+" exact imports",eq(r.imports,s.imports)&&eq(Array.from(r.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm),m=>m[1]),r.imports));
  ck("source"+i+" copied closure",r.imports.filter(n=>n.startsWith("P196.")).every(n=>available.has(n)));
  ck("source"+i+" original path",r.relative_source===r.module.replaceAll(".","/")+".lean"&&r.full_topological_sequence===i+1&&r.original_catalog_sequence===null&&r.predecessor===null);
  const dirs=Array.from(r.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm),m=>m[1]);
  ck("source"+i+" literal ordered directives",eq(dirs,r.literal_audit_directives)&&dirs.length===vector[i]);
  ck("source"+i+" specification audits",eq(s.audits,r.exact_ordered_audit_names)&&eq(s.type_checks,r.imported_type_check_names)&&eq(r.exact_ordered_imported_audit_names,s.audits));
  ck("source"+i+" all public audits",r.audit_bindings.length===vector[i]&&r.audit_bindings.every(b=>b.declaration_visibility==="public")&&r.imported_api_bindings.length===0);
  const lines=["import "+r.module,""];for(const b of r.audit_bindings){if(r.imported_type_check_names.includes(b.qualified_name))lines.push("#check @"+b.qualified_name);lines.push("#print axioms "+b.qualified_name,"");}
  ck("source"+i+" imported audit full literal",lines.join("\n")===r.imported_audit_source_utf8&&eq(identityOf(r.imported_audit_source_utf8),r.imported_audit_source_identity));
  ck("source"+i+" exact scoped statement",s.verification_scope===r.verification_scope&&s.proof_claim===r.proof_claim&&s.predecessor===null);
  ck("source"+i+" closed peer/native pending",r.source_review.status==="CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING"&&r.native_entries_at_preparation===0);
  ck("source"+i+" forbidden constructs absent",!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(r.full_source_utf8)&&!/^\s*#(?:eval|reduce|check)\b/m.test(r.full_source_utf8));
 }
 ck("zero selected edges",eq(catalog.selected_target_dependencies,[])&&eq(graph.selected_edges,[])&&eq(manifest.source_selection.selected_target_dependencies,[]));
 ck("audit vectors exact",eq(catalog.audit_vector,vector)&&eq(manifest.source_selection.inline_audit_vector,vector)&&eq(manifest.source_selection.imported_audit_vector,vector));
 ck("provider graph exact",eq(graph.copied_edges,providers.project_edges)&&graph.required_copied_union===3);
 ck("complete unions3to5",catalog.actual_selected_required_union===3&&catalog.retained_unused_providers===0&&catalog.total_union_after_all_selected_PASS===5);
 ck("manifest binds full current controller",eq(manifest.controller_identity,identityOf(current)));
 ck("manifest binds literal provider",eq(manifest.provider_catalog,identityOf(provider_text)));
 ck("fresh namespace",manifest.prefix===config.prefix&&manifest.claim_marker===config.claim_marker&&!current.includes(oldSlug));
 ck("freeze remains inert",manifest.status==="PREPARED_INACTIVE_REQUIRES_DISTINCT_ROOT_CONTROL");
 ck("prior source protection",base_catalog.sources.every(s=>manifest.excluded_prior_source_ids.includes(s.source_identity.git_blob)));
 ck("selected source not protected",catalog.sources.every(s=>!manifest.excluded_prior_source_ids.includes(s.source_identity.git_blob)));
 ck("runtime limits",eq(manifest.limits,{address_space_bytes:8589934592,per_process_seconds:1200,threads:1}));
 ck("budget constants",budget.copy_count===3&&budget.source_count===2&&budget.immutable_GETs.total===15&&budget.actual_run_metadata_GETs.total===4&&budget.binding_wait_GETs.normal_total===5&&budget.binding_wait_GETs.maximum_total===62);
 ck("budget4masks16stages3cutoffs",budget.outcome_masks.length===4&&budget.stage_patterns.length===16&&budget.cutoff_prefixes.length===3);
 for(let mask=0;mask<4;mask++){const r=budget.outcome_masks[mask];ck("mask"+mask,r.mask===mask&&eq(r.pass_choices,[!!(mask&1),!!(mask&2)])&&eq(r.entered,[true,true])&&r.entries===2&&r.controller_artifacts_maximum===7&&r.normal_GETs===37&&r.conservative_GETs===108);}
 for(let pattern=0;pattern<16;pattern++){const stages=[pattern%4,Math.floor(pattern/4)],r=budget.stage_patterns[pattern],processes=stages.reduce((n,s)=>n+Math.min(s+1,3),0);ck("stage"+pattern,r.pattern===pattern&&eq(r.stages,stages)&&r.project_processes===processes&&r.controller_artifacts===7&&r.normal_GETs===37&&r.conservative_GETs===108);}
 for(let n=0;n<3;n++){const r=budget.cutoff_prefixes[n],arts=3+2*n;ck("cutoff"+n,r.entered===n&&r.unentered===2-n&&r.project_processes_maximum===3*n&&r.controller_artifacts_maximum===arts&&r.normal_GETs===15+4+5+3*n+arts&&r.conservative_GETs===15+4+62+3*n+3*arts);}
 ck("budget hard caps unchanged",budget.limits.request_cap===750&&budget.limits.entry_request_reserve===150&&budget.limits.artifact_controller_cap===15&&budget.limits.artifact_total_cap===16);
 ck("renderer exact current ordered hashes",catalog.sources.every(r=>renderer.includes(r.source_identity.git_blob))&&!renderer.includes(oldSlug));
 ck("typed bindings31/31",eq(fixtures.positive_binding_field_counts,[31,31]));
 ck("literal seven-field admission",eq(fixtures.admission_field_names,["schema","repository","run_id","run_attempt","head","manifest","entries"]));
 ck("typed independent direct plans",eq(fixtures.direct_dependency_plan_kinds,[["COPIED_EXACT_PROVIDER"],[]]));
 ck("typed negatives all reject",fixtures.negative.length===56&&fixtures.negative.every(r=>r.rejected===true));
 ck("templates exact sources",eq(templates.bindings.map(b=>b.source),catalog.sources.map(r=>r.source_identity)));
 return{schema:"ORIGINAL196_COUNT3_INVERSE_FIBRE_CORE_STATIC_CHECKS_V1",status:"ALL_PASS",count:checks.length,checks,declaration_partition:{base:65,current:65,literal:63,adapted:["preflight","upload_package"]},native_processes:0,binary_acquisitions:0,source_claims:0,ref_mutations:0};
}