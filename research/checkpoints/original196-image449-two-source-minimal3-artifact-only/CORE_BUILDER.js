function buildImage449Core() {
  const H=(0,eval)(load("hashFactorySource")), clone=x=>JSON.parse(JSON.stringify(x)), J=x=>JSON.stringify(x,null,2)+"\n";
  const put=(k,v)=>{const t=typeof v==="string"?v:J(v);store(k+"Text",t);store(k+"Id",H.id(t));if(typeof v!=="string")store(k,v);return H.id(t);};
  const oldSlug="original196-carry-semantics-obstruction-two-source-current11-artifact-only";
  const slug="original196-image449-two-source-minimal3-artifact-only";
  const config={slug,prefix:"research/checkpoints/"+slug,marker:"ORIGINAL196_IMAGE449_TWO_SOURCE_MINIMAL3_ARTIFACT_ONLY_HOSTED_RESERVED",workflowPath:".github/workflows/"+slug+".yml",jobName:"Original196 Image449 quotient and direct obstruction minimal3 artifact-only",disposition:"FRESH_IMAGE449_QUOTIENT_AND_DIRECT_OBSTRUCTION_EXACT_LEGACY_TWO_PLUS_ACCEPTED_FACTOR_NO_REPLAY"};
  store("image449Config",config);
  const oldP=load("carryNextProviders"), P=clone(load("image449MinimalLegacyProviders")), F=clone(oldP.compiled_proof_providers[0]);
  P.schema="ORIGINAL196_MINIMAL_LEGACY_TWO_PLUS_CARRY_FACTOR_COPY_CATALOG_V1";
  P.count=3;P.compiled_proof_providers=[F];P.topological_order.push(F.module);
  P.project_edges.push(...F.imports.filter(x=>x.startsWith("P196.")).map(x=>({module:F.module,dependency:x})));
  P.required_union=3;P.source_bytes+=F.source.bytes;P.object_bytes+=F.object.bytes;
  P.accepted_factor_evidence=clone(oldP.accepted_factor_evidence);
  P.qualification="The two legacy source/object/import/runtime/carrier tuples and complete executed minimal2 validator are reused literally. The current11 canonical qualifications are preserved as historical evidence below; no separate_official_object_checker=false is promoted and no legacy replay is performed. The third provider is the exact original CarryParityFactor FULL PASS object with its successful one-time transport and physical raw readback. Fresh subjects retain compile, same-object official checker and imported audits.";
  P.preserved_current11_qualification={basis_catalog:load("carryNextProvidersId"),canonical_catalog:oldP.authorities.current_provider_catalog,canonical_provider_records:clone(oldP.canonical_provider_records.slice(0,2)),original_qualified_receipts:clone(oldP.original_first_eight_qualified_receipts.slice(0,2)),qualification:"Historical exact qualifications and invocation counters retained without modification; operative two-copy validation reuses the successful minimal2 retiming628/original77 route."};
  P.transport_policy.raw_git_count=2;P.transport_policy.bounded_zlib_git_count=1;
  P.transport_policy.factor_exact_transport=F.exact_transport_receipt;P.transport_policy.factor_full_binary_readback=F.full_binary_readback;
  put("image449Providers",P);
  const qa=load("image449QuotientAPI"), da=load("image449API");
  const sources=[qa.subject,da.subject];
  const audits=[
    ["quotient_data_bounded","transition_congruent","final_congruent"].map(n=>"P196.OriginalCountObserver.Image449Quotient."+n),
    ["seed_is_original196","two_original_rows","one_equal_counted_signature","terminal_is_original_bad","no_safe_direct_image449_signature_factor"].map(n=>"Agent107.FoldedTransducer.DirectImage449CarryObstruction."+n)
  ];
  const reviews=[
    {status:"CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING",author:load("image449QuotientAuthorId"),complete_API:load("image449QuotientAPIId"),INDEX:load("image449QuotientIndexId"),PEER:load("image449QuotientPeerId"),complete_peer_API:load("image449QuotientPeerAPIId"),peer_INDEX:null,qualification:"Root independently reviewed the unchanged Std-only quotient. No separate peer INDEX is supplied; exact full peer and API are bound. Source native entries remain zero."},
    {status:"CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING",author:load("image449AuthorId"),complete_API:load("image449APIId"),mandatory_API_route:load("image449AuthorRouteId"),INDEX:load("image449AuthorIndexId"),PEER:load("image449PeerId"),complete_peer_API:load("image449PeerAPIId"),mandatory_peer_API_route:load("image449PeerAPIRouteId"),peer_INDEX:load("image449ClosedPeerIndexId"),qualification:"B581 completed the distinct unchanged whole-source/API review, 1957 checks across 15 topics. No quotient or carry-semantics import and no native entry."}
  ];
  const claims=[
    "Exact finite transition and terminal-mask congruence from the fixed 481-state table to its 449-state quotient, including the arbitrary-Nat-letter default. No physical-image completeness, safety, CountEscape, minimality or literal196 conclusion.",
    "No seed-containing predicate closed under admissible original physical steps and safe against original Bad can factor through this exact direct Image449, firstNonNine, full carry8, pair-count and center signature. The finite count2 alias path is not a literal196 orbit or a statement about all finite observers."
  ];
  const targets=sources.map((src,i)=>{
    if(H.id(src.full_text).git_blob!==src.identity.git_blob)throw Error("source identity");
    const names=audits[i],types=i===0?names.slice():[];
    const bindings=names.map(n=>({declaration_visibility:"public",user_qualified_name:n,qualified_name:n,source_directive:"#print axioms "+n.split(".").pop(),...(i===0?{type_check_command:"#check @"+n}:{})}));
    const lines=["import "+src.module,""];for(const b of bindings){if(types.includes(b.qualified_name))lines.push(b.type_check_command);lines.push("#print axioms "+b.qualified_name,"");}
    const audit=lines.join("\n");
    const t={module:src.module,source_identity:src.identity,relative_source:src.module.replaceAll(".","/")+".lean",full_source_utf8:src.full_text,imports:i===0?["Std"]:[F.module],exact_ordered_audit_names:names,exact_ordered_imported_audit_names:names.slice(),expected_audit_count:names.length,expected_imported_audit_count:names.length,audit_bindings:bindings,literal_audit_directives:bindings.map(b=>b.source_directive),imported_api_bindings:[],imported_type_check_names:types,imported_audit_source_utf8:audit,imported_audit_source_identity:H.id(audit),author_imported_audit_identity:i===0?{bytes:497,sha256:"f314aa671bccd5ff2fa9083b095b7a32e15557293718ec293b2aabd38c705ac5",git_blob:"d7b8d25d2f95825647eefff4ec7905ae68a544a3"}:da.audit.identity,audit_template_qualification:"The unchanged executed runtime builder emits #check @ for requested public type checks and one blank line after EACH #print axioms. The separately preserved author audit has the same endpoint order; runtime bytes are bound here.",verification_scope:"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS",proof_claim:claims[i],predecessor:null,original_catalog_sequence:null,full_topological_sequence:i+1,native_entries_at_preparation:0,entry_kind:"FRESH_ORIGINAL_FIRST_COMPILATION",source_review:reviews[i]};
    put("image449Target"+(i+1)+"Source",src.full_text);put("image449Target"+(i+1)+"Audit",audit);return t;
  });
  const C={schema:"FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1",status:"PREPARED_TWO_DISTINCT_SOURCE_REVIEWS_CLOSED_NATIVE_PENDING",source_count:2,sources:targets,copied_context_count:3,actual_selected_required_union:3,retained_unused_providers:0,total_union_after_all_selected_PASS:5,accepted_closure_roots:[F.module],audit_vector:[3,5],ordered_inline_audits:audits.flat(),ordered_imported_audits:audits.flat(),selected_target_dependencies:[],exact_project_imports:targets.map(t=>({module:t.module,imports:t.imports})),p196_impossibility_claims:0,inherited_provider_catalog_qualification:P.qualification,prior_executed_scope:{manifest:load("image449TwoBaseExecutedManifestId"),controller:load("carryNextControllerId"),adoption:load("image449TwoExecutedAdoptionId"),sources:load("carryNextSources").sources.map(s=>s.source_identity),status:"BOTH_FULL_PASS_COPY_OR_HISTORY_ONLY_NO_REPLAY"},separate_current_minimal2_scope_unmodified:true,held9a_not_selected:true,accepted_factor_not_selected:clone(load("carryNextSources").accepted_factor_not_selected),independent_targets:true};
  put("image449Sources",C);
  put("image449SourceReviews",{schema:"B581_IMAGE449_TWO_SOURCE_REVIEWS_V1",status:"BOTH_DISTINCT_SOURCE_REVIEWS_CLOSED_NATIVE_PENDING",sources:targets.map(t=>({module:t.module,source:t.source_identity,review:t.source_review,imports:t.imports,audits:t.exact_ordered_audit_names})),source_edits:0,native_entries:0,control_roles:{author:"B581",distinct_reviewer:"Root"},mathematical_reviews_not_control_reviews:true});
  const base=load("carryNextControllerText"),minimal=load("image449MinimalLegacyControllerText");let current=base;const spans=[];
  function replace(label,a,b,n=1){const count=current.split(a).length-1;if(count!==n||a===b)throw Error("replacement "+label+" count "+count);const before=H.id(current);current=current.split(a).join(b);spans.push({index:spans.length+1,label,occurrences:n,old_utf8:a,new_utf8:b,before,after:H.id(current)});}
  function decls(t){const m=[...t.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)(?:\(|:)/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],t.slice(x.index,i+1<m.length?m[i+1].index:t.length)]));}
  const bd=decls(base),md=decls(minimal);
  const doc=base.match(/^#![^\n]*\n("""[\s\S]*?""")/)[1];
  replace("scope docstring",doc,'"""Two independent fresh Image449 sources over exact Foundation/Defs plus the accepted carry factor.\nSOURCE_ONLY_REVIEW_REQUIRED. Root alone freezes, activates and creates original source bindings.\nThe two legacy pairs reuse the executed minimal2 validator; the accepted factor is copied without replay.\nThe Std-only quotient and direct count2 obstruction have no selected-target dependency edge.\nHistorical legacy provider qualifications remain literal.\n"""');
  replace("inert prefix and artifact namespace",oldSlug,slug,current.split(oldSlug).length-1);
  const oldMarker="ORIGINAL196_CARRY_SEMANTICS_OBSTRUCTION_TWO_SOURCE_CURRENT11_ARTIFACT_ONLY_HOSTED_RESERVED";
  replace("claim marker",oldMarker,config.marker);
  const oldTargets=current.match(/^TARGET_SOURCES = .+$/m)[0];replace("fresh exact source tuple",oldTargets,'TARGET_SOURCES = ('+targets.map(t=>JSON.stringify(t.source_identity.git_blob)).join(", ")+')');
  const oldExcluded=current.match(/^EXCLUDED_PRIOR_SOURCES = .+$/m)[0];
  const excluded=JSON.parse("["+oldExcluded.slice(oldExcluded.indexOf("(")+1,-1)+"]");
  for(const t of load("carryNextSources").sources)if(!excluded.includes(t.source_identity.git_blob))excluded.push(t.source_identity.git_blob);
  replace("protect accepted previous selected sources",oldExcluded,"EXCLUDED_PRIOR_SOURCES = ("+excluded.map(x=>JSON.stringify(x)).join(", ")+")");store("image449Excluded",excluded);
  function assignment(name,value){const re=new RegExp("^"+name+" = json\\.loads\\(r'''[\\s\\S]*?'''\\)","m");const a=current.match(re)?.[0];if(!a)throw Error("assignment "+name);replace(name,a,name+" = json.loads(r'''"+JSON.stringify(value,null,2)+"''')");}
  const specs=targets.map(t=>({module:t.module,source:t.source_identity,imports:t.imports,audits:t.exact_ordered_audit_names,type_checks:t.imported_type_check_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:t.predecessor}));
  assignment("TARGET_SPECS",specs);assignment("PROVIDER_SPECS",P.accepted_pairs);assignment("COPY_AUTHORITIES",P.authorities);
  let v=md.validate_legacy_copy_catalog;
  const vchanges=[
    ['"ORIGINAL196_EXACT_LEGACY_COPY_CATALOG_V1"','"'+P.schema+'"'],
    ['PROVIDERS["count"] != 2','PROVIDERS["count"] != 3'],
    ['PROVIDERS["compiled_proof_providers"] != []','PROVIDERS["compiled_proof_providers"] != [FACTOR_PROVIDER]'],
    ['PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS]','PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS] + [FACTOR_PROVIDER["module"]]'],
    ['PROVIDERS["required_union"] != 2','PROVIDERS["required_union"] != 3'],
    ['Only the exact two accepted Git-copied source/object pairs are selected','Only the exact legacy two pairs and accepted carry factor are copied'],
    ['PROVIDERS["project_edges"] != edges','PROVIDERS["project_edges"] != edges + [{"module": FACTOR_PROVIDER["module"], "dependency": d} for d in FACTOR_PROVIDER["imports"]]'],
    ['    return available\n','    validate_accepted_factor(available)\n    available.add(FACTOR_PROVIDER["module"])\n    return available\n']
  ];
  for(const[a,b]of vchanges){if(v.split(a).length!==2)throw Error("validator local span");v=v.replace(a,b);}
  replace("whole minimal2 validator plus unchanged accepted-factor join",bd.validate_legacy_copy_catalog,v);
  let hy=bd.hydrate_providers;
  const oldBlock=hy.slice(hy.indexOf('            {"kind": "EXACT_CURRENT9074621_QUALIFIED_COPY"'),hy.indexOf('    provider = FACTOR_PROVIDER'));
  const minBlock=md.hydrate_providers.slice(md.hydrate_providers.indexOf('            {"kind": "EXACT_RETIMING628_ACCEPTED_COPY"'),md.hydrate_providers.indexOf('    if len(PROVIDER_PINS)'));
  hy=hy.replace(oldBlock,minBlock).replaceAll('!= 11','!= 3').replace('Exact ten current providers plus accepted carry factor are incomplete','Exact legacy two providers plus accepted carry factor are incomplete').replace("ORIGINAL196_CURRENT_TEN_PLUS_CARRY_FACTOR_CONTEXT_V1","ORIGINAL196_MINIMAL_TWO_PLUS_CARRY_FACTOR_CONTEXT_V1").replace('"accepted": 10','"accepted": 2');
  replace("legacy hydration provenance and copied count",bd.hydrate_providers,hy);
  let pre=bd.preflight;
  for(const[a,b]of [
    ["FRESH_REPAIRED_SEMANTICS_AND_INDEPENDENT_OBSTRUCTION_ACCEPTED_FACTOR_COPY_NO_REPLAY",config.disposition],
    ["Exact repaired semantics and independent obstruction catalog","Exact independent Image449 quotient and direct obstruction catalog"],
    ["Exact first-ten current-provider and accepted carry-factor copy catalog","Exact legacy two-provider and accepted carry-factor copy catalog"],
    ["Exactly the two fresh reviewed original196 carry sources are selected","Exactly the two fresh reviewed Image449 sources are selected"],
    ['CATALOG["audit_vector"] != [4,5]','CATALOG["audit_vector"] != [3,5]'],
    ['"inline_audits": 9, "imported_audits": 9','"inline_audits": 8, "imported_audits": 8'],
    ['"accepted": 10','"accepted": 2']
  ]){if(pre.split(a).length!==2)throw Error("preflight local");pre=pre.replace(a,b);}
  replace("preflight exact scope and audit cardinality",bd.preflight,pre);
  replace("initial context descriptor",bd.preserve_initial_context,bd.preserve_initial_context.replace("EXACT_CURRENT_TEN_PLUS_CARRY_ORIGINAL196_COPY_ONLY_REFERENCE","EXACT_MINIMAL_TWO_PLUS_CARRY_ORIGINAL196_COPY_ONLY_REFERENCE").replace('"accepted_providers": 10','"accepted_providers": 2'));
  replace("Root binding exact context cardinality",bd.await_root_bindings,bd.await_root_bindings.replace('len(INITIAL_PROVIDER_MODULES) != 11','len(INITIAL_PROVIDER_MODULES) != 3'));
  let inverse=current;for(const r of [...spans].reverse()){if(inverse.split(r.new_utf8).length-1!==r.occurrences)throw Error("inverse occurrences");inverse=inverse.split(r.new_utf8).join(r.old_utf8);}
  if(inverse!==base)throw Error("controller inverse");
  const cd=decls(current),comparisons=Object.keys(bd).map(n=>({name:n,unchanged:bd[n]===cd[n],old:H.id(bd[n]),current:H.id(cd[n])}));
  if(Object.keys(cd).length!==65||comparisons.filter(r=>!r.unchanged).length!==6)throw Error("declaration delta");
  put("image449Controller",current);
  put("image449ControllerDelta",{schema:"B581_IMAGE449_MINIMAL3_EXACT_CONTROLLER_DELTA_V1",basis:load("carryNextControllerId"),basis_actual_manifest:load("image449TwoBaseExecutedManifestId"),basis_actual_adoption:load("image449TwoExecutedAdoptionId"),minimal_legacy_controller:load("image449MinimalLegacyControllerId"),minimal_legacy_manifest:load("image449MinimalLegacyManifestId"),minimal_legacy_adoption:load("image449MinimalLegacyAdoptionId"),current:H.id(current),spans,declaration_comparisons:comparisons,exact_inverse_restores_executed_basis:true,minimal_legacy_validator_local_changes:vchanges.map(([a,b])=>({old_utf8:a,new_utf8:b})),unchanged_accepted_factor_validator:H.id(bd.validate_accepted_factor),no_execution:true});
  return {controller:H.id(current),providers:H.id(load("image449ProvidersText")),sources:H.id(load("image449SourcesText")),spans:spans.length,declarations:comparisons.length,changed:comparisons.filter(r=>!r.unchanged).map(r=>r.name)};
}