// DATA-only source/type/byte verifier. Never loads or executes Lean or a model.
function verifyFifthSource(files, H) {
  const checks = [];
  function ok(id, pass, detail) {
    const row = { check: id, passed: Boolean(pass) };
    if (detail !== undefined) row.detail = detail;
    checks.push(row);
    if (!pass) throw new Error("DATA check failed: " + id);
  }
  function read(path) {
    ok("body_present:" + path, typeof files[path] === "string");
    return files[path];
  }
  const j = path => JSON.parse(read(path));
  const eq = (a,b) => H.canon(a) === H.canon(b);
  const pin = raw => H.pins(raw);
  const contract = j("CURRENT_ENDPOINT_CONTRACT.json");
  const source = read(contract.source_file), audit = read(contract.audit_file);
  const old = j("pending/Pruning/CURRENT_ENDPOINT_CONTRACT.json");
  const types = j("PUBLIC_TYPES.json"), delta = j("PUBLIC_TYPE_DELTA.json");
  ok("source_fixed", pin(source).bytes === 35935 && pin(source).sha256 === "80181fa617107aec798e75da3085a183b3a7bdb1b03073e7e2c1fda22fafc7b7");
  ok("audit_fixed", pin(audit).bytes === 8276 && pin(audit).sha256 === "766c6317529d295aed36bf0f8972da80b79152f817675e93e26a843cda488c90");
  ok("contract_source", pin(source).bytes === contract.source_bytes && pin(source).sha256 === contract.source_sha256 && pin(source).git_blob_sha1 === contract.source_git_blob_sha1);
  ok("contract_audit", pin(audit).bytes === contract.audit_bytes && pin(audit).sha256 === contract.audit_sha256 && pin(audit).git_blob_sha1 === contract.audit_git_blob_sha1);
  const name = contract.endpoint.split(".").pop();
  ok("public_complete_source_type", source.includes("theorem " + name + contract.literal_type + " := by"));
  ok("public_complete_audit_type", audit.includes("example" + contract.audit_literal_type + " :="));
  ok("literal_type_pins", pin(contract.literal_type).sha256 === contract.literal_type_sha256 && pin(contract.audit_literal_type).sha256 === contract.audit_literal_type_sha256);
  ok("exact_original_telescope", contract.public_telescope === old.public_telescope && types.public_telescope === old.public_telescope);
  ok("public_17_14_five", contract.original_binders === 17 && contract.original_premises === 14 && contract.conclusion_implications === 5 && contract.additional_public_premises === 0);
  ok("leading_LF_preserved", contract.literal_type.startsWith("\n") && contract.audit_literal_type.startsWith("\n"));
  const cut = text => { const i=text.indexOf("\n    (\n"); ok("conclusion_delimiter_" + checks.length,i>0); return {lead:text.slice(0,i),conclusion:text.slice(i)}; };
  const os=cut(old.literal_type), oa=cut(old.audit_literal_type);
  ok("old_source_conclusion_exact", os.conclusion === delta.old_source_conclusion);
  ok("old_literal_audit_conclusion_exact", oa.conclusion === delta.old_expanded_audit_conclusion);
  ok("source_type_construction", contract.literal_type === os.lead + "\n    (" + os.conclusion + "\n    ) ∧\n" + delta.new_conjunct);
  ok("audit_type_construction", contract.audit_literal_type === oa.lead + "\n    (" + oa.conclusion + "\n    ) ∧\n" + delta.new_conjunct);
  ok("public_types_record", types.source_type === contract.literal_type && types.audit_literal_type === contract.audit_literal_type && delta.public_telescope === old.public_telescope);
  ok("exact_full_declaration", contract.full_declaration === "theorem " + name + contract.literal_type);
  const imports = source.split("\n").filter(s=>s.startsWith("import "));
  ok("single_pending_import", eq(imports, ["import " + old.module]));
  ok("audit_import", audit.startsWith("import " + contract.module + "\n"));
  ok("source_print_count", source.split("\n").filter(s=>s.startsWith("#print axioms ")).length === 1);
  ok("audit_print_count", audit.split("\n").filter(s=>s.startsWith("#print axioms ")).length === 1);
  ok("no_escape_syntax", !/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source));
  ok("unchanged_options", source.includes("set_option maxRecDepth 1024\nset_option maxHeartbeats 8000000") && source.includes("set_option autoImplicit false\nset_option Elab.async false"));
  function decl(text, name) {
    const start=text.indexOf("private theorem " + name);
    ok("declaration_found:" + name + ":" + checks.length,start>=0);
    const rel=text.slice(start+1).search(/\n(?:private theorem|theorem|\/--|#print axioms|end )/);
    return text.slice(start,rel<0?undefined:start+1+rel).trimEnd()+"\n";
  }
  const copies=j("COPIED_PRIVATE_SPANS.json");
  ok("sixteen_exact_copies",copies.count===16 && copies.spans.length===16);
  for (const row of copies.spans) {
    const provider=read(row.provider_file), body=row.body;
    const oi=provider.indexOf(body), ni=source.indexOf(body);
    ok("copy_pin:" + row.name,eq(pin(body),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1}));
    ok("copy_provider:" + row.name,eq(pin(provider),row.provider));
    ok("copy_exact_unique:" + row.name,oi>=0 && ni>=0 && provider.indexOf(body,oi+1)<0 && source.indexOf(body,ni+1)<0);
    ok("copy_offsets:" + row.name,pin(provider.slice(0,oi)).bytes===row.source_utf8_offset && pin(source.slice(0,ni)).bytes===row.target_utf8_offset);
    ok("copy_declaration:" + row.name,decl(provider,row.name)===body && decl(source,row.name)===body);
    if (row.also_accepted_fourteen) {
      const a=row.also_accepted_fourteen, accepted=read(a.file), ai=accepted.indexOf(body);
      ok("accepted_copy:" + row.name,ai>=0 && pin(accepted.slice(0,ai)).bytes===a.utf8_offset && pin(accepted).sha256===a.sha256);
    }
  }
  const adaptations=j("INCOMING_ADAPTATIONS.json");
  const origin=read(adaptations.provider_file);
  ok("adaptation_provider",eq(pin(origin),adaptations.provider));
  ok("two_adaptations_nine_groups",adaptations.adaptations.length===2 && adaptations.adaptations.reduce((n,r)=>n+r.groups.length,0)===9);
  for(const row of adaptations.adaptations) {
    const base=decl(origin,row.prior); let current=base;
    for(const [i,g] of row.groups.entries()) {
      ok("forward_unique:" + row.name + ":" + i,current.split(g.before).length===2);
      current=current.replace(g.before,g.after);
    }
    ok("forward_complete:" + row.name,decl(source,row.name)===current);
    let inverse=current;
    for(const [i,g] of [...row.groups].reverse().entries()) {
      ok("inverse_unique:" + row.name + ":" + i,inverse.split(g.after).length===2);
      inverse=inverse.replace(g.after,g.before);
    }
    ok("inverse_complete:" + row.name,inverse===base);
  }
  const apis=j("API_BINDINGS.json").headers;
  ok("ten_primary_headers",apis.length===10);
  for(const row of apis) {
    const provider=read(row.file), i=provider.indexOf(row.header);
    ok("API_provider:" + row.name,eq(pin(provider),row.provider));
    ok("API_exact_header:" + row.name,i>=0 && pin(provider.slice(0,i)).bytes===row.utf8_offset && pin(row.header).sha256===row.sha256);
    ok("API_exact_name:" + row.name,["theorem ","def "].some(prefix => row.header.startsWith(prefix+row.name) && [" ","\n","(","{",":"].includes(row.header.charAt(prefix.length+row.name.length))));
  }
  const manifestRaw=read("authority/accepted_imports50.json"), manifest=JSON.parse(manifestRaw);
  ok("entire_accepted_manifest_exact",pin(manifestRaw).bytes===404267 && pin(manifestRaw).sha256==="c5ec103e5aad38791da7334dd22b0c47903c314d96afef91c49084f5ca1eab8b");
  const indexRaw=read("authority/ACCEPTED50_IDENTITY_INDEX.json"), index=JSON.parse(indexRaw);
  ok("entire_accepted_identity_index_exact",pin(indexRaw).bytes===330651 && pin(indexRaw).sha256==="c8de92d64c5317c3867b0f8d43ba087eb794b15d09c8056f2a5020945e340ec7");
  ok("fifty_exact_inputs",manifest.imports.length===50 && index.imports.length===50 && new Set(manifest.imports.map(r=>r.module)).size===50);
  for(const row of manifest.imports) {
    const match=index.imports.find(r=>r.module===row.module);
    ok("accepted_source:" + row.module,!!match && match.source.bytes===row.source.bytes && match.source.sha256===row.source.sha256);
    ok("accepted_object:" + row.module,!!match && match.object.bytes===row.object.bytes && match.object.sha256===row.object.sha256);
    ok("accepted_imports:" + row.module,!!match && eq(match.imports,row.imports));
    ok("accepted_authority_present:" + row.module,!!row.original_acceptance && typeof row.original_acceptance==="object");
  }
  const thirdModule="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn";
  const closure=j("EXACT_SOURCE_CLOSURE.json"), priorClosure=j("pending/Pruning/EXACT_SOURCE_CLOSURE.json");
  const manifestGraph=Object.fromEntries(manifest.imports.map(row=>[row.module,row.imports]));
  ok("accepted_graph_exact",eq(closure.accepted_graph,{...priorClosure.accepted_graph,[thirdModule]:priorClosure.pending_graph[thirdModule]}) && eq(priorClosure.accepted_graph,manifestGraph));
  ok("old_graph_retained",Object.entries(priorClosure.graph).every(([m,i])=>eq(closure.graph[m],i)));
  ok("target_only_new_edge",eq(closure.target_graph,{[contract.module]:[old.module]}));
  ok("pending_graph_exact",eq(closure.pending_graph,Object.fromEntries(Object.entries({...priorClosure.pending_graph,...priorClosure.target_graph}).filter(([m])=>m!==thirdModule))));
  ok("whole_graph_composition",eq(closure.graph,{...closure.accepted_graph,...closure.pending_graph,...closure.target_graph}));
  const nodes=Object.keys(closure.graph), order=closure.topological_order;let pe=0,se=0;
  ok("fifty_four_distinct_nodes",nodes.length===54 && new Set(order).size===54 && order.length===54);
  for(const module of nodes) {
    ok("topological_member:" + module,order.includes(module));
    for(const imported of closure.graph[module]) {
      if(nodes.includes(imported)) {
        pe++;
        ok("topological_edge:" + module + ":" + imported,order.indexOf(imported)<order.indexOf(module));
      } else {
        se++;
        ok("standard_edge:" + module + ":" + imported,imported==="Std");
      }
    }
  }
  ok("exact_closure_counts",pe===90 && se===5 && closure.total_nodes===54 && closure.project_edges===90 && closure.standard_edges===5 && closure.accepted_inputs===51 && closure.pending_inputs===2 && closure.new_modules===1 && closure.endpoints===1);
  const deps=j("PENDING_DEPENDENCIES.json").dependencies;
  ok("two_pending_dependencies",deps.length===2 && new Set(deps.map(d=>d.module)).size===2);
  for(const dep of deps) {
    const src=read(dep.source.file), au=read(dep.audit.file), rr=read(dep.genuine_source_review.file), review=JSON.parse(rr);
    ok("pending_source:" + dep.module,pin(src).bytes===dep.source.bytes && pin(src).sha256===dep.source.sha256 && pin(src).git_blob_sha1===dep.source.git_blob_sha1);
    ok("pending_audit:" + dep.module,pin(au).bytes===dep.audit.bytes && pin(au).sha256===dep.audit.sha256 && pin(au).git_blob_sha1===dep.audit.git_blob_sha1);
    ok("pending_review_pin:" + dep.module,pin(rr).bytes===dep.genuine_source_review.bytes && pin(rr).sha256===dep.genuine_source_review.sha256);
    ok("genuine_pending_review_schema:" + dep.module,review.schema===1 && review.status==="PASS_UNCOMPILED" && review.candidate.commit===dep.source_commit && review.source.sha256===dep.source.sha256 && review.audit.sha256===dep.audit.sha256);
    ok("genuine_pending_review_full_type:" + dep.module,review.original_binders===17 && review.original_premises===14 && review.conclusion_implications===5 && typeof review.full_type==="string" && typeof review.full_literal_type==="string" && review.exact_source_scope.new_modules===1 && review.exact_source_scope.endpoints===1);
    ok("pending_no_object_or_native:" + dep.module,dep.native_acceptance===null && dep.object===null && review.native_acceptance===null && review.new_object===null);
    const expected=closure.pending_graph[dep.module];
    ok("pending_actual_import:" + dep.module,eq(src.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7)),expected));
  }
  const oldPending=j("pending/Pruning/PENDING_DEPENDENCIES.json");
  const supplement=j("pending/Pruning/CURRENT_DEPENDENCY_REVIEW_SUPPLEMENT.json");
  ok("historical_fourth_null_preserved",oldPending.dependencies[1].genuine_source_review===null && supplement.historical_metadata_unchanged===true && supplement.historical_fourth_review===null);
  ok("current_fourth_join_separate",deps.find(d=>d.module.endsWith("FourteenFourthColumn")).genuine_source_review.commit===supplement.fourth.review_commit && deps.find(d=>d.module.endsWith("FourteenFourthColumn")).source.sha256===supplement.fourth.source.sha256);
  const current=j("CURRENT_SOURCE_STATUS.json");
  ok("current_no_execution_or_acceptance",current.independent_source_review===null && current.native_acceptance===null && current.new_object===null && current.model_executions===0 && current.Lean_executions===0);
  ok("current_scope",current.accepted_inputs===51 && current.pending_inputs===2 && current.new_modules===1 && current.endpoints===1);
  const inputs51=j("authority/accepted_source_inputs51.json");
  const resolution=j("NATIVE_ADMISSION_RESOLUTION.json");
  const admissionRaw=read("authority/Third_ROOT_NATIVE_ACCEPTANCE.json"), admission=JSON.parse(admissionRaw);
  ok("genuine_third_admission_whole_pin",pin(admissionRaw).bytes===22137 && pin(admissionRaw).sha256==="0f88c45f5b780062bbf9b389d4494a45d088ead7b0811030ec3cd84e5e187380" && pin(admissionRaw).git_blob_sha1==="0277c429f64c82a90c2c834dae8a72dc4f041401");
  ok("genuine_third_admission_schema",admission.schema===1 && admission.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION" && admission.targets.length===1 && admission.admitted_scope.accepted_inputs===50 && admission.admitted_scope.new_modules===1 && admission.admitted_scope.new_endpoints===1 && admission.admitted_scope.native_stages===3);
  ok("fifty_old_records_unchanged",inputs51.accepted_count===51 && inputs51.imports.length===51 && eq(inputs51.imports.slice(0,50),manifest.imports));
  const record=inputs51.imports[50],target=admission.targets[0];
  ok("current_51st_record",eq(record,resolution.accepted_record) && record.module===thirdModule && record.module===target.module && eq(record.imports,target.source_imports));
  ok("third_source_descriptor_exact",eq(record.source,target.source));
  ok("third_object_saved_provider",record.object.commit===admission.original_selected_custody.commit && record.object.path===admission.original_selected_custody.root+"/"+target.object.file && record.object.bytes===target.object.bytes && record.object.sha256===target.object.sha256 && record.object.git_blob_sha1===target.object.git_blob_sha1 && record.object.original_mode===target.object.original_zip_mode && record.object.original_mode===420);
  ok("third_no_invented_trace_key",target.trace_sha256===null && target.canonical_replay_key===null && record.original_acceptance.trace_sha256===null && record.original_acceptance.canonical_replay_key===null);
  ok("third_source_exact",pin(read("accepted/Third/Source.lean.txt")).sha256===target.source.sha256 && read("accepted/Third/Source.lean.txt")===read("pending/Third/Source.lean.txt"));
  ok("third_audit_exact",pin(read("accepted/Third/Audit.lean.txt")).sha256===target.audit.sha256 && read("accepted/Third/Audit.lean.txt")===read("pending/Third/Audit.lean.txt"));
  const thirdReview=j("pending/Third/INDEPENDENT_SOURCE_REVIEW.json");
  ok("third_full_type_compatibility",thirdReview.full_type===target.full_public_type && thirdReview.full_literal_type===target.full_audit_type);
  ok("source_authority_not_runtime_manifest",inputs51.not_a_runtime_restoration_manifest===true);
  const early=j("EARLY_SOURCE_READBACK.json");
  ok("four_early_whole_reads",early.whole_reads===4 && early.rows.length===4 && early.rows.every(r=>r.pass===true) && early.delta.length===4 && early.delta.every(r=>r.status==="added"));
  ok("unchanged_early_source",early.rows.some(r=>r.path===contract.source_file && r.sha256===pin(source).sha256));
  ok("unchanged_early_audit",early.rows.some(r=>r.path===contract.audit_file && r.sha256===pin(audit).sha256));
  const prior=j("PRIOR_PACKET_BINDINGS.json");
  ok("exact_prior48_binding_count",prior.count===48 && prior.files.length===48 && new Set(prior.files.map(r=>r.path)).size===48);
  ok("exact_prior48_tree",H.treeFromFiles(prior.files).sha===prior.packet_tree && prior.packet_tree==="6834f699d1e724a5bc5cf47ccefd10b4eef1d9e1");
  for(const row of prior.files) {
    ok("prior_row_mode:" + row.path,row.mode==="100644" && Number.isInteger(row.bytes) && row.bytes>=0 && /^[0-9a-f]{40}$/.test(row.git_blob_sha1) && /^[0-9a-f]{64}$/.test(row.sha256));
  }
  ok("explicit_actual_low_U_carry",source.includes("change (U 14 + carry U 14) / 10 = 0\n    rw [hU14]"));
  ok("explicit_actual_low_T_carry",source.includes("change (T U L 14 + carry (T U L) 14) / 10 = 0\n    rw [hT14, ha0]"));
  ok("explicit_incoming_quotient_split",source.includes("have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega") && source.includes("all_goals rw [hquot] at he"));
  ok("actual_growth_join",source.includes("hPU 15 (Nat.lt_trans (hPi 15 (by decide)) (Nat.lt_succ_self W))"));
  ok("same_actual_rows_no_fresh_cut_witness",source.includes("physical_fifteenth_zero_cut (columnSum d L) L") && !/Classical.choose|Exists.choose/.test(source));
  ok("twenty_one_declarations",source.split("\n").filter(s=>/^(?:private theorem|theorem) /.test(s)).length===21);
  const expectations=j("DATA_INPUT_EXPECTATIONS.json");
  ok("unique_data_expectations",new Set(expectations.files.map(r=>r.path)).size===expectations.files.length);
  for(const row of expectations.files) {
    const body=read(row.path),got=pin(body);
    ok("whole_bytes:" + row.path,got.bytes===row.bytes);
    ok("whole_sha256:" + row.path,got.sha256===row.sha256);
    ok("whole_git_blob:" + row.path,got.git_blob_sha1===row.git_blob_sha1);
  }
  ok("all_data_only",expectations.no_Lean_model_native_execution===true);
  return {schema:1,status:"PASS_SOURCE_DATA_ONLY_UNCOMPILED",check_count:checks.length,failed:checks.filter(r=>!r.passed).length,checks,
    source:pin(source),audit:pin(audit),original_binders:17,original_premises:14,conclusion_implications:5,
    closure:{accepted:51,pending:2,target:1,nodes:54,project_edges:90,standard_edges:5},
    copied_spans:16,adapted_declarations:2,adaptation_groups:9,primary_headers:10,
    execution:{Lean:0,checker:0,controller:0,helper:0,model:0,original_provider:0,ref:0},
    independent_source_approval:null,native_acceptance:null,new_object:null};
}
