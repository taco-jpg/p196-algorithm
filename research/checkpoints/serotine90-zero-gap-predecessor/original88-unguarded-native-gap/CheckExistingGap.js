function verifyExistingOriginal88Gap(input) {
  const U = new Function(input.utility_source + ";return P196RawDataBytes;")();
  const identity = s => U.rawIdentity(U.utf8Encode(s, U.LIMITS.logical_record_bytes));
  const pin = r => ({bytes:r.bytes, sha256:r.sha256, computed_git_blob:r.computed_git_blob || r.git_blob || r.git_blob_sha1});
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const imports = s => Array.from(s.matchAll(/^\s*import[ \t]+([A-Za-z0-9_.]+)/gm), m => m[1]);
  const checks = [];
  const check = (name, condition) => { if (!condition) throw Error(name); checks.push({name,status:"PASS"}); };
  check("schema", input.schema === "p196-original88-unguarded-existing-native-gap-input-v1");
  const old = input.historical_closure;
  const names = old.rows.map(r => r.module);
  const byName = Object.fromEntries(old.rows.map(r=>[r.module,r]));
  check("complete33_unique_original_sources", names.length === 33 && new Set(names).size === 33 && Object.keys(input.original_sources).length === 33);
  check("all33_original_source_byte_identities", old.rows.every(r=>same(pin(identity(input.original_sources[r.module])),pin(r))));
  check("all33_literal_import_lists", old.rows.every(r=>same(imports(input.original_sources[r.module]),r.imports)));
  const projectEdges = old.rows.flatMap(r=>r.imports.filter(d=>byName[d]).map(d=>({supplier:d,consumer:r.module})));
  check("complete48_project_edges", old.nodes===33 && old.edges===48 && projectEdges.length===48);
  const topo = old.topological_modules;
  check("topological33_order", topo.length===33 && new Set(topo).size===33 && names.every(n=>topo.includes(n)) && projectEdges.every(e=>topo.indexOf(e.supplier)<topo.indexOf(e.consumer)));
  const root = "P196.Actual196NongrowthAdjacency.ZeroGapOriginal88UnguardedReturn";
  const reachable = new Set();
  function walk(m){if(reachable.has(m))return;reachable.add(m);for(const d of byName[m].imports)if(byName[d])walk(d);}
  walk(root);
  check("all33_nodes_are_required_by_exact_return", reachable.size===33 && names.every(n=>reachable.has(n)));
  const overlays = input.source_overlays;
  const currentSources = {...input.original_sources};
  const effective = old.rows.map(r=>({...r}));
  check("exact_two_historical_source_overlays", overlays.length===2 && same(overlays.map(o=>[o.before.computed_git_blob,o.after.computed_git_blob]), [
    ["85e756170d855889076d8d7137ebfc0e48f68d35","d4b6f559cc710bdebdbb065bafc4f58d2f9e10cd"],
    ["33b56d8917311374d2ce15a77902f8bb61eccda6","829795348d9a806c05d88c48f8745f137b978ae3"]]));
  check("overlay_byte_identities_and_unchanged_imports", overlays.every(o=>same(pin(o.before),pin(byName[o.module])) && same(pin(identity(o.body)),pin(o.after)) && same(imports(o.body),byName[o.module].imports)));
  for(const o of overlays){currentSources[o.module]=o.body;Object.assign(effective.find(r=>r.module===o.module),o.after);}
  const currentRows = Object.fromEntries(effective.map(r=>[r.module,r]));
  const accepted = new Set(Object.keys(input.accepted27_objects));
  check("exact27_previously_admitted_objects_in_required_closure", accepted.size===27 && [...accepted].every(m=>byName[m]));
  check("all27_current_source_and_object_joins", [...accepted].every(m=>{
    const p=m.replaceAll(".","/");
    return same(pin(currentRows[m]),pin(input.accepted68_context[p+".lean"])) &&
      same(pin(input.accepted27_objects[m]),pin(input.accepted68_context[p+".olean"]));
  }));
  check("entire317_parent_context_is_retained_in320", Object.keys(input.accepted317_context).length===60 && Object.entries(input.accepted317_context).every(([p,r])=>same(pin(r),pin(input.accepted68_context[p]))));
  const g = input.accepted65;
  check("accepted65_is_separate_from27", g.module==="P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut" && !accepted.has(g.module) && !!byName[g.module]);
  check("accepted65_source_and_object_provider", same(pin(currentRows[g.module]),pin(g.accepted_source)) && g.accepted_object.commit==="f84bbee48b2bf3d121ede4c70256819d95c1e66d" && g.accepted_object.git_blob_sha1==="9b16e4c1859095a54460011f993de620ad42e068" && g.accepted_object.bytes===610800 && g.accepted_object.sha256==="b81e46d8a86a5f819284d046a85ee109abddd45747ecff86084ce632408ef811" && same(g.accepted_object,g.minimal_existing_object_provider));
  const f=g.direct_foundation_dependency, foundation="P196.Foundations.LychrelDigitSums";
  check("accepted65_exact_Foundation_source_and_object_context", f.source_git_blob===currentRows[foundation].computed_git_blob && f.object_bytes===input.accepted27_objects[foundation].bytes && f.object_sha256===input.accepted27_objects[foundation].sha256 && same(byName[g.module].imports,[foundation]));
  const rt=input.accepted320_runtime;
  check("accepted65_exact_R95_runtime_identity", g.runtime.runtime_manifest_sha256===rt.manifest_sha256 && g.runtime.compiler_sha256===rt.lean_sha256 && g.runtime.checker_binary_sha256===rt.checker_sha256 && g.runtime.compiler_version===rt.expected_version && rt.regular_file_count===4672);
  check("accepted65_existing_admission_and_no_new_ledger_membership", g.admission.git_blob==="e050e20b97376a16f0517a3c2f3002b65bf3d525" && g.completed_verification.reexecuted_here===false && f.new_ledger_membership===false);
  accepted.add(g.module);
  const pending = names.filter(n=>!accepted.has(n));
  const selected = input.selected_rows;
  const order = selected.map(t=>t.module);
  check("exact_five_pending_targets_and_existing_order", same(input.selected_original_target_indexes,[5,6,7,10,11]) && pending.length===5 && same(topo.filter(n=>pending.includes(n)),order));
  check("all_five_selected_sources_unchanged", selected.every(t=>same(pin(t.source),pin(currentRows[t.module])) && same(imports(currentSources[t.module]),t.imports) && t.canonical_path==="lean/"+t.module.replaceAll(".","/")+".lean"));
  const audits=Object.fromEntries(input.selected_audits.map(a=>[a.module,a]));
  check("all_five_original_and_execution_audit_identities", selected.every(t=>same(pin(identity(audits[t.module].original)),pin(t.original_audit)) && same(pin(identity(audits[t.module].execution)),pin(t.execution_audit))));
  check("exact_three_existing_append_only_print_suffixes", selected.every(t=>audits[t.module].execution===audits[t.module].original+t.audit_append_only_suffix) && selected.filter(t=>t.audit_append_only_suffix!=="").length===3);
  const normal=s=>s.replace(/\s+/g," ").trim();
  check("all_literal_full_public_and_imported_headers", selected.every(t=>t.endpoints.every(e=>currentSources[t.module].includes(e.full_public_header) && audits[t.module].execution.includes(e.full_imported_header))));
  check("all_literal_complete_caller_argument_orders", selected.every(t=>t.endpoints.every(e=>{
    const args=e.explicit_arguments.map(a=>a.name);
    const fq=normal("exact "+e.endpoint+" "+args.join(" "));
    const uq=normal("exact "+e.endpoint.split(".").at(-1)+" "+args.join(" "));
    return args.length===e.arity && (normal(audits[t.module].execution).includes(fq) || normal(audits[t.module].execution).includes(uq));
  })));
  check("endpoint_axiom_prints_retained", selected.every(t=>t.endpoints.every(e=>audits[t.module].execution.includes("#print axioms "+e.endpoint))));
  const endpointCount=selected.reduce((n,t)=>n+t.endpoints.length,0), argumentCount=selected.reduce((n,t)=>n+t.endpoints.reduce((m,e)=>m+e.arity,0),0);
  check("scope5_modules7_endpoints96_arguments15_stages", selected.length===5 && endpointCount===7 && argumentCount===96 && 3*selected.length===15);
  check("PrefixAge_zero_argument_endpoint_is_literal", same(selected[3].endpoints.map(e=>e.arity),[0,6,18]) && selected[3].source_options.includes("set_option maxHeartbeats 0 in"));
  const available=new Set(accepted), layers=[];
  const rest=new Set(order);
  while(rest.size){const layer=order.filter(m=>rest.has(m) && byName[m].imports.every(d=>!byName[d]||available.has(d)));if(!layer.length)throw Error("pending_cycle");layers.push(layer);for(const m of layer){rest.delete(m);available.add(m);}}
  check("exact_ready_layers", same(layers,[[order[0],order[3]],[order[1]],[order[2]],[order[4]]]));
  const o=input.optional_successor, ot=o.row;
  check("optional_successor_remains_separate", o.selected===false && same(imports(o.source_body),[root]) && same(pin(identity(o.source_body)),pin(ot.source)) && same(pin(identity(o.audit.original)),pin(ot.original_audit)) && same(pin(identity(o.audit.execution)),pin(ot.execution_audit)));
  check("optional_full18_literal_interface", ot.endpoints.length===1 && ot.endpoints[0].arity===18 && o.source_body.includes(ot.endpoints[0].full_public_header) && o.audit.execution.includes(ot.endpoints[0].full_imported_header));
  check("future_authorities_all_unbound", Object.values(input.future).every(x=>x===null));
  return {
    schema:"p196-original88-unguarded-existing-native-gap-checks-v1",status:"PASS_SOURCE_IDENTITY_AND_DEPENDENCY_CUT_ONLY",
    check_count:checks.length,failed_count:0,checks,
    scope:{project_sources:33,project_edges:48,accepted317_objects:25,accepted320_additional_objects:2,separately_accepted65_objects:1,required_accepted_objects:28,pending_modules:5,full_endpoints:7,explicit_arguments:96,native_stages:15,planned_final_objects:33},
    topological_pending_modules:order,dependency_ready_layers:layers,
    source_overlays:overlays.map(o=>({module:o.module,before:pin(o.before),after:pin(o.after),authority:o.authority})),
    optional_successor:{selected:false,module:ot.module,additional_modules:1,additional_endpoints:1,additional_arguments:18,extended_scope:{modules:6,endpoints:8,arguments:114,native_stages:18,project_sources:34,project_edges:49}},
    native_or_provider_execution:false,old_author_or_native_review_reexecuted:false,
    qualification:"Checks establish source identities, exact imported interfaces and the existing-admission dependency cut. They do not compile Lean, repeat native verification, admit pending targets or claim delivered object bytes."
  };
}
