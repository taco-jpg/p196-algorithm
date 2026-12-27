function compareStructural32ExplicitStart(input, pinText) {
  const records = [];
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const check = (id,actual,expected) => {
    records.push({id,pass:eq(actual,expected),actual,expected});
  };
  for (const [name,body] of Object.entries(input)) {
    if (!body || typeof body.raw !== "string" || !body.pin) continue;
    const p = pinText(body.raw);
    for (const key of ["bytes","sha256","git_blob"])
      check("identity."+name+"."+key,p[key],body.pin[key]);
  }
  const request = JSON.parse(input.request.raw);
  const oldAPI = JSON.parse(input.old_Root_API.raw);
  const genericAPI = JSON.parse(input.generic16_Root_API.raw);
  const inventory = JSON.parse(input.accepted_inventory.raw);
  const delta = JSON.parse(input.delta.raw);
  const old = input.old_source.raw, current = input.source.raw;
  check("subject.commit",input.commit.sha,"e25e399678388ed5d52fa73205376421320a15d4");
  check("subject.root_tree",input.commit.tree.sha,"083240c359ea15df864a6ebc7cf609dab7d27b89");
  check("subject.sole_parent",input.commit.parents.map(p=>p.sha),[request.prior_source.commit]);
  const sourceEntry = input.directory.find(r=>r.name===request.subject.source_file);
  check("subject.source_directory_pin",sourceEntry && {bytes:sourceEntry.size,git_blob:sourceEntry.sha},
    {bytes:input.source.pin.bytes,git_blob:input.source.pin.git_blob});
  check("subject.source_request_pin",request.subject.source,input.source.pin);
  check("prior.source_pin",request.prior_source.source,input.old_source.pin);
  check("prior.source_API_pin",request.prior_source.Root_source_API_record,input.old_Root_API.pin);
  check("prior.source_API_subject",oldAPI.source,input.old_source.pin);
  const occurrence = (s,n) => n ? s.split(n).length-1 : -1;
  check("delta.old_occurrence",occurrence(old,delta.needle),1);
  check("delta.new_occurrence",occurrence(current,delta.replacement),1);
  check("delta.forward_exact",old.replace(delta.needle,delta.replacement),current);
  check("delta.inverse_exact",current.replace(delta.replacement,delta.needle),old);
  check("delta.byte_increase",input.source.pin.bytes-input.old_source.pin.bytes,142);
  check("delta.old_identity",delta.old,input.old_source.pin);
  check("delta.current_identity",delta.current,input.source.pin);
  const declarations = text => {
    const starts = [...text.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)\b/gm)];
    return starts.map((m,i) => {
      const end = i+1 < starts.length ? starts[i+1].index : text.indexOf("\n#print",m.index);
      const block = text.slice(m.index,end<0?text.length:end);
      const assignment = block.indexOf(":=");
      const where = block.indexOf(" where");
      const split = assignment<0?where:where<0?assignment:Math.min(assignment,where);
      if(split<0) throw new Error("Unrecognized declaration delimiter: "+m[3]);
      return {name:m[3],kind:m[2],private:!!m[1],header:block.slice(0,split),block};
    });
  };
  const a=declarations(old), b=declarations(current);
  check("declarations.count",b.length,27);
  check("declarations.ordered_names",b.map(x=>x.name),a.map(x=>x.name));
  for(let i=0;i<b.length;i++){
    check("header."+b[i].name,b[i].header,a[i].header);
    if(b[i].name!=="project_start")
      check("unchanged_declaration."+b[i].name,b[i].block,a[i].block);
  }
  const defs=b.filter(d=>d.kind==="def");
  check("definitions.count",defs.length,9);
  const imports = s=>s.split("\n").filter(l=>l.startsWith("import "));
  check("imports.byte_exact",imports(current),imports(old));
  check("imports.current_direct",imports(current),[
    "import P196.FoldedDFAMonitor.NativeRefinements.RollingPairResidueMemory0001"]);
  check("options.byte_exact",current.split("\n").filter(l=>l.startsWith("set_option ")),
    old.split("\n").filter(l=>l.startsWith("set_option ")));
  const ns="Agent104.DFASafety.NativeRefinements.RollingPairResidueMemory32_0001";
  const endpoints=[...current.matchAll(/^#print axioms (\w+)$/gm)].map(m=>ns+"."+m[1]);
  check("endpoints.order",endpoints,request.required_review_fields.ordered_endpoints);
  check("endpoints.old_order",endpoints,oldAPI.ordered_endpoints);
  check("endpoints.count",endpoints.length,7);
  for(const endpoint of endpoints) {
    const name=endpoint.slice(ns.length+1);
    check("endpoint_header."+name,b.find(d=>d.name===name)?.header,a.find(d=>d.name===name)?.header);
  }
  check("start.Fin_ext",delta.replacement.includes("  apply Fin.ext\n"),true);
  check("start.explicit_goal",delta.replacement.includes(
    "  change (0 / 32) * 16 + (4 * ((0 % 32) / 8) + (0 % 32) % 4) = 0\n"),true);
  check("start.only_zero_lemmas",delta.replacement.includes(
    "  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]\n"),true);
  check("DFA.start_definition",input.accepted_DFA.raw.includes(
    "def start {N : Nat} (M : DFA N) : Fin N := ⟨0, M.positive⟩"),true);
  check("generic16.embed_value",input.generic16_source.raw.includes(
    "def embedState (a : Fin N) (t : Fin 16) : Fin (N * 16) :=\n  ⟨a.val * 16 + t.val, by"),true);
  check("source.no_new_axioms_or_admissions",/^\s*(axiom|opaque|unsafe)\b|\b(sorry|admit|native_decide)\b/m.test(current),false);
  check("generic16.current_source_pin",request.current_generic16_dependency.source,input.generic16_source.pin);
  check("generic16.current_API_pin",request.current_generic16_dependency.Root_source_API_record,input.generic16_Root_API.pin);
  check("generic16.current_API_source",genericAPI.source,input.generic16_source.pin);
  check("generic16.current_API_status",genericAPI.status,
    "PASS_ROLLING_PAIR_RESIDUE_MEMORY_SINGLE_SITE_REPAIR1_SOURCE_API");
  check("generic16.current_API_definitions_statements_preserved",genericAPI.definitions_and_statements_unchanged,true);
  check("generic16.pending_FULL",request.current_generic16_dependency.FULL,null);
  check("generic16.actual_object_pending",genericAPI.actual.object,null);
  check("generic16.uncompiled",genericAPI.compiled,false);
  check("inherited.inventory_rows",inventory.modules.length,13);
  check("inherited.accepted_modules",inventory.accepted_dependency_modules,13);
  check("inherited.inventory_current_generic16_source",inventory.source_sha256,input.generic16_source.pin.sha256);
  check("prior.accepted_dependency_count",oldAPI.accepted_dependencies,13);
  check("prior.pending_dependency_count",oldAPI.pending_dependencies,1);
  check("prior.prospective_imports",oldAPI.prospective_imports,14);
  check("prior.prospective_closure",oldAPI.target_closure,15);
  check("prior.Root_binding_count_retained",oldAPI.new_binding_count,38);
  check("prior.Root_math_observations_retained",oldAPI.mathematical_observation_count,8);
  check("scope.proactive_no_actual32_failure",request.status,
    "SOURCE_PREPARATION_UNCOMPILED_NO_PRIOR_32_ACTUAL_FAILURE");
  check("scope.actual32_compile_calls",request.actual_32_compile_calls,0);
  check("scope.old_proof_replays",request.old_proof_replays,0);
  check("scope.activation_not_authorized",request.activation_authorized,false);
  check("scope.numeric_correspondence_pending",request.numeric_to_typed_correspondence,"PENDING_INHERITED_GAP");
  check("resources.current_proposal",request.resource_proposal,
    {compile_seconds:60,kernel_seconds:60,audit_seconds:60,address_space_bytes:8589934592,threads:1,stack_kib:262144,warnings_fatal:true});
  const verdict={
    status:"PASS_ROLLING32_EXPLICIT_START_ARITHMETIC_SOURCE_API",
    module:request.subject.module,namespace:ns,source_bytes:input.source.pin.bytes,
    source_sha256:input.source.pin.sha256,source_git_blob:input.source.pin.git_blob,
    material_edit_count:1,exact_forward_inverse_derivation:old.replace(delta.needle,delta.replacement)===current&&current.replace(delta.replacement,delta.needle)===old,
    all_27_declarations_unchanged:b.length===27&&b.every((d,i)=>d.header===a[i].header),
    all_9_definitions_unchanged:defs.length===9&&defs.every(d=>d.block===a.find(x=>x.name===d.name).block),
    all_other_proof_bodies_unchanged:b.filter(d=>d.kind==="theorem"&&d.name!=="project_start").every(d=>d.block===a.find(x=>x.name===d.name).block),
    all_7_endpoint_statements_unchanged:endpoints.length===7&&endpoints.every(e=>{
      const n=e.slice(ns.length+1);return b.find(d=>d.name===n).header===a.find(d=>d.name===n).header;}),
    imports_unchanged:eq(imports(current),imports(old)),ordered_endpoints:endpoints,
    accepted_dependencies:13,pending_dependencies:1,prospective_imports:14,prospective_closure:15,
    new_assumptions:0,compiled:false,object:null,full_kernel_acceptance:false,P196:"UNRESOLVED"
  };
  for(const [key,value] of Object.entries(request.required_review_fields))
    check("consumer."+key,verdict[key],value);
  return {schema:"p196.independent.structural32.explicit_start.current_comparisons.v1",
    status:records.every(r=>r.pass)?"PASS_CURRENT_SOURCE_DELTA":"HOLD_CURRENT_SOURCE_DELTA",
    comparison_count:records.length,passed:records.filter(r=>r.pass).length,
    failed:records.filter(r=>!r.pass).length,records,verdict,
    declaration_names:b.map(d=>({name:d.name,kind:d.kind,private:d.private})),
    required_consumer_field_count:Object.keys(request.required_review_fields).length,
    prior_checks_replayed:0,subject_executions:0};
}
