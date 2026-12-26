function validateSixty(F) {
  const checks = [];
  const check = (id, ok, detail = null) => { checks.push({id, pass:!!ok, detail}); };
  const J = p => JSON.parse(F[p]);
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const registry = J("registry.json"), source = F[registry.filename];
  check("fixed.source.bytes", utf8(source).length === 34555);
  check("fixed.source.sha256", sha256(source) === "c4a134832153ef100f4a2c22ee2997d31bbe2bb063f3c61ccdea8ae527d9d425");
  check("fixed.source.git", gitBlobOfText(source) === "37c2fd0ba674512aa4cfa0abd8aa03dc04f3593e");
  const lean = inspectLeanSource(source);
  check("source.single_import", eq(lean.imports, ["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoFiftyFive"]));
  check("source.body_count", Object.keys(lean.declarations).length === 18);
  check("source.endpoint_count", lean.audits.length === 11);
  check("source.registry_audits", eq(lean.audits, registry.endpoints));
  check("source.no_placeholder", !/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(stripLeanCommentsAndStrings(source)));
  check("source.no_private_lookup", !source.includes("Lean.mkPrivateNameCore"));
  check("source.fixed_options", ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
  const headers = J("complete_headers.json");
  check("headers.count", headers.length === 18);
  for (const row of headers) {
    const short = row.full_name.split(".").pop();
    check("header."+short, lean.declarations[row.full_name]?.header === row.header);
    check("header_hash."+short, sha256(row.header) === row.header_sha256);
    check("body."+short, extractTarget(source,short) === row.body);
  }
  const defs = J("complete_definitions.json");
  check("definitions.count", defs.length === 9);
  for (const row of defs) {
    check("definition."+row.name, extractTarget(source,row.name) === row.definition);
    check("definition_hash."+row.name, sha256(row.definition) === row.sha256);
  }
  const apis = J("api_contracts.json");
  check("api.project_count", apis.project.length === 46);
  for (const row of apis.project) {
    const text = F[row.source_path];
    check("api.source."+row.name, typeof text==="string" && sha256(text)===row.source_sha256);
    check("api.contract."+row.name, extractTarget(text,row.name,row.kind==="header"?"header":"body")===row.contract);
    check("api.contract_hash."+row.name, sha256(row.contract)===row.contract_sha256);
  }
  for (const row of apis.standard) {
    check("standard.source."+row.name, sha256(F[row.source_path])===row.source_sha256);
    check("standard.contract."+row.name, F[row.source_path].includes(row.contract));
    check("standard.hash."+row.name, sha256(row.contract)===row.contract_sha256);
  }
  const core = J("authority/core607.json");
  check("authority.core_sha", sha256(F["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
  check("authority.count", core.accepted_count===607 && core.pairs.length===607);
  const byModule = new Map(core.pairs.map(x=>[x.module,x]));
  const dep = J("dependency_bindings.json");
  check("dependencies.count", dep.suppliers.length===44);
  check("dependencies.direct", eq(dep.direct_imports,lean.imports));
  let accepted=0,pending=0;
  for (const row of dep.suppliers) {
    const text=F[row.path];
    check("supplier.source."+row.module, typeof text==="string" && sha256(text)===row.sha256);
    check("supplier.git."+row.module, gitBlobOfText(text)===row.git_blob);
    check("supplier.bytes."+row.module, utf8(text).length===row.bytes);
    check("supplier.imports."+row.module, eq(inspectLeanSource(text).imports,row.imports));
    if (row.accepted_tuple) {
      accepted++;
      check("accepted.tuple."+row.module, eq(byModule.get(row.module),row.accepted_tuple));
      check("accepted.source."+row.module, row.accepted_tuple.source_sha256===row.sha256);
    } else {
      pending++;
      check("pending.native."+row.module, row.status==="SOURCE_ONLY_NATIVE_PENDING" && !byModule.has(row.module));
      const peer=row.independent_peer;
      check("pending.peer_present."+row.module, !!peer && typeof F[peer.path]==="string");
      if(peer)check("pending.peer_hash."+row.module, sha256(F[peer.path])===peer.sha256 && gitBlobOfText(F[peer.path])===peer.git_blob);
    }
  }
  check("accepted.suppliers",accepted===27);
  check("pending.suppliers",pending===17);
  const pp="support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeTwoFiftyFive.lean";
  const parent=F[pp];
  check("parent.exact",sha256(parent)==="fd37d51ef3ae57db149dc1ea998baffa3a66a1002444ec8360e817bb5e6be8fd");
  check("parent.full_peer",sha256(F["adopted_peers/two_fiftyfive_env_peer.json"])==="030a4f2ad3febbb628879d8349dda5cc4b79c7a68fc2ad90528f22c411e679d1");
  const pWords=extractTarget(parent,"TwoFiftyFiveWords").replace("abbrev TwoFiftyFiveWords","abbrev TwoSixtyWords");
  check("same_witness.literal_25_prefix",extractTarget(source,"TwoSixtyWords").startsWith(pWords+" ∧"));
  for(const [before,after] of [["returning_phase43_two_fiftyfive","returning_phase43_two_sixty"],["returning_phase12_two_second9_two_fiftyfive","returning_phase12_two_second9_two_sixty"]]){
    const a=extractTarget(parent,before,"header"), b=extractTarget(source,after,"header");
    const aPrem=a.slice(a.indexOf("\n"),a.lastIndexOf(" :\n"));
    const bPrem=b.slice(b.indexOf("\n"),b.lastIndexOf(" :\n"));
    check("physical.premises."+after,aPrem===bPrem);
    const aConclusion=a.slice(a.lastIndexOf(" :\n")+4,-2).trim();
    const bConclusion=b.slice(b.lastIndexOf(" :\n")+4,-2).trim();
    check("physical.prior_prefix."+after,bConclusion.startsWith(aConclusion+" ∧"));
  }
  const frames=J("literal_frames.json"), frameSource=F[frames.full_table_path];
  const literalRows=frameSource.split("\n").filter(x=>x.includes("{ lowIn :=")).map(x=>x.trim());
  check("frames.complete_76",literalRows.length===76);
  for(const row of frames.selected_rows)check("frames.literal."+row.phase,literalRows[row.phase]===row.literal);
  check("frames57.reuse_literal",source.includes("leftFrame (tableFrame 57) 1 7 14=\n      leftFrame (tableFrame 51) 1 7 14 := rfl"));
  check("phase57.low0",extractTarget(source,"phase57_sixteen_aligned").includes("aligned A 0 1"));
  check("phase59.low0",extractTarget(source,"phase59_ten_aligned").includes("aligned A 0 1"));
  check("phase60.consumed5",extractTarget(source,"phase60_two_consumed","header").includes("phase60Prefix D=5::Z"));
  check("phase60.literal_target",extractTarget(source,"phase60_two_consumed").includes("(tableFrame 60).targetLeft=[5] := rfl"));
  check("phase60.no_target_terminal",extractTarget(source,"phase60_two_consumed").includes("(tableFrame 60).targetRight.length=0 := rfl"));
  for(const [n,term] of [["phase56_eight_complete","Z++[16]"],["phase58_fourteen_complete","Z++[10]"],["phase59_ten_aligned","(Z++[2,2])"]])check("full_terminal."+n,extractTarget(source,n).includes(term));
  const hp=extractTarget(source,"fiftysix_sixty_actual_head_rows");
  for(const needle of ["have h57ne","have h59ne","have h58len","have h60len","have h56ne","congrArg List.length hmap56","have h57q","have h59q","have h60head","have hkeep := htrace"])check("physical_guard."+needle,hp.includes(needle));
  check("bounds.reverse_membership",!source.includes("by simpa [bounded]"));
  check("scalar.no_inlet_one_substitution",extractTarget(source,"complete_sixty_scalar","header").includes("b=a%10+(a+q)%10") && extractTarget(source,"complete_sixty_scalar","header").includes("e=c%10+(c+v)%10"));
  check("scalar.source_low1_retained",extractTarget(source,"complete_sixty_scalar","header").includes("a=(d+1)%10+4+(d+r)/10"));
  check("scalar.actual_Q51",extractTarget(source,"TwoSixtyWords").includes("exitCarry (Q 51).tail.tail.reverse 1=0"));
  const nodes=new Map(core.pairs.map(x=>[x.module,{...x,status:"ACCEPTED_IN_EXACT607"}]));
  for(const row of dep.suppliers)if(!row.accepted_tuple)nodes.set(row.module,{module:row.module,imports:row.imports,status:"SOURCE_ONLY_NATIVE_PENDING"});
  nodes.set(registry.module,{module:registry.module,imports:lean.imports,status:"SOURCE_ONLY_NATIVE_PENDING"});
  const seen=new Set(),runtime=new Set(),missing=new Set();
  function visit(n){if(!n.startsWith("P196.")){runtime.add(n);return;}if(seen.has(n))return;seen.add(n);const row=nodes.get(n);if(!row){missing.add(n);return;}for(const m of row.imports)visit(m);}
  visit(registry.module);
  const reach=J("reachability.json");
  check("reachability.accepted",eq(reach.accepted607_reachable,[...seen].filter(n=>nodes.get(n)?.status==="ACCEPTED_IN_EXACT607").sort()));
  check("reachability.pending",eq(reach.pending_reachable,[...seen].filter(n=>nodes.get(n)?.status==="SOURCE_ONLY_NATIVE_PENDING").sort()));
  check("reachability.runtime",eq(reach.runtime_imports,[...runtime].sort()));
  check("reachability.no_missing",missing.size===0 && reach.missing_project_imports.length===0);
  check("reachability.no_objects",reach.object_reads===0 && reach.compiler_calls===0);
  const math=J("mathematical_contract.json");
  check("status.no_native",math.own_native_attempts===0 && math.current_accepted_count===607);
  check("status.no_census",math.scalar_census_calls===0);
  check("status.no_full_exclusion",math.whole_K2_exclusion_claimed===false);
  check("status.no_new_wrapper_premise",math.new_hypotheses_added_to_physical_wrappers.length===0);
  for(const [p,pin] of Object.entries(J("input_bindings.json").files)){
    check("input.bytes."+p,typeof F[p]==="string" && utf8(F[p]).length===pin.bytes);
    check("input.hash."+p,sha256(F[p])===pin.sha256 && gitBlobOfText(F[p])===pin.git_blob);
  }
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-source-data-validation/v1",status:failed.length?"FAIL":"PASS",check_count:checks.length,checks,failed,execution:{v8:true,lean:false,compiler:false,kernel_checker:false,scalar_census:false,native_object_read:false,archive_open:false,ref_action:false}};
}

