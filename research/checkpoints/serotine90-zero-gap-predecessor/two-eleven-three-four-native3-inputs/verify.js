function verifyNative3Inputs(I) {
  const U = new Function(I.byte_utility.source + "\nreturn P196RawDataBytes;")();
  const ident = s => U.rawIdentity(U.utf8Encode(s));
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const checks = [];
  function ok(name, value, detail = null) {
    checks.push({name, pass: !!value, detail});
    if (!value) throw new Error("FAIL " + name);
  }
  function rawObject(raw,key) {
    const pos = raw.indexOf(JSON.stringify(key));
    if (pos < 0) throw new Error("Missing raw key " + key);
    const begin = raw.indexOf("{",pos);
    let depth=0, quoted=false, escaped=false;
    for (let i=begin;i<raw.length;i++) {
      const c=raw[i];
      if (quoted) { if(escaped) escaped=false; else if(c==="\\") escaped=true; else if(c==='"') quoted=false; }
      else if(c==='"') quoted=true;
      else if(c==="{") depth++;
      else if(c==="}" && --depth===0) return raw.slice(begin,i+1);
    }
    throw new Error("Unclosed object");
  }
  function header(source,prefix) {
    const begin=source.indexOf(prefix), end=source.indexOf(":= by",begin);
    if(begin<0||end<0) throw new Error("Missing declaration");
    const raw=source.slice(begin,end), tail=raw.slice(prefix.length);
    let depth=0, opening=-1, colon=-1, args=[];
    for(let i=0;i<tail.length;i++) {
      const c=tail[i];
      if(c==="("){if(depth===0)opening=i;depth++;}
      else if(c===")"){depth--;if(depth===0){const group=tail.slice(opening+1,i), k=group.indexOf(":");args.push(...group.slice(0,k).trim().split(/\s+/));}}
      else if(c===":"&&depth===0){colon=i;break;}
    }
    if(colon<0) throw new Error("Missing result colon");
    return {raw, normalized:raw.trimEnd(),args,result:tail.slice(colon+1).trim()};
  }
  const occurrence=(s,needle)=>s.split(needle).length-1;
  const packet=I.packet,F=I.files;
  const read=name=>JSON.parse(F[packet+"/"+name]);
  const A=read("API.json"),T=read("PublicTypes.json"),C=read("ImportClosure.json"),
        D=read("AcceptedInputs.json"),N=read("Inventory.json"),R=read("Registry.fragment.json");
  const rows=A.modules, modules=rows.map(x=>x.module), endpoints=rows.map(x=>x.endpoint);
  const fm="P196.Foundations.LychrelDigitSums",
        cm="P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock";
  const sourcePins=["15e214da28e9a557f919cde2f104b6cb99f9d033","44dd4841e51b088711318cb973336a81a4c92500","91c21b6357253517894d4d87632ff4f4421277b5"];
  const auditPins=["f3b3c7ec1b192fcbfec119e178e35eed3b4f7e8a","f51618e84c2fa049044368fc567fa49d90d8ba58","423ca50f9118b935b942af16f01ec6e5c184f983"];
  const arities=[13,9,10];
  ok("exact15_packet_files",Object.keys(F).length===15);
  ok("exact3_modules_and_endpoints",rows.length===3&&new Set(modules).size===3&&new Set(endpoints).size===3);
  ok("requested_source_pins",equal(I.selected_source_pins,sourcePins));
  ok("requested_audit_pins",equal(I.selected_audit_pins,auditPins));
  ok("full32_argument_count",rows.reduce((n,x)=>n+x.explicit_argument_count,0)===32);
  ok("full_types_scope",T.public_endpoint_count===3&&T.explicit_argument_total===32&&equal(T.explicit_argument_counts,arities));
  for(const [path,body]of Object.entries(F)) {
    ok("file_identity:"+path,equal(ident(body),I.identities[path]));
    ok("inactive_packet_path:"+path,path.startsWith(packet+"/")&&!path.startsWith(".github/")&&!path.endsWith(".py"));
  }
  for(let i=0;i<3;i++) {
    const row=rows[i], source=F[row.source_copy], audit=F[row.audit_copy], type=T.endpoints[i],
          name=row.endpoint.slice(row.module.length+1), sh=header(source,"theorem "+name), ah=header(audit,"example");
    ok("source_pin:"+i,ident(source).computed_git_blob===sourcePins[i]);
    ok("audit_pin:"+i,ident(audit).computed_git_blob===auditPins[i]);
    ok("source_full_header:"+i,sh.raw===row.source_header_literal&&sh.normalized===row.source_header);
    ok("audit_full_header:"+i,ah.raw===row.full_example_header_literal&&ah.normalized===row.full_example_header);
    ok("complete_types:"+i,sh.result===ah.result&&sh.result===row.result_type&&type.result_type===sh.result);
    ok("exact_argument_order:"+i,equal(sh.args,ah.args)&&equal(sh.args,row.explicit_arguments)&&sh.args.length===arities[i]);
    ok("types_metadata_header:"+i,type.full_header_literal===sh.raw&&type.full_imported_header_literal===ah.raw&&equal(type.explicit_arguments,sh.args));
    ok("raw_delimiter:"+i,occurrence(source,sh.raw+":= by")===1&&occurrence(audit,ah.raw+":= by")===1);
    ok("normalized_delimiter:"+i,occurrence(source,sh.normalized+" := by")===1&&occurrence(audit,ah.normalized+" := by")===1);
    ok("reject_double_space_boundary:"+i,occurrence(source,sh.raw+" := by")===0&&occurrence(audit,ah.raw+" := by")===0);
    ok("one_public_endpoint:"+i,(source.match(/^theorem /gm)||[]).length===1&&(audit.match(/^example\b/gm)||[]).length===1);
    ok("direct_complete_audit_application:"+i,audit.includes("\n  exact "+row.endpoint+"\n    "+sh.args.join(" "))&&audit.includes("#print axioms "+row.endpoint));
    ok("canonical_source_path:"+i,row.canonical_path==="lean/"+row.module.replaceAll(".","/")+".lean");
    ok("source_has_no_new_escape:"+i,!/^\s*(axiom|opaque)\s|\b(sorry|admit|native_decide)\b/m.test(source));
    ok("native_status_remains_pending:"+i,row.native===null&&row.accepted_key===null&&row.source_status==="SOURCE_REVIEWED_NATIVE_PENDING");
  }
  const high=JSON.parse(I.reference.high_api.source),highPeer=JSON.parse(I.reference.high_peer.source),
        actualPeer=JSON.parse(I.reference.actual_peer.source);
  ok("high_API_identity",ident(I.reference.high_api.source).computed_git_blob==="270f04d0fe0341cd0cbfb8d35ce6e93f1a1cdc10");
  ok("high_literal_header_reuse",high.full_header===rows[2].source_header_literal);
  ok("high_parent_header_reuse",high.parent_header_literal===rows[1].source_header_literal);
  ok("actual_peer_source_and_header",actualPeer.selected_source===sourcePins[1]&&actualPeer.full_header===rows[1].source_header_literal);
  ok("high_peer_source_and_status",highPeer.source===sourcePins[2]&&highPeer.status==="72_PASS_SOURCE_ONLY_NO_LEAN_CORRECTION");
  ok("generic_selected_peer_binding",I.reference.generic_independent52.selected_source===sourcePins[0]&&I.reference.generic_independent52.check_count===52);
  ok("high_only_extra_argument",equal(rows[2].explicit_arguments,rows[1].explicit_arguments.concat(["hHigh"])));
  ok("high_exact_parent_result_prefix",rows[2].result_type===rows[1].result_type+" ∧\n      9 ≤ L ∧ 11 ≤ k");
  ok("same7_witnesses_and22_prior_facts",high.retained_witnesses.length===7&&high.retained_parent_fact_count===22&&high.total_conjuncts===24);
  ok("no_actual_caller_age_premise",!rows[1].explicit_arguments.includes("hk")&&!rows[2].explicit_arguments.includes("hk")&&high.caller_age_premise===false);
  ok("historical_generic_author_explicit",rows[0].historical_author_source==="d5a0e178153c9e55047ff9c001b326dd11546c72"&&rows[0].source_author_scope.includes("PRE_CORRECTION"));
  const allNodes=C.nodes;
  ok("exact5_project_nodes",allNodes.length===5&&C.project_node_count===5);
  ok("accepted_and_fresh_partition",equal(allNodes.slice(0,2).map(x=>x.module),[fm,cm])&&equal(allNodes.slice(2).map(x=>x.module),modules));
  for(let i=0;i<5;i++) {
    const node=allNodes[i], source=i<2?F[D.accepted_modules[i].source_copy]:F[rows[i-2].source_copy],
          imports=[...source.matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1].trim());
    ok("literal_imports:"+i,equal(imports,node.imports));
    ok("closure_source_identity:"+i,ident(source).computed_git_blob===node.source);
    ok("minimal_chain:"+i,equal(imports,i===0?["Std"]:[allNodes[i-1].module]));
  }
  ok("no_unresolved_research_import",allNodes.every(x=>x.imports.every(m=>m==="Std"||allNodes.some(n=>n.module===m))));
  ok("four_project_edges",C.edges.length===4);
  ok("topological_order",equal(C.topological_order,allNodes.map(x=>x.module)));
  ok("single_fresh_accepted_frontier",equal(C.accepted_frontier_from_fresh,[cm]));
  ok("support_definition_is_nonempty",T.support_definitions.length===1&&T.support_definitions[0].full_definition.length>300);
  ok("support_definition_literal",F[D.accepted_modules[1].source_copy].includes(T.support_definitions[0].full_definition));
  const project=Object.values(R)[0];
  ok("one_inactive_registry_project",Object.keys(R).length===1&&N.new_registry_fragment.active===false);
  ok("registry_exact_modules_and_roots",equal(project.modules,modules)&&equal(project.roots,modules));
  ok("registry_complete_endpoint_mapping",equal(project.endpoints,endpoints)&&equal(Object.keys(project.endpoint_modules),endpoints)&&endpoints.every((x,i)=>project.endpoint_modules[x]===modules[i]));
  ok("inventory_source_scope",N.scope.new_modules===3&&N.scope.new_source_compilations===3&&N.scope.new_FIRSTs===3&&N.scope.full_imported_examples===3&&N.scope.explicit_argument_total===32);
  ok("inventory_closed_minimal_counts",N.scope.accepted_imported_modules===2&&N.scope.accepted_product_count===14&&N.scope.fresh_product_count===21&&N.scope.minimal_final_product_count===35);
  ok("future_whole_inventory_unbound",N.scope.whole_future_installed_inventory===null&&N.scope.prospective_five_source_scope_included===false);
  ok("all_future_inventory_bindings_null",Object.values(N.future_bindings).every(x=>x===null));
  ok("all_future_input_bindings_null",Object.values(D.future).every(x=>x===null));
  for(const row of rows) {
    const paths=N.fresh_product_paths[row.module],stem=row.module.replaceAll(".","/"),expected=[".c",".c.hash"].map(x=>"lean/.lake/build/ir/"+stem+x).concat([".ilean",".ilean.hash",".olean",".olean.hash",".trace"].map(x=>"lean/.lake/build/lib/lean/"+stem+x));
    ok("fresh7_product_paths:"+row.ordinal,equal(paths,expected));
  }
  const V=JSON.parse(I.reference.original239_canonical_raw),
        full=JSON.parse(I.reference.original239_full_imported_raw),
        M=JSON.parse(I.reference.original239_manifest_raw),refs=I.reference.original239_receipt_pins;
  ok("original239_canonical_raw_identity",ident(I.reference.original239_canonical_raw).computed_git_blob==="a30724860f17b056743485e02943c2986f4a894a");
  ok("original239_full_raw_identity",ident(I.reference.original239_full_imported_raw).computed_git_blob==="f39eb381bcf1eb797dac5371f6213021b762a499");
  ok("passed_actual239_FIRST",V.status==="passed"&&V.phases.kernel_replay.status==="passed"&&V.phases.kernel_replay.requested_replay_count===18&&V.phases.kernel_replay.accepted_unchanged_count===0);
  const fk="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",ck="6e6e2836c59bbdb843e6f3efbded3e21941f7a037fb953e5f9c504350b76c5d9";
  ok("Foundation_exact_accepted_key",D.accepted_modules[0].accepted_key===fk);
  ok("Clock_actual_FIRST_key",V.phases.kernel_replay.accepted_module_keys[cm]===ck&&D.accepted_modules[1].accepted_key===ck);
  ok("Clock_actual_source_binding",V.source_modules_sha256[cm]===D.accepted_modules[1].source_identity.sha256);
  ok("actual239_toolchain_and_compiler",V.toolchain===D.toolchain.text&&V.compiler_version===D.toolchain.compiler_version);
  const observed=V.endpoint_audits[M.registry_key],ca=D.accepted_modules[1].acceptance_authority.canonical_endpoint_audits;
  ok("two_actual_Clock_axiom_endpoints",ca.requested.length===2&&ca.requested.every(x=>observed.requested.includes(x)&&equal(ca.observed_axioms[x],observed.observed_axioms[x])));
  ok("standard_Clock_axioms",Object.values(ca.observed_axioms).flat().every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
  const fr=full.results.find(x=>x.module===cm),fi=full.inputs.find(x=>x.module===cm);
  ok("Clock_two_full_imported_examples",equal(fr.explicit_arguments,[6,11])&&equal(fi.explicit_arguments,[6,11])&&fr.returncode===0&&fr.source_git_blob==="b7b7f77ed07dd32bf82a457e7a04bbf610d06658");
  ok("Clock_no_output_command",equal(fr.command.slice(0,3),["lake","env","lean"])&&!fr.command.some(x=>x==="--run"||x==="-o"||x==="-i"||x==="-c"));
  ok("actual239_full_receipt_success",full.status==="ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED"&&full.full_example_count===29);
  ok("genuine239_ledger_unchanged",equal(full.ledger_before,full.ledger_after)&&full.ledger_before.bytes===10148&&full.ledger_before.sha256==="58b940bcd742fb434204e7056219ccaa1d7e52578c743601087868950c8e4dd3");
  ok("genuine239_ledger_identity",equal(D.reference_ledger.identity,refs["lean/.lake/kernel-replay-ok.json"])&&D.reference_ledger.identity.computed_git_blob==="f96ff5093e88ba8a05c919b83bb1702bd4e8c43c");
  ok("Foundation_absence_not_synthesized",M.known_absent_accepted_ledger_keys[fm]===fk&&D.reference_ledger.required_absent[fm]===fk&&D.accepted_modules[0].ledger_reference_membership.expected==="ABSENT");
  ok("Clock_future_raw_membership_required",D.reference_ledger.expected_present[cm]===ck&&D.accepted_modules[1].ledger_reference_membership.raw_ledger_body_locally_read===false);
  ok("raw_ledger_and_full_acceptance_not_claimed",I.reference.original239_raw_ledger===null&&I.reference.original239_raw_acceptance===null&&D.reference_ledger.raw_body_locally_read===false&&D.original239_full_acceptance_locally_read===false);
  ok("Foundation_historical_authority_exact_route",D.accepted_modules[0].acceptance_authority.member===I.reference.foundation_historical_authority_route);
  ok("Foundation_leaf_identity_is_binding_derived",Object.values(D.accepted_modules[0].acceptance_authority.identity).every(x=>x===null)&&D.accepted_modules[0].acceptance_authority.resolution.includes("a517dc"));
  const central=JSON.parse(I.reference.central_owner.source),owner=JSON.parse(I.reference.clock_owner.source);
  ok("central_owner_exact_identity",ident(I.reference.central_owner.source).computed_git_blob==="47438c0ba613448b9180b9e8dd20017d7324a369");
  ok("Foundation_registered_root",central.projects.Orbit196Basics.roots.includes(fm)&&central.projects.Orbit196Basics.modules.includes(fm));
  ok("central_owner_not_invented_in_old239",D.accepted_modules[0].registry_owner.original239_member_required===false&&D.accepted_modules[0].registry_owner.source==="FROZEN_CURRENT_CHECKOUT");
  ok("Clock_owner_exact_identity",ident(I.reference.clock_owner.source).computed_git_blob==="f3084b243543120b45b4df92bf8bffa17a2ccbee");
  ok("Clock_registered_root",owner[M.registry_key].roots.includes(cm)&&owner[M.registry_key].modules.includes(cm)&&ca.requested.every(x=>owner[M.registry_key].endpoint_modules[x]===cm));
  const bs=rawObject(I.reference.original239_full_imported_raw,"all441_product_fingerprints_before"),as=rawObject(I.reference.original239_full_imported_raw,"all441_product_fingerprints_after");
  const products=D.accepted_modules.flatMap(x=>x.products);
  ok("fourteen_distinct_retained_paths",products.length===14&&new Set(products.map(x=>x.path)).size===14);
  for(let i=0;i<products.length;i++) {
    const x=products[i],before=full.all441_product_fingerprints_before[x.path],after=full.all441_product_fingerprints_after[x.path],
          rawBefore=rawObject(bs,x.path),rawAfter=rawObject(as,x.path);
    ok("product_exact_size_sha:"+i,before.bytes===x.bytes&&before.sha256===x.sha256&&after.bytes===x.bytes&&after.sha256===x.sha256);
    ok("product_raw_integer_tokens_preserved:"+i,x.original_before_fingerprint_raw_json===rawBefore&&x.original_after_fingerprint_raw_json===rawAfter);
    ok("product_original_stat_equality:"+i,rawBefore.replace(/\s/g,"")===rawAfter.replace(/\s/g,""));
    ok("product_old_stat_epoch_separate:"+i,x.original_stat_epoch==="NATIVE239_IMPORTED_AUDIT"&&x.source_bytes_locally_read===false);
    ok("product_git_identity_not_invented:"+i,x.computed_git_blob===null);
    ok("product_exact_member_path:"+i,x.original239_member===x.path);
  }
  ok("Foundation_seven_product_reference",equal(products.slice(0,7).map(({path,bytes,sha256})=>({path,bytes,sha256})),I.reference.foundation_constants));
  ok("accepted_product_total_bytes",products.reduce((n,x)=>n+x.bytes,0)===15671223&&D.accepted_product_bytes===15671223);
  ok("minimal15_input_count_bytes",D.minimal_installed_input_count===15&&D.minimal_installed_input_bytes===15681371);
  ok("no_whole63_claim",D.whole_63_module_reauthentication_claimed===false);
  ok("exact15_creation_inverse",I.inverse.file_count===15&&I.inverse.stage_count===15&&I.inverse.position_count===15&&I.inverse.pairs.length===15);
  let copied=0;
  for(let i=0;i<I.inverse.pairs.length;i++) {
    const x=I.inverse.pairs[i],actual=F[x.path],after=ident(actual);
    ok("inverse_complete_after:"+i,x.after.source===actual&&x.forward.after_source===actual&&equal({bytes:x.after.bytes,computed_git_blob:x.after.computed_git_blob,sha256:x.after.sha256},after));
    ok("inverse_exact_absent_before:"+i,x.before.exists===false&&x.before.source===null&&x.inverse.restore_exists===false&&x.inverse.restore_source===null);
    ok("inverse_exact_guarded_remove:"+i,x.inverse.expected_after_git_blob===after.computed_git_blob&&x.inverse.destination===x.path&&x.forward.destination===x.path);
    if(x.origin){copied++;ok("immutable_copy_origin:"+i,x.origin.source===actual&&x.origin.computed_git_blob===after.computed_git_blob);}
  }
  ok("eight_unchanged_source_audit_copies",copied===8&&I.inverse.immutable_source_audit_copy_count===8);
  ok("zero_native_provider_ref_work",Object.values(N.operations).every(x=>x===0)&&Object.values(A.source_operations).every(x=>x===0));
  return {schema:"p196-two-eleven-three-four-native3-author-checks-v1",status:"PASS_SOURCE_DATA_INVERSE_ONLY",checks_passed:checks.length,checks,scope:{new_modules:3,full_endpoints:3,explicit_arguments:32,accepted_modules:2,accepted_products:14,final_minimal_products:35,exact_files:15,creation_inverse_stages:15},native:0,provider_acquisitions:0,ref_writes:0,qualification:"No Lean, product-byte acquisition, raw-ledger readback or future runtime admission is claimed."};
}