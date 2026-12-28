function verifyLeading312Semantics(by,H,G){
 const J=r=>JSON.parse(by[r].text),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),checks=[],C=(name,pass,detail={})=>checks.push({name,pass:!!pass,...detail});
 const O=J("current.outer"),B=J("baseline.outer"),F=J("source.plan"),R=J("input.required"),M=J("input.map"),IP=J("input.plan"),IR=J("input.receipt"),IA=J("input.root"),SA=J("source.admission"),SG=J("source.genuine"),API=J("api"),SP=J("source.api"),P=J("packet"),X=J("checkout"),S=J("source.staging"),CF=J("source.changed_files"),CR=J("source.commit_record"),FR=J("original-freeze-alias"),HC=J("helper_contract");
 const name="P196.NeutralNineCap.EightBulkThreeTwelvePrefixExclusion",prefix="P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion",crop="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
 const target=F.modules[name],source=by["source.text"].text,wf=by["current.workflow"].text,w=by["current.wrapper"].text,pack=by["current.packer"].text,restore=by["current.restore"].text,asm=by["current.assembler"].text;
 const pinOk=(p,r)=>p?.git_blob===by[r].pin.git_blob&&p.sha256===by[r].pin.sha256&&p.bytes===by[r].pin.bytes;
 const contract={pairs:624,modules_sha256:by["input.map"].pin.sha256,intake_receipt_sha256:by["input.receipt"].pin.sha256,source_plan_sha256:by["input.plan"].pin.sha256};
 C("input.actual_admission_status",IA.status==="ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_PREFIX_CLOCK");
 for(const [k,r]of [["map","input.map"],["receipt","input.receipt"],["plan","input.plan"],["required102","input.required"]])C("input.actual_pin."+k,pinOk(IA.actual[k],r));
 C("input.admitted624",IA.actual.count===624&&Object.keys(M).length===624&&IR.pairs===624&&IP.transport_artifact.accepted_pair_count===624);
 C("input.exact_added_prefix",IA.actual.added_module===prefix&&eq(IA.actual.added_record,M[prefix])&&IA.actual.complete_existing_records_unchanged===623);
 C("input.theorem_authority",pinOk(IA.actual.accepted_theorem_root,"input.prefix_acceptance"));
 const prefixAcceptance=J("input.prefix_acceptance");
 C("input.prefix_record_matches_acceptance",M[prefix].source_sha256===prefixAcceptance.source.sha256&&M[prefix].object_sha256===prefixAcceptance.object.sha256&&prefixAcceptance.strict_object_and_replayed_object_identical===true);
 C("input.no_new_mathematical_credit",IR.compilers_invoked===0&&IR.checkers_invoked===0&&IR.graph_queries_invoked===0);
 C("input.receipt_hash_links",IR.source_plan_sha256===by["input.plan"].pin.sha256&&IR.modules_sha256===by["input.map"].pin.sha256&&eq(IR.artifact,IP.transport_artifact));
 C("input.native_contract",eq(contract,O.accepted_input)&&eq(contract,F.native_input)&&eq(contract,FR.actual_input)&&eq(contract,S.native_input)&&eq(contract,HC.contract));
 C("input.plan_status",IP.status==="ORIGINAL_PREFIX_CLOCK_PASSED_NATIVE_BATCH_INPUT_PLAN");
 for(const [m,r]of Object.entries(M)){
  C("input.complete_record."+m,Array.isArray(r.imports)&&typeof r.source==="string"&&typeof r.object==="string"&&/^[0-9a-f]{64}$/.test(r.source_sha256)&&/^[0-9a-f]{64}$/.test(r.object_sha256)&&r.source.endsWith(".lean")&&r.object.endsWith(".olean"));
 }
 C("required.exact_count",R.count===102&&R.original_required_count===100&&R.accepted_crop_count===1&&R.accepted_prefix_clock_count===1&&Object.keys(R.records).length===102);
 C("required.target_not_input",!Object.hasOwn(M,name)&&!Object.hasOwn(R.records,name));
 C("required.two_accepted_extensions",Object.hasOwn(R.records,crop)&&Object.hasOwn(R.records,prefix));
 C("required.no_external_pending",eq(R.pending_external_providers,[])&&eq(F.scope.pending_external_source_dependencies,[])&&eq(P.dependency_scope.pending_external_providers,[]));
 C("required.scope_counts",F.scope.accepted_dependency_count===102&&F.scope.original_dependency_count===100&&F.scope.accepted_Crop_dependency_count===1&&F.scope.accepted_Prefix_dependency_count===1);
 const closure=new Set(),active=new Set();
 function visit(m){if(!m.startsWith("P196."))return;if(closure.has(m))return;if(active.has(m))throw Error("Import cycle "+m);active.add(m);if(!M[m])throw Error("Missing accepted import "+m);for(const d of M[m].imports)visit(d);active.delete(m);closure.add(m);}
 for(const d of target.imports)visit(d);
 C("required.independently_derived_transitive_closure",eq([...closure].sort(),Object.keys(R.records).sort())&&closure.size===102);
 C("required.order_exact_set",R.order.length===102&&new Set(R.order).size===102&&eq([...R.order].sort(),[...closure].sort()));
 const prior=new Set();
 for(const m of R.order){C("required.topological."+m,R.records[m].imports.filter(d=>d.startsWith("P196.")).every(d=>prior.has(d)));prior.add(m);}
 for(const [m,r]of Object.entries(R.records)){
  C("required.full_actual_record."+m,eq(r,M[m]));
  C("required.full_staging_record."+m,eq(r,S.accepted_dependency_bindings[m]));
 }
 C("required.staging_complete_set",eq(Object.keys(S.accepted_dependency_bindings).sort(),[...closure].sort()));
 C("required.current_API_complete",pinOk(API.complete_required102,"input.required"));
 C("required.current_outer_names",eq([...O.scope.required_project_dependency_names].sort(),[...closure].sort()));
 C("source.root_status",SA.status==="PASS_SOURCE_ONLY_READY_FOR_FIRST_NATIVE_CONTROL_REVIEW"&&SA.counts.modules===1&&SA.counts.endpoints===1&&SA.counts.new_accepted_modules===0);
 C("source.genuine_reused",SG.status==="PASS_GENUINE_SOURCE_API_AND_CUSTODY_UNCOMPILED"&&pinOk(SG.source,"source.text")&&pinOk(O.scope.source_review_roles[0].review,"source.genuine"));
 C("source.complete_fixed_plan",pinOk(SA.source_plan,"source.plan")&&pinOk(O.scope.prepared_source_plan,"source.plan"));
 C("source.actual_freeze",eq(SA.actual_freeze,FR));
 for(const k of ["source_commit","source_tree"])C("source.local_tuple."+k,FR[k]===O.proof[k]&&CR[k]===FR[k]);
 C("source.local_neverremote",O.scope.source_bundle_only.remote_source_object_fetch_permitted===false&&CR.remote_ref_mutations===0);
 C("source.plan_digest_length_path",O.proof.plan_sha256===by["source.plan"].pin.sha256&&O.proof.plan_bytes===by["source.plan"].pin.bytes&&O.proof.plan_path===FR.source_plan.path&&FR.source_input_plan_sha256===O.proof.plan_sha256);
 C("source.bundle_metadata",O.proof.source_bundle.sha256===FR.bundle.sha256&&O.proof.source_bundle.bytes===FR.bundle.bytes&&O.scope.source_bundle_only.git_blob==="ddab8e9025dd3d3f88d0cc89ab6f7df35f8c508b");
 C("source.one_target",eq(F.target_order,[name])&&eq(Object.keys(F.modules),[name])&&eq(O.proof.target_order,[name])&&O.proof.target_count===1&&O.proof.endpoint_count===1);
 C("source.target_bytes",target.sha256===by["source.text"].pin.sha256&&target.bytes===by["source.text"].pin.bytes&&pinOk(R.source,"source.text"));
 C("source.exact_import",eq(target.imports,[prefix])&&eq([...source.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]),target.imports));
 C("source.exact_options",eq([...source.matchAll(/^set_option [^\n]+/gm)].map(m=>m[0]),target.options));
 const namespace=source.match(/^namespace (\S+)$/m)?.[1],prints=[...source.matchAll(/^#print axioms (\S+)\s*$/gm)],closing=source.lastIndexOf("\nend "+namespace);
 C("source.endpoint",eq(prints.map(m=>m[1].includes(".")?m[1]:namespace+"."+m[1]),target.endpoints)&&target.endpoints.length===1&&prints.every(m=>m.index>source.indexOf("namespace "+namespace)&&m.index<closing));
 C("source.complete_public_type",eq(API.complete_public_types,SP.public_types)&&eq(API.complete_public_types,SG.public_types)&&eq(API.complete_public_types,P.complete_public_types));
 for(const t of API.complete_public_types){C("source.header."+t.name,source.includes(t.header+" := by")&&eq(G.textPin(t.header),t.pin));}
 C("source.raw_gate_token_scan",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(source));
 C("source.no_companion_targets",F.target_counts.modules===1&&F.target_counts.new_proof_modules===1&&F.target_counts.literal_data_modules===0&&F.target_counts.restoration_modules===0&&F.target_counts.printed_endpoints===1);
 C("source.staging_count",S.selected_target_count===1&&S.selected_endpoint_count===1&&S.accepted_dependency_count===102&&S.writes.length===28);
 C("source.changed_files_binding",FR.changed_files_sha256===by["source.changed_files"].pin.sha256&&FR.staging_review_sha256===by["source.staging"].pin.sha256&&FR.source_validation_sha256===by["source.validation"].pin.sha256);
 C("source.no_preparation_proof_execution",S.compiler_invoked===false&&S.checker_invoked===false&&S.catalog_invoked===false&&S.new_acceptance_claimed===false);
 const changedMap=Object.fromEntries(CF.files.map(x=>[x.path,x]));
 for(const row of S.writes){const c=changedMap[row.path];C("source.original_write."+row.path,!!c&&row.bytes===c.bytes&&row.sha256===c.sha256);}
 const obligations=[...Object.values(F.modules),...F.evidence,...F.support_files];
 C("source.complete_frozen_obligation_count",obligations.length===513&&F.evidence.length===483&&F.support_files.length===29);
 C("source.obligations_unique",new Set(obligations.map(x=>x.path)).size===obligations.length);
 for(const o of obligations)C("source.frozen_file_contract."+o.path,typeof o.path==="string"&&!o.path.startsWith("/")&&!o.path.split("/").includes("..")&&Number.isSafeInteger(o.bytes)&&o.bytes>=0&&/^[0-9a-f]{64}$/.test(o.sha256));
 const helperRoles=[["input.validator","current_validator"],["input.historical_validator","historical_validator"]];
 for(const [r,k]of helperRoles){
  const h=HC[k];C("helper.contract."+k,pinOk(h,r));
  const support=F.support_files.find(x=>x.path===h.path),write=S.writes.find(x=>x.path===h.path),change=CF.files.find(x=>x.path===h.path),install=F.leading_three_twelve_prefix624_staging.source_control_installations.find(x=>x.path===h.path);
  for(const [kind,x]of [["support",support],["original_staging",write],["actual_changed_files",change],["installation",install]])C("helper."+k+"."+kind,!!x&&x.sha256===h.sha256&&x.bytes===h.bytes);
 }
 C("helper.current_input_and_result",F.intake_sha256===HC.current_validator.sha256&&F.required_result_intake.sha256===HC.current_validator.sha256&&F.required_result_intake.bytes===HC.current_validator.bytes&&F.intake_path===HC.current_validator.path);
 C("helper.transport_pair",pinOk(HC.transport,"current.restore")&&O.helpers.content_transport.sha256===by["current.restore"].pin.sha256);
 C("helper.wrapper_current_pin",w.includes('INTAKE = "'+by["input.validator"].pin.sha256+'"'));
 C("helper.packer_current_result_pin",pack.includes('RESULT_INTAKE = "'+by["input.validator"].pin.sha256+'"'));
 C("helper.transport_current_pin",restore.includes('INTAKE_SHA = "'+by["input.validator"].pin.sha256+'"'));
 C("helper.c458_loader_retained",by["input.validator"].text.includes('HISTORICAL_AFTER622_SHA = "'+by["input.historical_validator"].pin.sha256+'"')&&by["input.validator"].text.includes("intake_after_scalar_moving622_c458_history.py"));
 for(const key of ["intake_path","intake_sha256","utility_path","utility_sha256","legacy_intake_path","legacy_intake_sha256","runtime","limits"])C("helper.exact_input_plan_guard."+key,eq(F[key],IP[key]));
 C("helper.future_result_no_swap",F.required_result_intake.path===F.intake_path&&O.proof.intake_sha256===F.intake_sha256);
 C("helper.wrapper_packer_current_digest",w.includes('assert helper["sha256"] == "'+by["current.packer"].pin.sha256+'"')&&O.helpers.packer.sha256===by["current.packer"].pin.sha256&&wf.includes("assert plan['helpers']['packer']['sha256']=='"+by["current.packer"].pin.sha256+"'"));
 C("helper.wrapper_transport_current_digest",w.includes('assert b["sha256"] == "'+by["current.restore"].pin.sha256+'"'));
 const frozenValidator=HC.current_validator.path,historicalValidator=HC.historical_validator.path;
 C("helper.siblings_adjacent",frozenValidator.slice(0,frozenValidator.lastIndexOf("/"))===historicalValidator.slice(0,historicalValidator.lastIndexOf("/")));
 const d=J("input.parts"),baseparts=J("unchanged.231a61d6fe8ad07bba05bbd83032af0114ffaf2a"),packReceipt=J("input.pack_receipt"),xp=new Map(X.paths.map(x=>[x.path,x]));
 C("transport.parts67",d.parts.length===67&&d.artifact_id===18014932510&&d.original_crc32===1648841330);
 C("transport.exact_archive",O.intake_transport.delta_archive.sha256===d.original_member_sha256&&O.intake_transport.delta_archive.bytes===d.original_member_bytes&&d.original_member_git_blob_created===false);
 C("transport.original_packed_route",d.all_original_member_bytes_preserved===true&&d.recompression===false&&d.inner_archive_expanded===false);
 let offset=0;
 for(const [i,part]of d.parts.entries()){const p=xp.get(part.path);C("transport.part."+i,part.offset===offset&&!!p&&p.pin.git_blob===part.git_blob_sha&&p.pin.sha256===part.sha256&&p.pin.bytes===part.bytes&&p.opaque===true);offset+=part.bytes;}
 C("transport.contiguous_total",offset===d.original_member_bytes);
 C("transport.pack_receipt_pin",d.pack_receipt_binding.pack_receipt.sha256===by["input.pack_receipt"].pin.sha256&&d.pack_receipt_binding.pack_receipt.bytes===by["input.pack_receipt"].pin.bytes);
 C("transport.actual_metadata_tuple",eq(d.pack_receipt_binding.original_accepted_input_observed,contract));
 for(const row of d.pack_receipt_binding.original_metadata_bindings.slice(0,3)){const role=row.member.endsWith("modules.json")?"input.map":row.member.endsWith("source_pins.json")?"input.plan":"input.receipt";C("transport.original_metadata."+row.member,row.git_blob_sha===by[role].pin.git_blob&&row.sha256===by[role].pin.sha256&&row.bytes===by[role].pin.bytes);}
 const baseDir=O.intake_transport.parts_manifest.path.slice(0,-"PARTS.json".length);
 for(const [i,part]of baseparts.parts.entries()){const p=xp.get(baseDir+part.path);C("transport.base_part."+i,!!p&&p.pin.sha256===part.sha256&&p.pin.bytes===part.bytes&&p.opaque===true);}
 C("transport.base_archive",baseparts.archive_sha256===O.intake_transport.archive.sha256&&baseparts.archive_bytes===O.intake_transport.archive.bytes);
 C("transport.assembler_contract",asm.includes("ZIP_SHA='"+d.original_member_sha256+"'")&&asm.includes("ZIP_BYTES="+d.original_member_bytes)&&asm.includes("len(m['parts'])==67")&&asm.includes("m['artifact_id']==18014932510"));
 C("transport.no_uncreated_checkout",!X.paths.some(x=>x.pin.git_blob==="cfc6e305eece63bad24bfd08534ff71cbacd7ca2")&&!X.paths.some(x=>x.path===O.intake_transport.delta_archive.path));
 const pathSet=new Set(X.paths.map(x=>x.path));
 for(const [k,h]of Object.entries(O.helpers))C("consumer.helper."+k,pathSet.has(h.path)&&xp.get(h.path).pin.sha256===h.sha256&&xp.get(h.path).pin.bytes===h.bytes);
 for(const [k,h]of [["wrapper",O.wrapper],["source_bundle",O.proof.source_bundle],["delta_parts",O.intake_transport.delta_parts_manifest],["base_parts",O.intake_transport.parts_manifest],["pack_receipt",O.intake_transport.original_delta_pack_receipt],["base_inventory",O.intake_transport.inventory]])C("consumer."+k,pathSet.has(h.path)&&xp.get(h.path).pin.sha256===h.sha256&&xp.get(h.path).pin.bytes===h.bytes);
 C("consumer.all_ordinary_runtime_bodies",X.paths.filter(x=>!x.opaque).every(x=>Object.values(by).some(v=>v.pin.git_blob===x.pin.git_blob&&v.full_readback&&v.pin.sha256===x.pin.sha256&&v.pin.bytes===x.pin.bytes)));
 C("runtime.old_artifact_exact",eq(O.runtime_artifact,B.runtime_artifact));
 C("runtime.outer_limits_unchanged",eq(O.limits,B.limits));
 C("runtime.proof_limits",eq(F.limits,IP.limits)&&F.limits.proof_action_cpu_seconds===1200&&F.limits.proof_action_wall_seconds===1210&&F.limits.address_space_bytes===8589934592&&F.limits.cpu_affinity_count===1&&F.limits.threads===1);
 C("runtime.compiler_checker_unchanged",O.proof.compiler_sha256===B.proof.compiler_sha256&&O.proof.checker_sha256===B.proof.checker_sha256&&O.proof.controller_sha256===B.proof.controller_sha256&&O.proof.utility_sha256===B.proof.utility_sha256);
 C("runtime.workflow_budget",wf.includes("timeout-minutes: 360")&&[...wf.matchAll(/^        timeout-minutes: (\d+)$/gm)].reduce((n,m)=>n+Number(m[1]),0)===359);
 C("runtime.first_attempt_guards",w.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"')&&wf.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'"));
 C("runtime.path_trigger",wf.includes("branches: ["+P.branch+"]")&&wf.includes("      - "+P.workflow)&&wf.includes("      - "+P.control_directory+"/**"));
 C("runtime.trigger_files_are_new",P.pre_packet_files.some(x=>x.path===P.workflow)&&P.pre_packet_files.some(x=>x.path===P.control_directory+"/run_native.py"));
 const util=by["unchanged.deed45c8ca9bcf6ae7815250c20e8e7b1945c673"].text,gate=by["unchanged.3dbbd4bc26a1e82d2e1f5155fc3855a2749eee3e"].text;
 C("gate.fixed_full_source",F.runner_sha256===by["unchanged.3dbbd4bc26a1e82d2e1f5155fc3855a2749eee3e"].pin.sha256&&O.proof.controller_sha256===F.runner_sha256);
 C("gate.strict_target_only",util.includes("for index, name in enumerate(c['target_order']):")&&util.includes("'-DwarningAsError=true'"));
 C("gate.same_object_replay",util.includes("'official-same-object-replay-'")&&util.includes("target['object_unchanged_after_replay'] = sha(obj) == generated[name]"));
 C("gate.imported_axiom_audit",util.includes("'#print axioms ' + e")&&util.includes("target['axioms'] == target['build_axioms']")&&util.includes("check_inputs()"));
 C("gate.no_accepted_recompile",gate.includes('set(modules)')&&w.includes('set(recovered["modules"]).isdisjoint(proof_plan["modules"])')&&F.scope.accepted_sources_recompiled===false&&F.scope.accepted_sources_replayed===false);
 C("gate.fresh_object_paths",gate.includes('assert not target.exists() and not intake.file_at(payload, binding["object"]).exists()')&&w.includes("assert not out.exists()"));
 C("gate.complete_frozen_file_guards",gate.includes('list(plan["modules"].values()) + list(plan["evidence"]) + list(plan["support_files"])')&&gate.includes('source.stat().st_size == item["bytes"]'));
 C("gate.original_failure_preserved",wf.includes("if: always() && steps.restore.outcome == 'success' && steps.gate.outcome != 'skipped'")&&wf.includes("include-hidden-files: true")&&wf.includes("/history/**")&&wf.includes("original_package_still_required"));
 C("gate.no_type_print_claim",API.type_audit_qualification.includes("No imported full-type printing")&&P.proof_gate.type_qualification.includes("no imported full-type printing"));
 const diag=J("baseline.diagnosis");
 C("baseline.actual_run_job",diag.native_producer.run_id===52203175711&&diag.native_producer.job_id===161429470597&&diag.strict_result.exit_code===1&&diag.strict_result.accepted_endpoints===0);
 C("baseline.no_success_overclaim",API.executed_baseline.conclusion==="failure"&&API.executed_baseline.failure_scope.includes("restoration")&&API.executed_baseline.failure_scope.includes("strict"));
 C("final.no_native_or_kernel_claim",Object.values(P.actual_native).every(v=>v===null)&&P.source_compiled===false&&API.actual_native_result===null);
 return{schema:"p196.leading312-native01-independent-source-input-helper-semantics.v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",checks,failures:checks.filter(x=>!x.pass),counts:{checks:checks.length,actual_input:624,required:102,target:1,endpoints:1,frozen_source_files:513,opaque_delta_parts:67,runtime_paths:97},source_mathematics_reused:true,original_requests:0,opaque_body_reads:0,local_remote_gets:0,runtime_actions:0,ref_actions:0};
}
