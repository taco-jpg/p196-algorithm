function verifySixth03Native(E,index,hashText){
  "use strict";
  const checks=[], failures=[];
  const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
  const equal=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  function check(id,ok,detail){const r={check:id,result:ok?"PASS":"FAIL",detail};checks.push(r);if(!ok)failures.push(r);}
  const parsed={}, pins={};
  for(const r of index.records){
    const t=E[r.role];
    check("readback."+r.role,typeof t==="string",r.pin);
    if(typeof t!=="string")throw Error("Missing evidence "+r.role);
    const pin=hashText(t);pins[r.role]=pin;
    check("identity."+r.role,equal(pin,r.pin),{expected:r.pin,observed:pin});
    parsed[r.role]=r.kind==="json"?JSON.parse(t):t;
  }
  const p=parsed.publication,fs=p.files,byPath=new Map(fs.map(f=>[f.path,f]));
  const prefix="reports/research/EightSixth03Carry624Native01/52173257909/";
  const hp=prefix+"original_output/history/e8-native-fixed-carry624-sixth03-52173257909/";
  const mod="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile";
  const ep="NeutralNineCap.EightBulkPhaseNineSixthProfile.returning_phase_nine_upper_sixth_profile";
  const sourcePath="payload/sources/"+mod.replaceAll(".","/")+".lean";
  const objectPath="payload/lib/"+mod.replaceAll(".","/")+".olean";
  const m=parsed.master,t=parsed.target,sp=parsed.source_plan,wp=parsed.wrapper_plan;
  const map=parsed.input_map,ip=parsed.input_plan,ir=parsed.input_receipt,d=parsed.required_dependencies;
  const ctx=parsed.context,sm=parsed.source_semantic,api=parsed.source_API,genuine=parsed.source_genuine;
  const artifact=parsed.artifacts,scope=wp.scope,contract=sp.native_input,freeze=parsed.freeze;
  check("collector.status",p.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF",p.status);
  check("collector.unique-original-file-count",fs.length===1956&&byPath.size===1956&&p.complete_member_count===1956,{files:fs.length,unique:byPath.size});
  check("collector.fixed-native-producer",p.original_head==="0dee579d163d21e6ef60b6fa015dbfbff981211e"&&p.original_run===52173257909&&p.original_job===161333094714&&p.original_attempt===1,{head:p.original_head,run:p.original_run,job:p.original_job,attempt:p.original_attempt});
  check("collector.fixed-collector",p.publisher_commit==="be502aea54e89d4b0b70a0c33fffec002f341beb"&&p.publisher_run===52179098554,{head:p.publisher_commit,run:p.publisher_run});
  check("collector.terminal",parsed.terminal.run.id===52179098554&&parsed.terminal.run.head_sha===p.publisher_commit&&parsed.terminal.run.status==="completed"&&parsed.terminal.run.conclusion==="success",{id:parsed.terminal.run.id,status:parsed.terminal.run.status,conclusion:parsed.terminal.run.conclusion});
  check("collector.output-tree",p.output_tree==="469b45a27f4e8109f8ccc0f99778afdc13da5ea6"&&p.current_tree===p.output_tree,p.output_tree);
  check("collector.metadata-only",p.metadata_only===true&&p.proof_calls===0&&p.intake_calls===0&&p.source_helper_calls===0&&p.ref_writes===0&&p.commit_writes===0,{proof_calls:p.proof_calls,intake_calls:p.intake_calls,source_helper_calls:p.source_helper_calls,ref_writes:p.ref_writes,commit_writes:p.commit_writes});
  check("collector.original-archive-identities",equal(p.artifacts.map(a=>({id:a.artifact_id,bytes:a.bytes,sha256:a.sha256})),[
    {id:18002476681,bytes:359,sha256:"c654780baa61b6c63a787edd8159c42eae642e5698c84ecf4eb15d3f65f313e5"},
    {id:18002532410,bytes:114386171,sha256:"ceaebf6ed36ae9a4f719fc717b3faec4ca4929eaa5d34eaec306eca669f9f0aa"}]),p.artifacts);
  const rb=parsed.root_original_binding,rw=parsed.root_whole_manifest;
  check("root-custody.binding",equal(rb.publication,pins.publication)&&equal(rb.whole,pins.root_whole_manifest)&&equal(rb.terminal,pins.terminal),{publication:rb.publication,whole:rb.whole,terminal:rb.terminal});
  check("root-custody.original-consumption",rb.originals_and_own_log==="CONSUMED_FOREVER"&&rb.own_receipt==="18004136186 UNREQUESTED_UNNECESSARY",{originals:rb.originals_and_own_log,own_receipt:rb.own_receipt});
  check("root-custody.exact-subtree",rb.subtree.sha==="ff6ef9d33adc2526e3dcfc478625d209a59d1f8d"&&rb.subtree.path===prefix.slice(0,-1)&&rb.subtree.files===1956,rb.subtree);
  check("root-custody.reused-whole-audit",rw.status==="PASS_ALL_PARTS_FULL_READBACK"&&rw.check_count===32599&&rw.complete_changed_nodes===276&&rw.files===1956&&equal(rw.failures,[])&&rw.opaque_body_reads===0,{status:rw.status,checks:rw.check_count,nodes:rw.complete_changed_nodes,files:rw.files,failures:rw.failures});
  check("root-custody.audit-subject",rw.subject.tree===p.output_tree&&rw.subject.parent===p.publisher_commit&&rw.subject.base_tree===p.base_tree,rw.subject);
  check("root-custody.uncreated-whole-not-used",rw.reconstructed_whole.git_blob==="ec1089078792a9a85f1a562a32915c048b34bcc9"&&rw.reconstructed_whole.git_blob_created===false&&rw.reconstructed_whole.never_fetch_uncreated_git_blob===true&&rw.part_count===12&&rw.parts.length===12,rw.reconstructed_whole);
  check("source.original-body",pins.source.git_blob==="b304c3c54993e8542698863a5a7d742bd8d02435"&&pins.source.sha256==="e90862d7795f5cf055155233f7952622e26b9c8e8d279ba3c2590c63d0ad32db"&&pins.source.bytes===24125,pins.source);
  for(const name of ["source_packet","source_API","source_genuine"]){
    check("source.authority."+name,parsed[name].source.git_blob===pins.source.git_blob&&parsed[name].source.sha256===pins.source.sha256&&parsed[name].source.bytes===pins.source.bytes,parsed[name].source);
  }
  check("source.packet-location",parsed.source_packet.source.module===mod&&parsed.source_packet.source.path==="source/EightBulkPhaseNineSixthProfile.lean"&&parsed.source_packet.source.canonical_installation_path===sp.modules[mod].path,parsed.source_packet.source);
  check("source.genuine-status",genuine.status==="PASS_SOURCE_MATHEMATICS_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",genuine.status);
  check("source.genuine-current-packet",equal(genuine.source_packet,pins.source_packet)&&equal(genuine.api,pins.source_API),{packet:genuine.source_packet,api:genuine.api});
  check("source.admitted-freeze-status",sm.status==="PASS_ACTUAL_SOURCE_FREEZE_ADMITTED_FOR_FIRST_NATIVE_GATE"&&sm.all_independent_checks_pass===true&&sm.independent_check_count===2236,{status:sm.status,count:sm.independent_check_count});
  check("source.semantic-exact-current-target",sm.sources.length===1&&sm.sources[0].git_blob===pins.source.git_blob&&equal(sm.target_order,[mod]),sm.sources);
  check("source.semantic-current-authorities",equal(sm.current_target_source_packet,pins.source_packet)&&equal(sm.current_target_source_API,pins.source_API)&&equal(sm.current_target_source_genuine,pins.source_genuine),{packet:sm.current_target_source_packet,api:sm.current_target_source_API,genuine:sm.current_target_source_genuine});
  check("source.frozen-plan",equal(sm.actual.frozen_plan,pins.source_plan)&&equal(sm.actual.freeze_receipt,pins.freeze),{plan:sm.actual.frozen_plan,freeze:sm.actual.freeze_receipt});
  check("source.historical-failure-excluded",sm.exclusions.failed_historical_Sixth02.git_blob==="2770c3fcd05a0c40e27e5f008e7fb45f835fa6f0"&&sm.exclusions.accepted_input_has_current_Sixth_pair===false,sm.exclusions);
  for(const decl of api.current_declarations){
    check("source.declaration."+decl.name,parsed.source.slice(decl.start,decl.end)===decl.text&&equal(hashText(decl.text),decl.pin),{start:decl.start,end:decl.end,pin:decl.pin});
    check("source.header."+decl.name,decl.text.startsWith(decl.header),{header:decl.header});
  }
  check("source.declaration-count",api.current_declarations.length===18,api.current_declarations.length);
  check("source.exact-public-type",api.public_endpoints.length===1&&api.public_endpoints[0].name===ep&&parsed.source.includes(api.public_endpoints[0].header)&&equal(api.public_endpoints,genuine.public_endpoints),api.public_endpoints);
  const expectedHeader="theorem returning_phase_nine_upper_sixth_profile\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length)\n    (ha : capCell k R 9 4=6)\n    (hb : capCell k R 9 3=10)\n    (hc : capCell k R 9 2=10)\n    (hd : capCell k R 9 1=6) :\n    UpperSixthProfile\n      (capCell k R 9 5) (fifthLastLowAtNine k R)\n      (capCell k R 9 6) (sixthLastLowAtNine k R)\n      (sixthLastLowAtTen k R) (fifthLastLowAtEleven k R) :=";
  check("source.statement-scope",api.public_endpoints[0].header===expectedHeader,{header:expectedHeader,interpretation:"SAME positive 304*k returning caps; width >= 6; supplied last four phase-nine cap cells 6,10,10,6; necessary UpperSixthProfile only."});
  const imports=[...parsed.source.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
  check("source.imports",equal(imports,["P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"])&&equal(imports,sp.modules[mod].imports),imports);
  check("source.no-forbidden-tokens",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(parsed.source),"Exact raw-source gate predicate.");
  const options=[...parsed.source.matchAll(/^set_option .+$/gm)].map(x=>x[0]);
  check("source.unchanged-options",equal(options,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"])&&equal(options,sp.modules[mod].options),options);
  const ownPrints=[...parsed.source.matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
  check("source.exact-one-print",equal(ownPrints,["returning_phase_nine_upper_sixth_profile"]),ownPrints);
  check("scope.only-new-one-target",equal(sp.target_order,[mod])&&equal(Object.keys(sp.modules),[mod])&&equal(sp.modules[mod].endpoints,[ep])&&equal(m.new_mathematical_targets,[mod])&&equal(m.completed_targets,[mod])&&equal(Object.keys(m.targets),[mod]),{order:sp.target_order,completed:m.completed_targets});
  check("scope.no-restoration-or-literal-target",equal(m.restoration_only_targets,[])&&equal(m.literal_data_targets,[])&&equal(m.restoration_modules_accepted,[])&&equal(m.literal_data_modules_accepted,[])&&m.restored_endpoint_count===0&&m.new_endpoint_count===1,m.proposed_target_counts);
  check("scope.exact-counts",equal(m.proposed_target_counts,sp.target_counts)&&m.proposed_target_counts.modules===1&&m.proposed_target_counts.new_proof_modules===1&&m.proposed_target_counts.printed_endpoints===1,m.proposed_target_counts);
  check("scope.input-only-accepted-proofs",m.existing_pairs_compilation===false&&m.existing_pairs_replay===false&&m.graph_query_invoked===false&&m.normalization_export_invoked===false,{compile:m.existing_pairs_compilation,replay:m.existing_pairs_replay,graph:m.graph_query_invoked,normalization:m.normalization_export_invoked});
  check("scope.global-verdict",m.p196_status==="UNDECIDED"&&m.native_rank_outcome==="UNKNOWN_SEPARATE_ATTEMPT",{p196:m.p196_status,native_rank:m.native_rank_outcome});
  check("freeze.local-source-only-identities",freeze.source_commit==="15599bf7ef01901a0b54eb4494cc5fc1515c47e0"&&freeze.source_tree==="817aedaeb44bd719a3ce7f87b409f3868b0d8718"&&freeze.parent_commit==="8e23fccf16d0e1326d8f7c7d0a2a8791f3c67d65"&&freeze.bundle_base==="d788998ed6ac44d7ec5c3549ab48990e47ec417d",{commit:freeze.source_commit,tree:freeze.source_tree,parent:freeze.parent_commit,base:freeze.bundle_base});
  check("freeze.native-context",ctx.source_commit===freeze.source_commit&&ctx.source_tree===freeze.source_tree&&ctx.source_bundle_base_commit===freeze.bundle_base&&ctx.source_bundle_sha256===freeze.bundle.sha256&&ctx.source_plan_sha256===pins.source_plan.sha256,ctx);
  check("freeze.saved-local-observations",parsed.native_head.trim()===freeze.source_commit&&parsed.native_tree.trim()===freeze.source_tree,{head:parsed.native_head.trim(),tree:parsed.native_tree.trim()});
  check("freeze.bundle-metadata-only",freeze.bundle.sha256==="731f470d17dde1c67b9e5313672a40d5fc345328238d101d89012084862addf3"&&freeze.bundle.bytes===5332798&&equal(wp.proof.source_bundle,{path:"research/ci/e8_sixth03_carry624_native01_v1/assets/sixth03_carry624_source.bundle",sha256:freeze.bundle.sha256,bytes:freeze.bundle.bytes}),freeze.bundle);
  check("freeze.bundle-verification",parsed.native_bundle.status==="PASS"&&parsed.native_bundle.exit_code===0&&parsed.native_bundle.stdout_sha256===pins.native_bundle_stdout.sha256&&parsed.native_bundle.stderr_sha256===pins.native_bundle_stderr.sha256&&parsed.native_bundle_stdout.includes(freeze.source_commit+" refs/heads/"+freeze.branch)&&parsed.native_bundle_stdout.includes(freeze.bundle_base),parsed.native_bundle);
  check("freeze.plan-exact",freeze.source_plan.sha256===pins.source_plan.sha256&&freeze.source_plan.bytes===pins.source_plan.bytes&&freeze.source_input_plan_sha256===pins.source_plan.sha256&&wp.proof.plan_sha256===pins.source_plan.sha256&&wp.proof.plan_bytes===pins.source_plan.bytes,freeze.source_plan);
  check("freeze.preparation-historical-flags",freeze.all_new_targets_uncompiled===true&&freeze.compiler_invocations===0&&freeze.checker_invocations===0&&freeze.new_acceptance_claimed===false,{interpretation:"Historical source-preparation claims; later native receipts establish the current result."});
  const expectedContract={intake_receipt_sha256:pins.input_receipt.sha256,modules_sha256:pins.input_map.sha256,pairs:624,source_plan_sha256:pins.input_plan.sha256};
  for(const [name,value] of Object.entries({plan:contract,master:m.native_input_contract,wrapper:wp.accepted_input,freeze:freeze.actual_input,dependencies:d.input,source_semantic:sm.accepted_input.contract}))
    check("input.contract."+name,equal(value,expectedContract),value);
  check("input.admitted-authority",parsed.input_admission.status==="ACCEPTED_DISTINCT_CARRY_DERIVED_TAIL624_FROM_EXACT_ORIGINAL_OUTPUT"&&equal(parsed.input_admission.actual_input.map,pins.input_map)&&equal(parsed.input_admission.actual_input.receipt,pins.input_receipt)&&equal(parsed.input_admission.actual_input.plan,pins.input_plan),parsed.input_admission.actual_input);
  check("input.exact-map-cardinality",Object.keys(map).length===624&&Object.keys(m.verified_import_bindings).length===624&&m.reused_source_object_pairs===624,{map:Object.keys(map).length,master:Object.keys(m.verified_import_bindings).length});
  check("input.exact-record-key-set",equal(Object.keys(map).sort(),Object.keys(m.verified_import_bindings).sort()),{count:624});
  check("input.current-target-absent",!Object.hasOwn(map,mod)&&parsed.input_admission.excluded===mod,{target:mod,absent:!Object.hasOwn(map,mod)});
  check("input.receipt-kind",ir.pairs===624&&ir.accepted_target_count===1&&ir.reused_existing_pair_count===623&&ir.parent_master_status==="failed"&&ir.modules_sha256===pins.input_map.sha256&&ir.source_plan_sha256===pins.input_plan.sha256,{pairs:ir.pairs,accepted:ir.accepted_target_count,reused:ir.reused_existing_pair_count,parent_master:ir.parent_master_status});
  check("input.no-proof-during-intake",ir.compilers_invoked===0&&ir.checkers_invoked===0&&ir.graph_queries_invoked===0&&ir.new_mathematical_results_in_this_intake===0, {compile:ir.compilers_invoked,checker:ir.checkers_invoked,graph:ir.graph_queries_invoked,new_results:ir.new_mathematical_results_in_this_intake});
  for(const [name,r] of Object.entries(map)){
    check("input.full-record."+name,equal(r,m.verified_import_bindings[name]),{source_sha256:r.source_sha256,object_sha256:r.object_sha256,provenance_complete:true});
    check("input.canonical-paths."+name,r.source==="sources/"+name.replaceAll(".","/")+".lean"&&r.object==="lib/"+name.replaceAll(".","/")+".olean",{source:r.source,object:r.object});
    check("input.import-availability."+name,r.imports.every(dep=>!dep.startsWith("P196.")||Object.hasOwn(map,dep)),r.imports);
    for(const kind of ["source","object"]){
      const path="payload/"+r[kind],file=byPath.get(hp+path);
      check("input.payload."+kind+"."+name,!!file&&file.sha256===r[kind+"_sha256"]&&artifact[path]===r[kind+"_sha256"],{path:hp+path,publication_pin:file?{git_blob:file.git_blob_sha,sha256:file.sha256,bytes:file.bytes}:null});
    }
  }
  const closure=new Set(),external=new Set();
  function walk(name){if(!name.startsWith("P196.")){external.add(name);return;}if(closure.has(name))return;if(!Object.hasOwn(map,name))throw Error("Missing dependency "+name);closure.add(name);map[name].imports.forEach(walk);}
  imports.forEach(walk);
  check("dependencies.complete-104-closure",closure.size===104&&equal([...closure].sort(),Object.keys(d.records).sort())&&equal([...closure].sort(),d.per_target[mod].names)&&d.count===104&&d.per_target[mod].count===104,{count:closure.size,names:[...closure].sort()});
  check("dependencies.original-plus-tail-carry",d.original_record_count===102&&d.accepted_tail_count===1&&d.accepted_carry_count===1&&d.canonical_map_created===false,{original:d.original_record_count,Tail:d.accepted_tail_count,Carry:d.accepted_carry_count});
  check("dependencies.toolchain-imports",equal([...external].sort(),["Lean.PrivateName","Std"]),[...external].sort());
  for(const name of Object.keys(d.records)){
    check("dependencies.full-record."+name,equal(d.records[name],map[name]),{source_sha256:d.records[name].source_sha256,object_sha256:d.records[name].object_sha256});
  }
  check("dependencies.wrapper-same-closure",scope.accepted_dependency_count===104&&equal(scope.required_project_dependency_names,[...closure].sort()),{count:scope.accepted_dependency_count});
  const carry="P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",ca=parsed.carry_acceptance;
  check("input.accepted-carry-source",map[carry].source_sha256===ca.accepted_source.sha256&&ca.accepted_source.git_blob==="413b6baed3e45d48b0ce33ffa32abc2979352295"&&byPath.get(hp+"payload/"+map[carry].source).git_blob_sha===ca.accepted_source.git_blob,ca.accepted_source);
  check("input.accepted-carry-object",map[carry].object_sha256===ca.accepted_object.sha256&&ca.accepted_object.git_blob==="ec1ed7e286eabd68153848b335cbc6297a565e06"&&byPath.get(hp+"payload/"+map[carry].object).git_blob_sha===ca.accepted_object.git_blob,ca.accepted_object);
  check("input.carry-acceptance",ca.status==="ACCEPTED_EXACT_ONE_MODULE_SIX_ENDPOINT_PREFIX"&&equal(parsed.input_admission.added_module.established_acceptance,pins.carry_acceptance),{status:ca.status,admission:parsed.input_admission.added_module.established_acceptance});
  const sourceFile=byPath.get(hp+sourcePath),objectFile=byPath.get(hp+objectPath);
  check("result.target-source-publication",sourceFile&&sourceFile.git_blob_sha===pins.source.git_blob&&sourceFile.sha256===pins.source.sha256&&sourceFile.bytes===pins.source.bytes,sourceFile);
  check("result.target-source-frozen-input",byPath.get(hp+"inputs/"+sp.modules[mod].path)?.git_blob_sha===pins.source.git_blob,{path:sp.modules[mod].path,pin:pins.source});
  check("result.object-publication",objectFile&&objectFile.git_blob_sha==="8456bfaf47a1ecaf390c5fb7b4373cbaa79ae490"&&objectFile.sha256==="e7783e2a68e904ae854f4bf1c7c238502b08e65cf45651d818ff971378d57939"&&objectFile.bytes===2186928,objectFile);
  check("result.target-master-receipt",equal(m.targets[mod],t)&&t.status==="passed"&&t.stage==="complete"&&t.module===mod&&equal(t.endpoints,[ep]),{module:t.module,status:t.status,stage:t.stage,endpoints:t.endpoints});
  check("result.exact-source-object-target-pins",t.source_sha256===pins.source.sha256&&t.object_sha256===objectFile.sha256&&t.source.endsWith("/"+sourcePath)&&t.object.endsWith("/"+objectPath),{source:t.source,object:t.object,object_sha256:t.object_sha256});
  check("result.target-has-no-new-predecessors",equal(t.completed_predecessors,[])&&equal(t.predecessor_objects,{}),{completed:t.completed_predecessors,objects:t.predecessor_objects});
  check("result.native-context",m.source_commit===ctx.source_commit&&m.source_tree===ctx.source_tree&&m.native_context_sha256===pins.context.sha256&&equal(m.native_context,ctx)&&m.source_plan_sha256===pins.source_plan.sha256,ctx);
  check("result.master-passed",m.status==="passed"&&m.proof_gate_status==="passed"&&m.source_and_object_inputs_unchanged===true,{status:m.status,proof_gate:m.proof_gate_status,unchanged:m.source_and_object_inputs_unchanged});
  check("result.complete-action-order",equal(m.actions.map(a=>a.name),["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0"]),m.actions.map(a=>a.name));
  const actionRoles=[["strict","build",0],["replay","replay",1],["audit","endpoint_audit",2]];
  for(const [role,key,i] of actionRoles){
    const a=parsed[role];
    check("result."+role+".receipt-identity",equal(a,t[key])&&equal(a,m.actions[i]),{receipt:pins[role],embedded_in_target_and_master:true});
    check("result."+role+".success",a.status==="passed"&&a.exit_code===0&&a.wall_timeout===false&&a.seconds>0&&a.seconds<1210,{status:a.status,exit:a.exit_code,timeout:a.wall_timeout,seconds:a.seconds});
    check("result."+role+".resource-ceilings",a.cpu_affinity.length===1&&a.cpu_affinity[0]===0&&a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1210&&a.address_space_limit_bytes===8589934592&&a.LEAN_NUM_THREADS==="1",{affinity:a.cpu_affinity,cpu:a.cpu_limit_seconds,wall:a.wall_limit_seconds,memory:a.address_space_limit_bytes,threads:a.LEAN_NUM_THREADS});
    check("result."+role+".log-binding",a.log_sha256===pins[role+"_log"].sha256&&a.log.endsWith("/"+a.name+".log"),{log:a.log,pin:pins[role+"_log"]});
    check("result."+role+".same-payload",a.LEAN_PATH===parsed.strict.LEAN_PATH&&a.cwd===parsed.strict.cwd&&a.LEAN_PATH.endsWith("/payload/lib")&&a.cwd.endsWith("/payload/sources"),{LEAN_PATH:a.LEAN_PATH,cwd:a.cwd});
  }
  const rt=parsed.runtime_install;
  check("runtime.compiler-and-checker",m.compiler_sha256===sp.runtime.compiler_sha256&&m.compiler_sha256===wp.proof.compiler_sha256&&m.compiler_sha256===rt.compiler_sha256&&m.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&m.checker_sha256===sp.runtime.checker_sha256&&m.checker_sha256===wp.proof.checker_sha256&&m.checker_sha256===rt.checker_sha256&&m.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",{compiler:m.compiler_sha256,checker:m.checker_sha256});
  check("runtime.official-version",m.compiler_version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"&&sp.runtime.lean_release==="leanprover/lean4:v4.19.0",m.compiler_version);
  check("runtime.official-checker-source",m.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&m.checker_tree==="2153faeae5e2e0fd2a8bc04bde47f0c81174dc20"&&parsed.checker_checkout.head===m.checker_commit&&parsed.checker_checkout.tree===m.checker_tree&&parsed.checker_head.trim()===m.checker_commit&&parsed.checker_tree.trim()===m.checker_tree,{commit:m.checker_commit,tree:m.checker_tree});
  check("runtime.checker-clean",parsed.checker_checkout.tracked_diff_empty===true&&parsed.checker_checkout.untracked_files_empty===true&&parsed.checker_status===""&&parsed.checker_diff==="",parsed.checker_checkout);
  check("runtime.strict-command",equal(parsed.strict.command,[rt.compiler,"-j1","-DwarningAsError=true","-o",t.object,t.source]),parsed.strict.command);
  check("runtime.replay-command",equal(parsed.replay.command,[rt.checker,mod]),parsed.replay.command);
  check("runtime.audit-command",equal(parsed.audit.command,[rt.compiler,"-j1","-DwarningAsError=true",parsed.audit.command[3]])&&parsed.audit.command[3].endsWith("/AuditTarget0.lean"),parsed.audit.command);
  check("runtime.no-object-mutation",t.object_unchanged_after_replay===true&&t.source_unchanged===true&&t.object_unchanged===true&&t.strict_object_and_replayed_object_identical===true,{replay_unchanged:t.object_unchanged_after_replay,final_unchanged:t.object_unchanged});
  const auditExpected="import "+mod+"\n#print axioms "+ep+"\n";
  check("endpoint.import-only-audit-source",parsed.audit_source===auditExpected&&t.audit_source_sha256===pins.audit_source.sha256,{text:parsed.audit_source,pin:pins.audit_source,qualification:"The original audit prints axioms for the imported endpoint; it does not separately print its full type."});
  const matches=[...parsed.audit_log.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)];
  const ax=matches.map(x=>({name:x[1],axioms:x[2].split(",").map(s=>s.trim()).filter(Boolean)}));
  check("endpoint.single-imported-axiom-print",ax.length===1&&ax[0].name===ep&&equal(ax[0].axioms,["propext","Classical.choice","Quot.sound"]),ax);
  check("endpoint.build-imported-axioms-same",parsed.strict_log===parsed.audit_log&&equal(t.build_axioms,t.axioms)&&equal(t.axioms,{[ep]:["propext","Classical.choice","Quot.sound"]}),t.axioms);
  check("endpoint.no-untrusted-axioms",!/\b(sorryAx|sorry|admit|native_decide|implemented_by)\b/.test(parsed.strict_log+parsed.audit_log)&&parsed.replay_log==="","No untrusted axiom appears; replay log is exactly empty.");
  const summaries=parsed.target_summary;
  check("summary.current-result",summaries.status==="passed"&&summaries.proof_gate_status==="passed"&&summaries.targets.length===1&&summaries.targets[0].module===mod&&summaries.targets[0].accepted===true&&summaries.targets[0].source_sha256===pins.source.sha256&&summaries.targets[0].object_sha256===objectFile.sha256&&summaries.targets[0].receipt_sha256===pins.target.sha256&&equal(summaries.blocked_targets,[]),summaries.targets);
  check("wrapper.execution-correlation",parsed.wrapper_result.status==="GATE_PASSED"&&parsed.wrapper_result.actual_master_status==="passed"&&parsed.wrapper_result.exit_code===0&&parsed.wrapper_result.outer_wall_timeout===false&&parsed.wrapper_result.master_sha256===pins.master.sha256&&parsed.wrapper_result.native_context_sha256===pins.context.sha256&&parsed.wrapper_result.log_sha256===pins.gate_log.sha256,parsed.wrapper_result);
  check("wrapper.original-run",parsed.wrapper_result.job_provenance.run_id==="52173257909"&&parsed.wrapper_result.job_provenance.run_attempt==="1"&&parsed.wrapper_result.job_provenance.workflow_source_commit===p.original_head&&parsed.wrapper_result.job_provenance.wrapper_plan_sha256===pins.wrapper_plan.sha256,parsed.wrapper_result.job_provenance);
  check("upload.original-output-link",parsed.upload.ACTUAL_ARTIFACT_ID==="18002532410"&&parsed.upload.ACTUAL_ARTIFACT_DIGEST===p.artifacts.find(a=>a.artifact_id===18002532410).sha256&&parsed.upload.GATE_OUTCOME==="success"&&parsed.upload.PACKAGE_OUTCOME==="success"&&parsed.upload.ARCHIVE_OUTCOME==="success",parsed.upload);
  check("gate.exact-controller-and-utility",ctx.controller_sha256===pins.gate_source.sha256&&sp.runner_sha256===pins.gate_source.sha256&&sp.utility_sha256===pins.gate_utility.sha256&&wp.proof.controller_sha256===pins.gate_source.sha256&&wp.proof.utility_sha256===pins.gate_utility.sha256,{controller:pins.gate_source,utility:pins.gate_utility});
  const guardStrings=[
    'assert not re.search(r"\\b(sorry|admit|axiom|native_decide|implemented_by)\\b", source.read_text())',
    'assert sha(compiler) == runtime["compiler_sha256"] == COMPILER_SHA',
    'assert sha(checker) == runtime["checker_sha256"] == CHECKER_SHA',
    'assert sha(out / "accepted_input_modules.json") == intake_modules_sha',
    'assert {p.relative_to(payload).as_posix() for p in (payload / "lib").rglob("*.olean")} == expected',
    'assert not target.exists() and not intake.file_at(payload, binding["object"]).exists()'
  ];
  for(let i=0;i<guardStrings.length;i++)check("gate.enforced-guard."+i,parsed.gate_source.includes(guardStrings[i]),guardStrings[i]);
  const utilityGuards=[
    "ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}",
    "assert target['axioms'] == target['build_axioms'] and sha(audit) == target['audit_source_sha256']",
    "assert action['status'] == 'passed' and action['exit_code'] == 0, ('Official replay failed', name)",
    "target['object_unchanged_after_replay'] = sha(obj) == generated[name]",
    "strict_object_and_replayed_object_identical=True"
  ];
  for(let i=0;i<utilityGuards.length;i++)check("utility.enforced-guard."+i,parsed.gate_utility.includes(utilityGuards[i]),utilityGuards[i]);
  check("artifact.full-manifest-cardinality",Object.keys(artifact).length===1784,Object.keys(artifact).length);
  for(const [path,sha] of Object.entries(artifact)){
    const f=byPath.get(hp+path);
    check("artifact.publication."+path,!!f&&f.sha256===sha,{path:hp+path,sha256:sha,git_blob:f?.git_blob_sha,bytes:f?.bytes});
  }
  for(const row of index.records.filter(x=>x.original_path)){
    const f=byPath.get(row.original_path);
    check("evidence.original-publication."+row.role,!!f&&f.git_blob_sha===row.pin.git_blob&&f.sha256===row.pin.sha256&&f.bytes===row.pin.bytes,{path:row.original_path,pin:row.pin});
  }
  const objects=fs.filter(f=>f.path.startsWith(hp+"payload/lib/")&&f.path.endsWith(".olean")).map(f=>f.path.slice(hp.length)).sort();
  const expectedObjects=[...Object.values(map).map(r=>"payload/"+r.object),objectPath].sort();
  check("payload.exact-olean-domain",equal(objects,expectedObjects)&&objects.length===625,{count:objects.length,expected:expectedObjects.length});
  const sources=fs.filter(f=>f.path.startsWith(hp+"payload/sources/")&&f.path.endsWith(".lean")).map(f=>f.path.slice(hp.length)).sort();
  check("payload.exact-source-domain",equal(sources,[...Object.values(map).map(r=>"payload/"+r.source),sourcePath].sort())&&sources.length===625,{count:sources.length});
  check("payload.toolchain-not-shadowed",!fs.some(f=>f.path.startsWith(hp+"payload/")&&/\/(Std|Init|Lean)(\/|[.])/.test(f.path)),"Std and Lean.PrivateName resolve to the pinned official toolchain; no copied namespace shadows.");
  for(const item of [...Object.values(sp.modules),...sp.evidence,...sp.support_files]){
    const f=byPath.get(hp+"inputs/"+item.path);
    check("frozen-input."+item.path,!!f&&f.sha256===item.sha256&&f.bytes===item.bytes,{path:item.path,sha256:item.sha256,bytes:item.bytes});
  }
  return {schema:"p196.sixth03-actual-native-independent-verifier-result.v1",status:failures.length?"FAIL":"PASS",check_count:checks.length,failures,checks,subject:{module:mod,endpoint:ep,source:pins.source,object:{git_blob:objectFile.git_blob_sha,sha256:objectFile.sha256,bytes:objectFile.bytes},master:pins.master,target:pins.target,context:pins.context,strict:pins.strict,replay:pins.replay,audit:pins.audit,audit_source:pins.audit_source,audit_log:pins.audit_log,source_plan:pins.source_plan,input_map:pins.input_map,input_receipt:pins.input_receipt},counts:{existing_pairs:624,required_project_suppliers:104,new_modules:1,new_endpoints:1,artifact_manifest_entries:1784,source_files:625,object_files:625},ordinary_text_only:true,source_or_object_recompiled_by_reviewer:false,checker_invoked_by_reviewer:false,root_original_whole_audit_reused:true};
}
