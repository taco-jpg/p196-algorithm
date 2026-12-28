function verifySeventhActualSource(R,H,G) {
  const checks=[];
  const ck=(name,pass,details=null)=>checks.push({name,pass:!!pass,...(!pass?{details}: {})});
  const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
  const pin=p=>({git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});
  const j=k=>R[k].json===undefined?JSON.parse(R[k].text):R[k].json;
  const P=j("publication"),F=j("freeze"),L=j("plan"),S=j("staging"),C=j("changes"),Q=j("required105"),
    A=j("source_api"),D=j("source_descriptor"),U=j("source_dependencies"),I=j("input_bindings"),
    AR=j("accepted_root"),AM=j("accepted_map"),AP=j("accepted_plan"),AC=j("accepted_receipt"),
    PR=j("preparer_root"),SG=j("source_genuine"),GA=j("root_graft_audit"),GU=j("effective_guard"),
    O=j("outer_plan"),V=j("validation"),CI=j("commit_record"),IN=j("intent"),AU=j("actual_upload");
  const target="P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile";
  const sixth="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile";
  const prefix="reports/research/EightPhaseNineSeventhCarry625Source01/52248310505";
  const files=new Map(P.files.map(x=>[x.path,x]));
  const source=R.source.text, bindings={
    pairs:625,source_plan_sha256:R.accepted_plan.pin.sha256,
    intake_receipt_sha256:R.accepted_receipt.pin.sha256,modules_sha256:R.accepted_map.pin.sha256
  };
  const critical={
    source:"11779edc1b41ccefd05ede776a9884e73fd44860",plan:"da9d69ff8641931597e72c1a3ec9a3da1171ae66",
    freeze:"2ed134687a971084134edf7634ee552725d69f46",publication:"930d0278870b259e49af530375a21745c438fdda",
    accepted_root:"4c4f7cf43b6241a160b932460bf96300f943fcd4",accepted_map:"a8697c361f4b7792863a24e82b6d6c379ebcf333",
    accepted_plan:"bb499f30f9065ae89483c0717ad0e05a8f6ccc49",accepted_receipt:"2e4a1e2fa70afa802366c98663d50caf5f80d1c9",
    preparer_root:"0a6368ff77deea9586a95f92abdc33958481dda2",source_genuine:"8dacad1002dc59b5d6c8267084551e5d87c21b96",
    root_graft_audit:"48fed5beab14e7b378e355beaa812f2ba824ed3a",effective_guard:"a25e583509aaa14b25633029b74b3e4e22d23bc8"
  };
  for(const [role,sha] of Object.entries(critical))ck("fixed authority "+role,R[role].pin.git_blob===sha);
  const unique=new Map();
  for(const [role,r] of Object.entries(R)){
    ck("complete ordinary readback "+role,r.full_readback===true);
    if(unique.has(r.pin.git_blob))ck("identical alias body "+role,unique.get(r.pin.git_blob).text===r.text);
    else{unique.set(r.pin.git_blob,r);ck("complete three-way identity "+role,eq(G.textPin(r.text),pin(r.pin)));}
  }
  const pub=(rel,p)=>{const r=files.get(prefix+"/"+rel);ck("published exact member "+rel,!!r&&r.git_blob_sha===p.git_blob&&r.sha256===p.sha256&&r.bytes===p.bytes);return r;};
  ck("publication exact producer",P.original_head==="c81a5e5edeaab6b99625733eb7506061a9c4ce29"&&P.original_run===52248310505&&P.original_job===161573432175&&P.original_attempt===1);
  ck("publication exact first collector",P.publisher_commit==="f0a3e3f553792936ca5ca1f89c3d21c544a9d11f"&&P.publisher_run===52254164995);
  ck("publication preservation status",P.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&P.proof_calls===0&&P.source_helper_calls===0&&P.intake_calls===0&&P.ref_writes===0);
  ck("root complete original audit",GA.status==="PASS"&&GA.check_count===418&&GA.checks.length===418&&GA.checks.every(x=>x.pass));
  ck("same audited graft scope",GA.prefix===prefix&&GA.output_tree===P.output_tree&&GA.graft==="39b53486c1dc2840971b6992c0fed0186152fa48"&&GA.file_count===374&&GA.canonical_nodes===34&&P.files.length===374);
  ck("root original guard exact publication",eq(GU.publication,pin(R.publication.pin))&&eq(GU.original_graft.audit,pin(R.root_graft_audit.pin))&&GU.original_graft.tree===GA.graft&&GU.original_graft.path===prefix);
  ck("originals and collector log permanently consumed",GU.status==="COMPLETE_ORIGINALS_AND_COLLECTOR_OWNLOG_CONSUMED_FOREVER"&&eq(GU.originals,[18032320775,18030739550])&&GU.ownlog.status==="CONSUMED_FOREVER"&&GU.original_reacquisition_forbidden===true);
  ck("unnecessary producer log and own receipt remain unrequested",GU.producer_ownlog==="UNREQUESTED_UNNECESSARY"&&GU.own_receipt_artifact.id===18032937793&&GU.own_receipt_artifact.status==="UNREQUESTED_UNNECESSARY");
  ck("collector identities current",GU.collector.head===P.publisher_commit&&GU.collector.run===P.publisher_run&&GU.collector.job===161592192178&&GU.collector.attempt===1&&GU.collector.conclusion==="success");
  const raw=P.artifacts;
  ck("two exact raw archives",raw.length===2&&raw[0].artifact_id===18032320775&&raw[0].bytes===485&&raw[0].sha256==="d894133d02f4799856febfff64dec4f44a94f08fb26a872ef1758354be5a677e"&&raw[1].artifact_id===18030739550&&raw[1].bytes===8171686&&raw[1].sha256==="27fd56239f0e6e7f78f8032acf35a61dfd08c3b4334c6baf72481131e1dded2b");
  ck("actual upload exact data archive",String(AU.ACTUAL_ARTIFACT_ID)===String(raw[1].artifact_id)&&AU.ACTUAL_ARTIFACT_DIGEST===raw[1].sha256);
  for(const k of ["RESTORE_OUTCOME","PREPARE_OUTCOME","FREEZE_OUTCOME","ARCHIVE_OUTCOME"])ck("actual preparation outcome "+k,AU[k]==="success");
  ck("fallback skipped",AU.FALLBACK_OUTCOME==="skipped");
  ck("actual upload has no proof credit",AU.new_acceptance_claimed===false&&AU.new_targets_uncompiled===true&&AU.original_accepted_proofs_retried===false&&AU.original_intake_main_calls===0&&AU.proof_actions===0&&AU.runtime_downloads===0);
  ck("actual producer was reviewed preparer",PR.status==="PASS_ROOT_FIRST_PREPARATION_ACTIVATION_AUTHORIZED"&&PR.candidate.commit===P.original_head);
  ck("actual plan is the exact reviewed planned blob",eq(pin(PR.controls.proof_plan),pin(R.plan.pin)));
  ck("outer and descriptor exact reviewed controls",eq(pin(PR.controls.outer_plan),pin(R.outer_plan.pin))&&eq(pin(PR.controls.source_descriptor),pin(R.source_descriptor.pin)));
  ck("prepared source exact reviewed source",eq(pin(PR.scope.source),pin(R.source.pin))&&eq(pin(PR.scope.source_genuine),pin(R.source_genuine.pin)));
  ck("same admitted actual625 authority",eq(pin(PR.scope.accepted_input_root),pin(R.accepted_root.pin))&&eq(pin(D.root_admission),pin(R.accepted_root.pin))&&eq(pin(Q.admission),pin(R.accepted_root.pin)));
  ck("accepted input root scope",AR.status==="ACCEPTED_EXACT_ACTUAL625_INPUT_EXTENDING_ACTUAL_CARRY624_WITH_PREVIOUSLY_ACCEPTED_SIXTH03"&&AR.actual_input.pairs===625&&Object.keys(AM).length===625);
  for(const [kind,role] of [["map","accepted_map"],["receipt","accepted_receipt"],["plan","accepted_plan"]])ck("accepted complete "+kind,eq(pin(AR.actual_input[kind]),pin(R[role].pin))&&eq(pin(I[kind]),pin(R[role].pin)));
  ck("accepted receipt map and plan",AC.pairs===625&&AC.modules_sha256===R.accepted_map.pin.sha256&&AC.source_plan_sha256===R.accepted_plan.pin.sha256&&AC.accepted_target_count===1&&AC.reused_existing_pair_count===624);
  ck("accepted intake no proof replay",AC.compilers_invoked===0&&AC.checkers_invoked===0&&AC.graph_queries_invoked===0&&AR.added.proof_reused_without_recompilation===true&&AR.added.new_mathematical_credit===0);
  ck("accepted Sixth full record",AR.added.module===sixth&&eq(AR.added.exact_record,AM[sixth])&&eq(I.accepted_Sixth.exact_record,AM[sixth]));
  ck("accepted Sixth source/object identity",AM[sixth].source_sha256===AR.added.source.sha256&&AM[sixth].object_sha256===AR.added.object.sha256&&AR.added.source.git_blob==="b304c3c54993e8542698863a5a7d742bd8d02435"&&AR.added.object.git_blob==="8456bfaf47a1ecaf390c5fb7b4373cbaa79ae490");
  ck("runtime compiler/checker compatibility",eq(L.runtime,AP.runtime));
  ck("future strict limits retained",eq(L.limits,AP.limits)&&L.limits.cpu_affinity_count===1&&L.limits.threads===1&&L.limits.address_space_bytes===8589934592&&L.limits.proof_action_cpu_seconds===1200&&L.limits.proof_action_wall_seconds===1210);
  for(const [name,v] of [["freeze",F.actual_input],["plan",L.native_input],["staging",S.native_input],["required105",Q.input],["input bindings",I.input],["outer",O.accepted_input],["actual restored",j("event_ACTUAL_INTAKE_BINDINGS")]])
    ck("actual625 triplet "+name,eq(v,bindings));
  ck("single target plan",eq(L.target_order,[target])&&eq(Object.keys(L.modules),[target])&&eq(D.target_order,[target])&&D.targets.length===1);
  const M=L.modules[target],T=D.targets[0];
  ck("target exact source pin",M.module===target&&M.path===T.path&&M.sha256===R.source.pin.sha256&&M.bytes===R.source.pin.bytes&&T.git_blob===R.source.pin.git_blob);
  ck("sole direct accepted import",eq(M.imports,[sixth])&&eq(A.imports,[sixth])&&eq(Q.imports,[sixth])&&eq(U.imports,[sixth]));
  const parsedImports=[...source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
  ck("actual source import equals descriptor",eq(parsedImports,M.imports));
  const options=source.split("\n").filter(x=>x.startsWith("set_option "));
  ck("actual source options",eq(options,M.options)&&eq(options,T.options)&&eq(options,A.options));
  const endpoints=A.public_endpoints.map(x=>x.name);
  ck("exact two public endpoint order",endpoints.length===2&&eq(M.endpoints,endpoints)&&eq(T.endpoints,endpoints)&&eq(T.print_order,endpoints.map(x=>x.split(".").pop())));
  for(const e of A.public_endpoints){
    ck("exact public type bytes "+e.name,source.slice(e.start_utf16,e.type_end_utf16).trim()===e.header&&eq(G.textPin(e.header),pin(e.header_pin)));
    ck("exact public declaration bytes "+e.name,eq(G.textPin(source.slice(e.start_utf16,e.end_utf16)),pin(e.pin)));
    const d=T.intended_types.find(t=>t.endpoint===e.name);
    ck("current descriptor public type "+e.name,!!d&&d.statement===e.header&&eq(pin(d.statement_pin),pin(e.header_pin))&&d.source_header===e.header+" :=");
  }
  ck("all seventeen own declarations retained",A.own_declarations.length===17);
  for(const d of A.own_declarations)ck("unchanged full own declaration "+d.name,eq(G.textPin(source.slice(d.start_utf16,d.end_utf16)),pin(d.pin)));
  ck("source peer pass reused without theorem reproof",SG.status==="PASS_GENUINE_SOURCE_REVIEW_UNCOMPILED"&&SG.failed===0&&SG.blockers.length===0&&SG.source_changes_requested.length===0);
  for(const [f,r] of [["source","source"],["source_packet","source_packet"],["source_api","source_api"],["dependencies","source_dependencies"]])ck("source peer exact "+f,eq(pin(SG[f]),pin(R[r].pin)));
  ck("source remains uncompiled",F.all_new_targets_uncompiled===true&&F.new_acceptance_claimed===false&&T.actual_acceptance===false&&L.scope.new_sources_uncompiled===true&&L.scope.mathematical_acceptance_claimed===false);
  ck("target counts and dependency count",F.target_count===1&&F.proof_modules===1&&F.literal_modules===0&&F.printed_endpoints===2&&F.required_project_dependencies===105&&S.selected_target_count===1&&S.selected_endpoint_count===2&&S.accepted_dependency_count===105);
  const visiting=new Set(),visited=new Set(),topological=[],compiler=new Set(),missing=[],cycles=[];
  function visit(name){if(!name.startsWith("P196.")){compiler.add(name);return;}if(visited.has(name))return;if(visiting.has(name)){cycles.push(name);return;}const rec=AM[name];if(!rec){missing.push(name);return;}visiting.add(name);for(const d of rec.imports)visit(d);visiting.delete(name);visited.add(name);topological.push(name);}
  for(const name of M.imports)visit(name);
  const sorted=[...visited].sort(),rnames=Object.keys(Q.records).sort();
  ck("independent accepted-map transitive closure",missing.length===0&&cycles.length===0&&sorted.length===105&&eq(sorted,rnames),{missing,cycles,count:sorted.length});
  ck("required list is exact record order",eq(Q.ordered_required_modules,sorted)&&Q.count===105);
  ck("compiler-provided imports only",eq([...compiler].sort(),[...Q.compiler_imports].sort())&&eq([...compiler].sort(),["Lean.PrivateName","Std"]));
  ck("stage entire required membership",eq(Object.keys(S.accepted_dependency_bindings).sort(),sorted));
  ck("descriptor and plan entire required membership",eq(T.required_project_dependency_names,sorted)&&T.required_project_dependency_count===105&&eq(L.phase_nine_seventh_carry625_staging.accepted_dependency_names,sorted));
  for(const name of sorted){
    ck("full original accepted record "+name,eq(Q.records[name],AM[name]));
    ck("actual staging complete record "+name,eq(S.accepted_dependency_bindings[name],AM[name]));
    ck("source/object/import schema "+name,typeof AM[name].source==="string"&&typeof AM[name].object==="string"&&/^[a-f0-9]{64}$/.test(AM[name].source_sha256)&&/^[a-f0-9]{64}$/.test(AM[name].object_sha256)&&Array.isArray(AM[name].imports));
  }
  const old104=Object.keys(U.complete_required104_records).sort();
  ck("historical104 plus accepted Sixth only",old104.length===104&&eq([...old104,sixth].sort(),sorted));
  for(const name of old104)ck("complete historical104 preserved "+name,eq(U.complete_required104_records[name],Q.records[name]));
  ck("102 original plus Tail Carry Sixth",Q.original_record_count===102&&Q.accepted_tail_count===1&&Q.accepted_carry_count===1&&Q.accepted_sixth_count===1&&L.scope.original_dependency_count===102&&L.scope.accepted_Tail_dependency_count===1&&L.scope.accepted_Carry_dependency_count===1&&L.scope.accepted_Sixth_dependency_count===1);
  ck("no runtime union or pending suppliers",Q.input_union===false&&I.no_input_union===true&&Q.canonical_map_created===false&&Q.pending_external_source_dependencies.length===0&&L.scope.pending_external_source_dependencies.length===0&&L.scope.same_cohort_imports.length===0);
  ck("no accepted-source repeats or future-result fabrication",Q.accepted_sources_recompiled===false&&Q.accepted_sources_replayed===false&&Q.new_target_accepted===false&&Q.native_result===null&&D.actual_source_freeze===null&&D.native_result===null);
  const fs=F.source_plan;
  ck("actual emitted plan identity",fs.sha256===R.plan.pin.sha256&&fs.bytes===R.plan.pin.bytes&&F.source_input_plan_sha256===R.plan.pin.sha256&&S.source_input_plan_sha256===R.plan.pin.sha256);
  ck("staging current output",eq(S.source_plan_outputs.phase_nine_seventh_carry62501,fs));
  ck("freeze exact staging changes and validation",F.staging_review_sha256===R.staging.pin.sha256&&F.changed_files_sha256===R.changes.pin.sha256&&F.source_validation_sha256===R.validation.pin.sha256);
  ck("source base preserved",F.parent_commit===O.source.commit&&S.base_head===O.source.commit&&S.base_tree===O.source.tree&&S.base_plan_sha256===O.source.proof_plan_sha256&&F.bundle_base===O.source.base_commit);
  ck("staging executed exact reviewed driver",S.helper_sha256===PR.controls.driver.sha256);
  ck("local commit record exact",CI.source_commit===F.source_commit&&CI.source_tree===F.source_tree&&CI.parent_commit===F.parent_commit&&CI.local_branch===F.branch&&CI.new_acceptance_claimed===false&&CI.remote_ref_mutations===0);
  ck("local intent exact",IN.parent===F.parent_commit&&IN.tree===F.source_tree&&IN.local_branch===F.branch&&IN.changed_files_sha256===R.changes.pin.sha256&&eq(IN.source_plan,fs)&&eq(IN.source_validation,V)&&IN.new_acceptance_claimed===false);
  ck("local recorded commit and tree identities",F.source_commit==="c5e0283816257944d6e78150c6348a3217dce3fa"&&F.source_tree==="ab0458ecc2672ce952db2f1269eb2f1277aef6fc");
  for(const [role,val] of [["event_freeze_new_head_stdout",F.source_commit],["event_freeze_final_source_head_stdout",F.source_commit],["event_freeze_new_parent_stdout",F.parent_commit],["event_freeze_new_tree_stdout",F.source_tree],["event_freeze_final_source_tree_stdout",F.source_tree]])
    ck("saved local Git output "+role,R[role].text===val+"\n");
  ck("local source tree clean",R.event_freeze_final_source_clean_stdout.text===""&&R.event_freeze_staged_diff_stdout.text===""&&R.event_freeze_tools_diff_stdout.text==="");
  ck("local commit reports exact scope",R.event_freeze_commit_stdout.text.startsWith("["+F.branch+" "+F.source_commit.slice(0,10)+"]")&&R.event_freeze_commit_stdout.text.includes("31 files changed,"));
  ck("bundle head exact local branch",R.event_freeze_new_bundle_heads_stdout.text===F.source_commit+" refs/heads/"+F.branch+"\n");
  ck("saved bundle verify binds base and head",R.event_freeze_new_bundle_verify_stdout.text.includes(F.source_commit+" refs/heads/"+F.branch+"\n")&&R.event_freeze_new_bundle_verify_stdout.text.includes(F.bundle_base+" \n")&&R.event_freeze_new_bundle_verify_stderr.text.endsWith(F.bundle.path+" is okay\n"));
  const bundle=pub("original_output/freeze/"+F.bundle.path,{git_blob:"29572b88ae36ba28df4999181e4ed2e3b477a6d7",sha256:F.bundle.sha256,bytes:F.bundle.bytes});
  ck("opaque bundle remains metadata-only",bundle.bytes===5330439&&bundle.sha256==="ba87f40d3518a4135021472a18db15a0e2fa9b7beb72b67ad2c00db55696beb6"&&!Object.values(R).some(x=>x.pin.git_blob===bundle.git_blob_sha));
  const delta=files.get(prefix+"/original_output/freeze/SOURCE_DELTA.patch");
  ck("source delta metadata exact",!!delta&&delta.sha256===F.source_delta_sha256&&delta.bytes===4288254&&delta.git_blob_sha==="51660ad05a876c803627889985db0ef779108dd2");
  const rolesToMembers={
    freeze:"original_output/freeze/FREEZE_RECEIPT.json",commit_record:"original_output/freeze/ACTUAL_SOURCE_COMMIT.json",
    staging:"original_output/evidence/staging/STAGING_REVIEW.json",plan:"original_output/input_bundle/proof_plan.json",
    source:"original_output/input_bundle/source/P196/NeutralNineCap/EightBulkPhaseNineSeventhProfile.lean"
  };
  for(const [role,path] of Object.entries(rolesToMembers))pub(path,R[role].pin);
  const changed=new Map(C.files.map(x=>[x.path,x])),writes=new Map(S.writes.map(x=>[x.path,x]));
  ck("31 unique changes and28 unique staged writes",C.files.length===31&&changed.size===31&&S.writes.length===28&&writes.size===28);
  ck("only new Seventh Lean source",eq(C.files.filter(x=>x.path.endsWith(".lean")).map(x=>x.path),[M.path])&&eq(C.selected_new_source_modules,[target])&&C.all_preexisting_sources_preserved===true&&S.all_accepted_source_files_preserved===true);
  for(const f of C.files){
    const p=files.get(prefix+"/original_output/freeze/changed_files/"+f.path);
    ck("actual changed original member "+f.path,!!p&&p.bytes===f.bytes&&p.sha256===f.sha256);
  }
  for(const w of S.writes){
    const c=changed.get(w.path);ck("staged write exact changed bytes "+w.path,!!c&&c.bytes===w.bytes&&c.sha256===w.sha256&&w.replaced_original_sha256===null);
  }
  ck("only three catalog changes beyond stage",eq(C.files.filter(x=>!writes.has(x.path)).map(x=>x.path).sort(),["docs/FILE_INDEX.md","docs/catalog/files.csv","docs/catalog/summary.json"]));
  ck("staged Git names equal full intended delta",j("event_freeze_staged_names").argv.includes("-z")&&R.event_freeze_staged_names_stdout.text.endsWith("\0")&&eq(R.event_freeze_staged_names_stdout.text.slice(0,-1).split("\0").sort(),[...changed.keys()].sort()));
  const installs=L.phase_nine_seventh_carry625_staging.source_control_installations;
  ck("nine exact helper installations",installs.length===9);
  for(const x of installs){const w=writes.get(x.path);ck("installed helper "+x.role,!!w&&w.bytes===x.bytes&&w.sha256===x.sha256);}
  const installByPath=new Map(installs.map(x=>[x.path,x]));
  ck("selected279f result intake preserved",L.required_result_intake.sha256===I.current_controller.sha256&&L.required_result_intake.bytes===I.current_controller.bytes&&installByPath.get(L.required_result_intake.path)?.sha256===I.current_controller.sha256&&I.current_controller.git_blob==="279f66538bac846a5d49278ae81989fc8f0a1c80");
  for(const p of I.mandatory_adjacent_providers){const hit=installs.filter(x=>x.path.endsWith("/"+p.filename));ck("mandatory adjacent exact history "+p.filename,hit.length===1&&hit[0].sha256===p.pin.sha256&&hit[0].bytes===p.pin.bytes);}
  for(const [kind,role,suffix] of [["map","accepted_map","modules.json"],["receipt","accepted_receipt","intake_receipt.json"],["plan","accepted_plan","source_pins.json"]]){
    const w=S.writes.filter(x=>x.path.endsWith("actual_input__"+suffix));ck("full accepted "+kind+" installed exact",w.length===1&&w[0].sha256===R[role].pin.sha256&&w[0].bytes===R[role].pin.bytes);
  }
  ck("no proof during source maintenance",V.status==="SOURCE_MAINTENANCE_PASS_ZERO_PROOF_SCOPE"&&V.builds===0&&V.replays===0&&V.axiom_audits===0&&V.printed_endpoints===0&&V.selected_proof_modules===0);
  ck("zero-proof raw maintenance corroboration",R.event_freeze_canonical_changed_stdout.text.includes("building 0 module(s); auditing 0 project(s)")&&R.event_freeze_canonical_changed_stdout.text.includes("[axioms] 0 endpoints checked"));
  for(const k of ["compiler_invocations","checker_invocations","original_intake_main_invocations","predicate_or_graph_queries","remote_ref_mutations"])ck("freeze zero action "+k,F[k]===0);
  for(const k of ["catalog_invoked","checker_invoked","compiler_invoked","git_mutation","intake_main_invoked","predicate_evaluated","source_commit_or_context_created","new_acceptance_claimed"])ck("staging zero action "+k,S[k]===false);
  const ctxt=j("event_JOB_STARTED").context;
  ck("saved actual producer context",ctxt.workflow_source_commit===P.original_head&&Number(ctxt.run_id)===P.original_run&&ctxt.run_attempt==="1"&&ctxt.branch===PR.branch&&ctxt.workflow_path===PR.workflow&&ctxt.repository==="taco-jpg/p196-algorithm");
  const guard=j("event_FIRST_ATTEMPT_GUARD");
  ck("saved first-attempt guard passed",guard.status==="PASS"&&guard.actual_run.id===P.original_run&&guard.actual_run.head_sha===P.original_head&&guard.actual_run.run_attempt===1&&guard.actual_branch_runs.total_count===1);
  ck("all three phases successful and no proof",["restore","prepare","freeze"].every(x=>j("event_"+x).compiler_invocations===0&&j("event_"+x).checker_invocations===0&&j("event_"+x).original_intake_main_invocations===0&&j("event_"+x).query_invocations===0&&j("event_"+x).acceptance_claimed===false));
  for(const phase of ["restore","prepare","freeze"]){const e=j("event_"+phase);ck("phase context and unchanged limits "+phase,eq(e.context.context,ctxt)&&e.context.wrapper_plan_sha256===R.outer_plan.pin.sha256&&e.limits.address_space_bytes===8589934592&&e.limits.cpu_affinity_count===1&&e.limits.cpu_seconds===1200&&e.limits.wall_seconds===1260);}
  ck("unchanged validator recovery completed",j("event_restore").status==="EXACT_SOURCE_AND_ADMITTED_SIXTH_CARRY625_RESTORED"&&j("event_restore").unchanged_279f_recovered_invoked===true&&j("event_restore").original_receipts_rewritten===false&&j("event_ORIGINAL_RECOVERED").status==="PASS"&&j("event_ORIGINAL_RECOVERED").controller_sha256===I.current_controller.sha256&&eq(j("event_ORIGINAL_RECOVERED").accepted_input,bindings));
  ck("prepare receipt exact plan and staging",j("event_prepare").status==="PHASE_NINE_SEVENTH_CARRY625_STAGED_SOURCE_ONLY_NOT_COMPILED"&&eq(j("event_prepare").source_plan,fs)&&j("event_prepare").staging_review_sha256===R.staging.pin.sha256&&j("event_prepare").required_project_dependencies===105);
  ck("freeze event contains exact freeze receipt",Object.entries(F).every(([k,v])=>eq(j("event_freeze")[k],v)));
  for(const [role,r] of Object.entries(R).filter(([k,r])=>k.startsWith("event_")&&r.json?.argv)){
    const e=r.json;ck("saved child command success "+role,e.status==="PASS"&&e.exit_code===0);
    for(const channel of ["stdout","stderr"]){const meta=e[channel+".log"],body=R[role+"_"+channel];ck("saved complete command stream "+role+" "+channel,!!body&&meta.bytes===body.pin.bytes&&meta.sha256===body.pin.sha256);}
  }
  const restored=JSON.parse(R.event_restore_restore_sixth_carry625_stdout.text);
  ck("transport reported exact current input",eq(restored.accepted_input,bindings)&&restored.base_archive_modified===false);
  for(const [file,role] of [["source_pins.json","accepted_plan"],["intake_receipt.json","accepted_receipt"],["modules.json","accepted_map"]])ck("actual restored file hash "+file,restored.input_pins[file].bytes===R[role].pin.bytes&&restored.input_pins[file].sha256===R[role].pin.sha256);

  for(const e of O.staging.evidence_copies){
    const w=writes.get(e.path),a=files.get(prefix+"/original_output/input_bundle/"+e.bundle_path),b=files.get(prefix+"/original_output/freeze/changed_files/"+e.path);
    ck("reviewed evidence copied exactly "+e.bundle_path,!!w&&w.sha256===e.sha256&&w.bytes===e.bytes&&!!a&&!!b&&a.git_blob_sha===b.git_blob_sha&&a.sha256===e.sha256&&a.bytes===e.bytes);
  }
  const expectedWrites=[
    ...installs.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})),
    {path:M.path,sha256:M.sha256,bytes:M.bytes},
    {path:fs.path,sha256:fs.sha256,bytes:fs.bytes},
    ...O.staging.evidence_copies.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})),
    ...O.staging.actual_metadata.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}))
  ].sort((a,b)=>a.path.localeCompare(b.path));
  ck("entire actual28-write set equals reviewed plan",eq(expectedWrites,S.writes.map(({path,sha256,bytes})=>({path,sha256,bytes})).sort((a,b)=>a.path.localeCompare(b.path))));
  ck("outer actual metadata equals source-plan metadata",eq(O.staging.actual_metadata,L.phase_nine_seventh_carry625_staging.actual_metadata));
  ck("restoration transport and zero-action contract",restored.status==="EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS"&&restored.producer_sha256===I.current_transport.sha256&&restored.original_intake_main_invoked===false&&restored.original_receipts_rewritten===false&&restored.proof_or_intake_invocations===0);
  for(const [role,r] of Object.entries(R).filter(([k])=>k.startsWith("event_"))){
    ck("collected original stream or record membership "+role,P.files.some(f=>f.path.startsWith(prefix+"/original_output/evidence/")&&f.git_blob_sha===r.pin.git_blob&&f.sha256===r.pin.sha256&&f.bytes===r.pin.bytes));
  }

  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.e8.seventh-carry625-actual-source-semantic-checks.v1",status:failed.length?"FAIL":"PASS",subject:{source:pin(R.source.pin),freeze:pin(R.freeze.pin),plan:pin(R.plan.pin),publication:pin(R.publication.pin),graft:GA.graft},checks,check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,derived:{project_dependency_count:sorted.length,topological_order:topological,compiler_imports:[...compiler].sort(),original104_record_count:old104.length,target_order:[target],endpoint_order:endpoints,changed_files:C.files.length,staging_writes:S.writes.length,full_ordinary_input_roles:Object.keys(R).length,unique_full_ordinary_inputs:unique.size,unique_input_bytes:[...unique.values()].reduce((a,x)=>a+x.pin.bytes,0)},reused_authorities:{original_graft_audit:{pin:pin(R.root_graft_audit.pin),checks:418,not_repeated:true},source_mathematics:{pin:pin(R.source_genuine.pin),checks:SG.check_count,not_reproved:true},preparer_controls:{pin:pin(R.preparer_root.pin),checks:1930,not_repeated:true},accepted625:{pin:pin(R.accepted_root.pin),not_recompiled:true}},source_compiled:false,new_accepted_modules:0,new_accepted_endpoints:0,root_source_admission:null,native_result:null,actions:{original_requests:0,opaque_body_reads:0,LOCAL_remote_GETs:0,compiler_invocations:0,checker_invocations:0,proof_replays:0,ref_mutations:0},limitations:["The saved source preparation succeeded; the new Seventh target remains uncompiled.","Opaque bundle integrity is bound to the saved publication and recorded local bundle checks; its body was not fetched.","The complete 374-file graft is reused from the root canonical audit without repeating it.","Historical source dependency and map classification strings remain exact; current105 admission is supplied only by actual625 root4c4f.","No prior source mathematical proof or accepted native proof is replayed."]};
}
