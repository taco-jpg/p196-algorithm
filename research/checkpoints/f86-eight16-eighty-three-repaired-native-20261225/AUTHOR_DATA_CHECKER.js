function verifyEight83Gate(files, H, buildGitTree) {
  const checks=[], ck=(id,ok)=>checks.push({id,passed:!!ok});
  const js=p=>JSON.parse(files[p]);
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=x=>JSON.stringify(Object.fromEntries(Object.entries(x).sort()));
  const fp=s=>H.fingerprint(s), imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  const input=js("AUTHOR_DATA_INPUTS.json"), cfg=js("AUTHOR_CONFIG.json");
  const old=js("original46/gate_pins.json"), review=js("original46/INDEPENDENT_CONTROL_REVIEW.json");
  const code=files["run_gate.py"], workflow=files["WORKFLOW.yml"];
  const cjson=name=>JSON.parse(JSON.parse(code.match(new RegExp("^"+name+" = json\\.loads\\((\"(?:[^\"\\\\]|\\\\.)*\")\\)$","m"))[1]));
  const rows=input.baseline.rows, actual=input.baseline.actual_recursive_tree.tree.filter(x=>x.type==="blob");
  const lookup=Object.fromEntries(actual.map(x=>["original46/"+x.path,x]));
  ck("baseline:1928",rows.length===1928&&actual.length===1928&&!input.baseline.actual_recursive_tree.truncated);
  ck("baseline:raw-head",input.baseline.raw_commit.sha==="c91b2bf174768b4fe5cf09909d94503f256c9f6c");
  ck("baseline:raw-root",input.baseline.raw_commit.tree.sha==="c469a6108c33e92d6f10a9133df7bdc1137abe8e");
  ck("baseline:genuine-parent",same(input.baseline.raw_commit.parents.map(x=>x.sha),["e0969b35772137e6e55d7f6127c8c0fe84d43d76"]));
  ck("baseline:pin-map-count",Object.keys(old.files).length===1927);
  for(const row of rows){
    const path=row.path.slice(11), a=lookup[row.path];
    ck("baseline:git:"+path,a&&a.sha===row.git_blob_sha1&&a.size===row.bytes&&a.mode==="100644"&&row.mode==="100644");
    ck("baseline:pin:"+path,path==="gate_pins.json"?row.sha256===fp(files["original46/gate_pins.json"]).sha256:old.files[path]===row.sha256);
    if(Object.hasOwn(files,row.path))ck("baseline:whole:"+path,same(fp(files[row.path]),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,mode:row.mode}));
  }
  ck("baseline:exact-packet-tree",buildGitTree(rows.map(x=>({...x,path:x.path.slice(11)})),H).sha==="c75101f589f941d118963e8e66da0e1c2e9f52ca");
  ck("baseline:genuine-review-status",review.schema===1&&review.status==="PASS_EIGHT84_EIGHT83_46_SOURCE_CONTROL_REVIEW_INACTIVE");
  ck("baseline:scope",same(review.approved_scope,old.new_scope)&&same(old.new_scope,{accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6}));
  ck("baseline:approved-map",norm(review.approved_immutable_input_sha256)===norm(Object.fromEntries(Object.entries(old.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
  ck("baseline:descriptor",same(old.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:fp(files["original46/INDEPENDENT_CONTROL_REVIEW.json"]).sha256}));
  for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"]){
    ck("unchanged:"+p,files[p]===files["original46/"+p]);
  }
  ck("source:51",input.source.rows.length===51);
  for(const row of input.source.rows){ck("source:whole:"+row.path,same(fp(files[row.path]),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,mode:row.mode}));}
  ck("source:exact-reviewed-tree",buildGitTree(input.source.rows.map(x=>({...x,path:x.path.slice(15)})),H).sha==="7816170d15d746bc7a0aa397956d06703124bba0");
  ck("admission:30",input.admission.rows.length===30);
  for(const row of input.admission.rows){
    ck("admission:regular:"+row.path,row.mode==="100644"&&/^[0-9a-f]{40}$/.test(row.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(row.sha256));
    if(Object.hasOwn(files,row.path))ck("admission:whole:"+row.path,same(fp(files[row.path]),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,mode:row.mode}));
    else ck("admission:only-original84-binary-reuse",row.path.endsWith("OuterElevenTenEightSixteenEightyFourSupport.olean")&&row.bytes===2284392&&row.sha256==="9f96d92367034c00e6fd4dcb94955a1dc794d37b4e9efe1844d0848602448ec6"&&row.git_blob_sha1==="9a98cf1ba43ff5a0493e4e5f99102203d992d881"&&row.method==="root_whole_original_byte_readback_authenticated_reuse");
  }
  const oldManifest=js("original46/accepted_imports.json"), manifest=js("accepted_imports.json"), added=js("EIGHT84_INPUT_RECORD.json");
  ck("input:47",manifest.imports.length===47);
  ck("input:old46-exact",same(manifest.imports.slice(0,46),oldManifest.imports));
  ck("input:one-appended",same(manifest.imports[46],added));
  ck("input:old-authority",same(manifest.authority,oldManifest.authority)&&same(manifest.providers,oldManifest.providers));
  const expected={...oldManifest,purpose:"Exact accepted46 plus the independently admitted original Eight84 source/object pair; restoration only for the single repaired Eight83 target. Invocation is disabled in gate_pins.",accepted_roots:[...oldManifest.accepted_roots,added.module],imports:[...oldManifest.imports,added],eight84_extension_authority:js("EIGHT84_EXTENSION_AUTHORITY.json")};
  ck("input:exact-only-extension",same(manifest,expected));
  const graph=Object.fromEntries(manifest.imports.map(x=>[x.module,x.imports]));
  for(let i=0;i<manifest.imports.length;i++){const row=manifest.imports[i];ck("input:closed:"+row.module,row.imports.every(x=>x==="Std"||x==="Init"||Object.hasOwn(graph,x)));ck("input:scope:"+row.module,row.source&&row.object&&row.original_acceptance&&row.module.startsWith("P196."));}
  const admission=js("accepted_eight84/ROOT_NATIVE_ACCEPTANCE.json"), custody=js("original84/PROJECTION_CUSTODY.json");
  ck("admission:accepted84-only",admission.status==="ACCEPTED_ORIGINAL_PREFIX_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT"&&same(admission.accepted_modules,[added.module])&&admission.subsequent_accepted_input_count===47);
  ck("admission:failed83-excluded",same(admission.excluded_modules,[cfg.targets[0].module])&&admission.original.aggregate_status==="failure"&&admission.original.actual_native_processes===4&&admission.original.accepted_native_processes===3);
  ck("admission:original-identity",admission.original.head===input.baseline.commit&&admission.original.run_id===51963505492&&admission.original.job_id===160661911836&&admission.original.attempt===1);
  ck("admission:no-archive-claim",admission.original.artifact_calls_spent===0&&admission.original.full_archive_custody===false&&custody.original_inner_archive_custody===false&&same(custody.original_endpoint_counters,{job_log:1,artifact:0}));
  ck("admission:304-projection-checks",custody.projection_checks===304&&custody.failed_checks===0);
  ck("admission:trace-key-unknown",admission.trace_sha256===null&&admission.canonical_replay_key===null&&added.original_acceptance.original_compiler_binary_sha256===null&&added.original_acceptance.original_full_std_inventory===null);
  const selected=Object.fromEntries(custody.whole_selected_bindings.map(x=>[x.path,x]));
  for(const role of ["source","object"]){const a=admission[role],p=role==="source"?a.selected_path:a.path;const spec={kind:"repository_file",repository:"taco-jpg/p196-algorithm",commit:"dc35b894cbbb99870949752c55fdc5855e2e2752",path:"research/checkpoints/f86-eight84-eight83-retry1-original-byte-custody-20261225/selected_originals/"+p,bytes:a.bytes,sha256:a.sha256,git_blob:a.git_blob_sha1,original_mode:selected[p].original_zip_mode};ck("admission:exact-provider:"+role,same(added[role],spec)&&spec.original_mode===420);}

  const work="original84/selected_originals/r64-eight16-eightyfour-eightythree-native";
  const run=js(work+"/evidence/run.json"),ep=admission.endpoint;
  ck("original:four-stages-one-passed-target",run.status==="failed"&&run.native_processes_started===4&&run.stages.length===4&&run.targets.length===1&&run.targets[0].module===added.module);
  ck("original:exact-three-stage-records",same(run.stages.slice(0,3),admission.stages)&&same(run.stages.slice(0,3),added.original_acceptance.original_stage_records));
  ck("original:original-target-exact",same(run.targets[0],added.original_acceptance.original_target));
  ck("original:failed83-record",same(run.stages[3],admission.rejected_continuation.stage)&&run.stages[3].module===cfg.targets[0].module&&run.stages[3].stage==="compile"&&run.stages[3].returncode===1);
  const oldObject={"P196/Actual196NongrowthAdjacency/OuterElevenTenEightSixteenEightyFourSupport.olean":added.object.sha256};
  for(let i=0;i<4;i++){const st=run.stages[i],p=st.postcheck,rt=p.runtime;
    ck("original:stage:"+i+":identity",i===3||st.module===added.module&&st.returncode===0&&st.status==="passed");
    ck("original:stage:"+i+":log",fp(files[work+"/evidence/"+st.log]).sha256===st.log_sha256);
    ck("original:stage:"+i+":accepted46",p.status==="passed"&&p.accepted_import_count===46&&p.actual_link_count===46&&same(p.restored_objects,{status:"passed",count:46})&&same(p.failures,[])&&same(p.mode_failures,[]));
    ck("original:stage:"+i+":same84object",same(p.new_object_hashes,oldObject));
    ck("original:stage:"+i+":runtime",rt.status==="passed"&&rt.actual_entries===5151&&rt.declared_records===5145&&rt.declared_regular_files===4672&&rt.expected_records_sha256===rt.actual_records_sha256&&rt.actual_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&same(rt.missing,[])&&same(rt.extra,[])&&same(rt.changed,[]));
  }
  ck("original:allowed-axioms",same(run.targets[0].endpoint_axioms,{[ep]:admission.axioms})&&same(admission.axioms,["propext","Classical.choice","Quot.sound"]));
  const oldSource=files["original84/selected_originals/"+admission.source.selected_path],oldAudit=files["original84/selected_originals/"+admission.audit.selected_path];
  ck("original:source-fulltype",oldSource.split("theorem "+ep.split(".").at(-1))[1].split(" := by")[0]===admission.full_type);
  ck("original:audit-fulltype",oldAudit.split("\nexample")[1].split(" :=")[0]===admission.full_literal_type);
  ck("original:abbreviated-print-not-fulltype",admission.audit.original_print_prefix.abbreviated===true&&admission.audit.original_print_prefix.full_type_evidence===false&&admission.audit.literal_example_compiled_successfully===true);
  ck("original:oldproof-zero",run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.canonical_activation===false&&run.version_probes===0);
  const target=cfg.targets[0],sreview=js("current_source/INDEPENDENT_SOURCE_REVIEW.json"),auth=js("SOURCE_AUTHORITIES.json").targets[target.module];
  ck("current:source-schema",sreview.schema===1&&sreview.status==="PASS_UNCOMPILED"&&sreview.candidate.commit==="48f2ec321c9142a834fde2931e430a7c83e441a4");
  ck("current:review-hash",auth.sha256===fp(files[auth.file]).sha256&&auth.bytes===fp(files[auth.file]).bytes&&auth.review_commit==="e349c72d2192719debe4c3b9a3f46ed4b138c2c8");
  ck("current:original17-14-five",sreview.original_binders===17&&sreview.original_premises===14&&sreview.conclusion_implications===5);
  ck("current:exact-review-scope",same(sreview.scope,{source_freeze_accepted_inputs:46,source_freeze_pending_dependencies:1,current_separately_admitted_inputs:47,current_pending_dependencies:0,new_modules:1,endpoints:1,nodes:48,project_edges:84,standard_edges:5,current_native_acceptance:false}));
  ck("current:five-site-actual-repair",sreview.classification==="ACTUAL_ERROR_FIVE_SITE_QUOTIENT_AND_INDEX_REPAIR"&&sreview.original_native_attempts===1&&sreview.current_native_attempts===0&&sreview.source_delta.groups===5&&sreview.source_delta.exact_forward&&sreview.source_delta.exact_inverse);
  ck("current:review-counts",sreview.complete_theorem_header_count===42&&sreview.complete_declaration_header_count===43&&sreview.static_verification.check_count===1111&&sreview.static_verification.failed_count===0&&Object.values(sreview.execution).every(x=>x===0));
  for(const role of ["source","audit"]){const body=files[target[role+"_file"]];ck("current:"+role+":identity",fp(body).sha256===target[role+"_sha256"]&&fp(body).bytes===target[role+"_bytes"]&&sreview[role].sha256===target[role+"_sha256"]);ck("current:"+role+":exact-copy",body===files[auth[role+"_file"]]);ck("current:"+role+":imports",same(imports(body),target[role+"_imports"]));}
  const endpoint=js("ENDPOINTS.json").endpoints[0],src=files[target.source_file],aud=files[target.audit_file],name=target.endpoints[0];
  ck("current:source-fulltype",src.split("theorem "+name.split(".").at(-1))[1].split(" := by")[0]===sreview.complete_source_type&&endpoint.literal_type===sreview.complete_source_type);
  ck("current:audit-fulltype",aud.split("\nexample")[1].split(" :=")[0]===sreview.complete_literal_audit_type&&endpoint.audit_literal_type===sreview.complete_literal_audit_type);
  ck("current:leading-LF-types",sreview.complete_source_type.startsWith("\n")&&sreview.complete_literal_audit_type.startsWith("\n"));
  ck("current:print-exact-endpoint",same([...aud.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),target.endpoints));
  ck("current:accepted84-import-only",same(target.source_imports,[added.module])&&same(target.audit_imports,[target.module]));
  const combined={...graph,[target.module]:target.source_imports},closure=js("EXACT_SOURCE_CLOSURE.json");
  ck("closure:48",Object.keys(combined).length===48&&same(closure.graph,combined));
  ck("closure:47-1-1-3",closure.accepted_inputs===47&&closure.pending_inputs===0&&closure.new_modules===1&&closure.endpoints===1&&closure.native_stages===3);
  const pEdges=Object.entries(combined).flatMap(([from,arr])=>arr.filter(to=>!["Std","Init"].includes(to)).map(to=>({from,to}))),sEdges=Object.entries(combined).flatMap(([from,arr])=>arr.filter(to=>["Std","Init"].includes(to)).map(to=>({from,to})));
  ck("closure:84project-5std",pEdges.length===84&&sEdges.length===5&&same(closure.project_edges,pEdges)&&same(closure.standard_edges,sEdges));
  const handoff=js("ACCEPTED47_HANDOFF.json");
  ck("handoff:exact47",same(handoff.accepted_graph,graph)&&same(handoff.target_graph,{[target.module]:[added.module]})&&handoff.accepted47_manifest.sha256===fp(files["accepted_imports.json"]).sha256&&handoff.extension_record.sha256===fp(files["EIGHT84_INPUT_RECORD.json"]).sha256);
  ck("config:disabled",cfg.enabled===false&&cfg.activation_blockers.length===2&&js("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_CONTROL_REVIEW");
  ck("config:scope",same(cfg.new_scope,{accepted_inputs:47,new_modules:1,new_endpoints:1,native_stages:3})&&same(cjson("SCOPE"),cfg.new_scope));
  ck("config:resources",same(cfg.limits,old.limits)&&same(cjson("LIMITS"),old.limits));
  ck("config:runtime",same(cfg.runtime,old.runtime)&&same(run.runtime,old.runtime));
  const runtime=js("runtime_manifest.json");
  ck("runtime:5145-and-12-unknown-modes",runtime.files.length===5145&&runtime.files.filter(x=>x.type==="file").length===4672&&runtime.files.filter(x=>x.type==="symlink"&&!Object.hasOwn(x,"mode")).length===12&&runtime.files.filter(x=>!Object.hasOwn(x,"mode")).length===12);
  ck("runtime:exact-manifest",fp(files["runtime_manifest.json"]).sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
  const claim=js("ACTUAL_NATIVE_CLAIM.json").task;
  ck("claim:actual-f1-issuance",same(claim,{taskId:"p196-r64-eight16-eighty-three-repaired-native-47-1-1",agentNumber:64,owner:"bowen",fence:1,status:"active",resultEventId:null,updatedAt:1798298803344,expiresAt:1798299703344}));
  ck("claim:no-stale-two-target-fence",cfg.native_task_fence===1&&old.native_task_fence===2&&code.includes('claim["fence"] == 1')&&code.includes('pins["native_task_fence"] == 1'));

  const delta=js("CONTROLLER_DELTA.json");let inv=code;
  for(const g of [...delta.groups].reverse()){ck("controller:inverse-span:"+g.name,inv.slice(g.offset_utf16,g.offset_utf16+g.after.length)===g.after);inv=inv.slice(0,g.offset_utf16)+g.before+inv.slice(g.offset_utf16+g.after.length);}
  ck("controller:20-groups-whole-inverse",delta.groups.length===20&&inv===files["original46/run_gate.py"]);
  const wdelta=js("WORKFLOW_DELTA.json");inv=workflow;
  for(const g of [...wdelta.groups].reverse()){for(const o of [...g.occurrences].reverse()){const p=o.after_offset_utf16;ck("workflow:inverse-span:"+g.name+":"+p,inv.slice(p,p+g.after.length)===g.after);inv=inv.slice(0,p)+g.before+inv.slice(p+g.after.length);}}
  ck("workflow:13-groups-whole-inverse",wdelta.groups.length===13&&inv===files["original46/WORKFLOW.yml"]);
  const pdelta=js("PRESEED_DELTA.json");inv=files["preseed_admitted.py"];
  for(const g of [...pdelta.groups].reverse()){ck("preseed:inverse-count:"+g.name,inv.split(g.after).length-1===g.expected_occurrences);inv=inv.split(g.after).join(g.before);}
  ck("preseed:13-groups-whole-inverse",pdelta.groups.length===13&&inv===files["original46/preseed_chain.py"]);
  const configDelta=js("CONFIG_DELTA.json");const oldConfig=Object.fromEntries(Object.entries(old).filter(([k])=>k!=="files"));let ci=JSON.parse(JSON.stringify(cfg));
  for(const g of configDelta.groups){ck("config:after:"+g.path[0],Object.hasOwn(ci,g.path[0])===g.after_present&&(!g.after_present||same(ci[g.path[0]],g.after)));if(g.before_present)ci[g.path[0]]=g.before;else delete ci[g.path[0]];}
  ck("config:20-groups-whole-inverse",configDelta.groups.length===20&&norm(ci)===norm(oldConfig));
  const native=s=>s.slice(s.indexOf("        def stage(target"),s.indexOf('        need(len(record["targets"])'));
  const nativeNew=native(code),nativeOld=native(files["original46/run_gate.py"]);
  ck("native:exact3921",nativeNew===nativeOld&&fp(nativeNew).bytes===3921&&fp(nativeNew).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  const post=s=>s.slice(s.indexOf("\n    def postcheck("),s.indexOf("\n    save()\n    try:",s.indexOf("\n    def postcheck(")));
  ck("preservation:complete-postcheck-unchanged",post(code)===post(files["original46/run_gate.py"]));
  for(const guard of ['if result["restored_objects"]["status"] != "passed":','if result["mode_failures"]:', 'if result["runtime"]["status"] != "passed":', 'result["status"] = "failed"', 'actual_files == set(files) | {"gate_pins.json"}','old_names == set(old_pins["files"]) | {"gate_pins.json"}','stat.S_IMODE(path.stat().st_mode) == 0o644','stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444','set(snapshot) == set(plan)','modules = restore.validate_graph(manifest)','graph = {name: row["imports"] for name, row in modules.items()}'])ck("guard:"+guard,code.includes(guard));
  ck("guard:dictionary-return-no-tuple",!code.includes("modules, graph = restore.validate_graph(manifest)")&&files["restore_imports.py"].includes("    return modules\n"));
  ck("native:one-target-only",same(cjson("EXACT_TARGETS"),[[target.module,target.source_sha256,target.audit_sha256]])&&code.includes('len(targets) == 1')&&code.includes('len(record["stages"]) == 3')&&code.includes('record["native_processes_started"] == 3')&&code.includes('len(objects) == 1'));
  ck("native:no-old84-selection",!cfg.targets.some(x=>x.module===added.module)&&same(cjson("EXACT_ADMITTED_MODULES"),manifest.imports.slice(43).map(x=>x.module)));
  const codeFiles=["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","preseed_admitted.py"],requirements=js("CONTROL_REVIEW_REQUIREMENTS.json");
  ck("review:five-code-pins",same(requirements.required_fields.approved_code_sha256,Object.fromEntries(codeFiles.map(x=>[x,fp(files[x]).sha256]))));
  ck("review:scope-limits",same(requirements.required_fields.approved_scope,cfg.new_scope)&&same(requirements.required_fields.approved_limits,cfg.limits));
  ck("review:exact-status",requirements.required_review_status==="PASS_EIGHT83_REPAIRED47_SOURCE_CONTROL_REVIEW_INACTIVE"&&code.includes('review.get("status") == "PASS_EIGHT83_REPAIRED47_SOURCE_CONTROL_REVIEW_INACTIVE"'));
  ck("review:two-field-descriptor",same(Object.keys(cfg.control_review).sort(),["file","sha256"])&&cfg.control_review.sha256===fp(files["INDEPENDENT_CONTROL_REVIEW.json"]).sha256);
  ck("review:workflow-and-handoff",requirements.required_fields.approved_workflow_sha256===fp(workflow).sha256&&requirements.required_fields.approved_input_handoff_sha256===fp(files["ACCEPTED47_HANDOFF.json"]).sha256);
  const cache=js("CACHE_ADMITTED_TRANSPORT.json"),pathFor=p=>p.commit==="dc35b894cbbb99870949752c55fdc5855e2e2752"?"original84/selected_originals/"+p.path.split("/selected_originals/")[1]:"original46/admission/original_recovery/original/"+p.path.split("/original/")[1];
  const items=manifest.imports.slice(43).flatMap((r,i)=>["source","object"].map(role=>({module:r.module,manifest_index:i+43,role,provider:r[role],packet_file:pathFor(r[role])})));
  ck("cache:eight-original-payloads",items.length===8&&same(cache.files,items)&&cache.final_payload_count_before_restoration===10);
  ck("cache:initial-original49",same(cache.required_existing_original49_payloads,["source","object"].map(r=>manifest.imports[42][r].sha256)));
  ck("cache:authority",same(cache.root_native_admissions,handoff.root_native_admissions)&&cache.target_output_mode===292&&cache.source_transport_mode===420&&cache.original_endpoint_actions===0&&cache.old_proof_actions===0);
  for(const row of items){ck("cache:provider:"+row.manifest_index+":"+row.role,row.provider.original_mode===420&&row.provider.kind==="repository_file");const known=[...rows,...input.admission.rows].find(x=>x.path===row.packet_file);ck("cache:bound-body:"+row.manifest_index+":"+row.role,known&&known.bytes===row.provider.bytes&&known.sha256===row.provider.sha256&&known.git_blob_sha1===row.provider.git_blob);}
  let adapted=files["original46/CACHE_PRESEED.py.txt"].split("r64-eight16-eightyfour-eightythree-native-cache").join("r64-eight16-eighty-three-repaired-native-cache").replace('source_relative = "original43/','source_relative = "original46/original43/').replace('CARRIER_RELATIVE = "original43/','CARRIER_RELATIVE = "original46/original43/');
  ck("cache:exact-approved49-script",adapted===files["CACHE_PRESEED.py.txt"]);
  const block="          python3 - <<'P196_EIGHT49_CACHE_PRESEED'\n"+adapted.trimEnd().split("\n").map(x=>"          "+x+"\n").join("")+"          P196_EIGHT49_CACHE_PRESEED\n";
  const command='          python3 "$P196_TEN_CONTINUATIONS_PACKET/preseed_admitted.py" "$P196_TEN_CONTINUATIONS_PACKET" "$RUNNER_TEMP/r64-eight16-eighty-three-repaired-native-cache"\n';
  ck("workflow:exact-cache-block",workflow.split(block).length-1===1);
  ck("workflow:preseed-order",workflow.indexOf(block)>workflow.indexOf(" --check\n")&&workflow.indexOf(command)>workflow.indexOf(block)+block.length-1&&workflow.indexOf(command)<workflow.indexOf("      - name: Restore the exact previously exported runtime"));
  ck("workflow:new-schema-consistent",workflow.includes("pins.get('schema')!='"+cfg.schema+"'")&&code.includes('SCHEMA = "'+cfg.schema+'"'));
  ck("workflow:route",workflow.includes("branches: ["+cfg.proposed_branch+"]")&&workflow.includes(cfg.proposed_workflow));
  ck("workflow:bounded90minutes",workflow.includes("timeout-minutes: 90")&&!workflow.includes("timeout-minutes: 240"));
  ck("workflow:only83-new-object",workflow.includes('allowed_objects={"r64-eight16-eighty-three-repaired-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSixteenEightyThreeSupport.olean"}')&&!workflow.includes("OuterElevenTenEightSixteenEightyFourSupport"));
  ck("workflow:exact-source-projection",workflow.includes('"bytes":44102,"sha256":"'+target.source_sha256+'"')&&workflow.includes('"bytes":19501,"sha256":"'+target.audit_sha256+'"'));
  const projection=workflow.slice(workflow.indexOf("          text_targets={"),workflow.indexOf("          text_targets={")+8000);
  ck("workflow:nine-projection-members",(projection.split("\n").filter(x=>/^              "r64-/.test(x))).length===9);
  for(const guard of ["os.O_EXCL","os.O_NOFOLLOW","os.fchmod(output.fileno(), 0o444)","stream.read(spec[\"bytes\"] + 1)","expected_pairs = [(index, role) for index in (43, 44, 45, 46)","len(expected_names) == 10","exact_bytes(target, spec) == raw"])ck("preseed:guard:"+guard,files["preseed_admitted.py"].includes(guard));
  ck("author:no-project-execution",Object.values(js("PREPARATION_HISTORY.json").executions).every(x=>x===0));
  const core=js("AUTHOR_CORE_BINDINGS.json");for(const row of core.files){ck("whole-current:"+row.path,same(fp(files[row.path]),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,mode:row.mode}));}
  const failed=checks.filter(x=>!x.passed);
  return {schema:1,status:failed.length?"FAIL":"PASS_AUTHOR_DATA_ONLY",check_count:checks.length,passed:checks.length-failed.length,failed,checks,execution:{controller:0,helper:0,python_ast:0,Lean:0,model:0,original_provider:0,ref:0},qualification:"Pure DATA construction checks only. Independent current controls review and native execution remain pending."};
}
