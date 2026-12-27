"use strict";
function reviewCarry60Authority(F,H){
 const C=[],failed=[],ck=(name,ok)=>{const pass=!!ok;C.push({name,pass});if(!pass)failed.push(name);},eq=(a,b)=>H.canon(a)===H.canon(b),J=p=>JSON.parse(F[p]);
 const S=J("SOURCE_CURRENT_BINDINGS.json"),module=S.target_order[0],A=S.source_authorities[module],sr=J(A.file),pair=J(A.bindings_file),R=J("twentieth_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"),D=J("carry_source/SOURCE_DELTA.json"),RB=J("CURRENT_ROOT_AUTHORITY_BINDING.json");
 const pin=(p,b)=>{const a=H.fingerprint(F[p]);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>b[k]===undefined||a[k]===b[k]);};
 ck("actual source schema and status",sr.schema===1&&sr.status==="PASS_UNCOMPILED");
 ck("actual four-key candidate",eq(pair.candidate,sr.candidate)&&eq(Object.keys(sr.candidate).sort(),["commit","tree","root","packet_tree"].sort()));
 ck("actual e54a source candidate",sr.candidate.commit==="e54a0b4a7d4ab2b846338f778a0f498834d14552"&&sr.candidate.packet_tree==="c232ae10124d2b7516bc9466b73c3116703f3087"&&eq(pair.candidate,A.bindings_candidate));
 ck("module endpoint one full scope",sr.module===module&&sr.endpoint===module+".actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_support"&&eq(sr.exact_source_scope,{new_modules:1,endpoints:1}));
 ck("actual full type aliases",typeof sr.complete_source_type==="string"&&sr.full_type===sr.complete_source_type&&sr.full_literal_type===sr.complete_literal_audit_type);
 ck("full original telescope17 14 five",sr.public_telescope===A.public_telescope_schema&&sr.original_binders===17&&sr.original_premises===14&&sr.conclusion_implications===5&&sr.original_conclusion_implications===5);
 ck("actual absent imports shape",eq(A.review_import_fields,{})&&sr.source_imports===undefined&&sr.audit_imports===undefined);
 ck("actual177 source verification",sr.static_verification.check_count===177&&sr.static_verification.failed===0);
 ck("actual zero added premises",sr.additional_public_premises===0&&eq(sr.new_public_premises,[]));
 ck("actual false null false source flags",sr.native_acceptance===false&&sr.new_object===null&&sr.control_approval===false);
 ck("exact selected source audit descriptor representations",eq(sr.source,A.review_source)&&eq(sr.audit,A.review_audit));
 ck("genuine source main exact aad1",A.review_commit==="aad1eec95fa0dc1a4f360b2f51f03024327d834c"&&pin(A.file,{bytes:56525,sha256:"17f21585fb0523896c7f9dd41e897e0e8263e29f294622b0270e34852c01c462",git_blob_sha1:"3ab589dce45225d77c6502beb512837b16b9a934"}));
 ck("genuine source companion exact",pin(A.bindings_file,{bytes:11108,sha256:"d779e49e513df090b72862b2284c5cc68b8fdef5f927dc8c94daf015cdf737d9",git_blob_sha1:"84a4059e5045abaa8a66b3af521913a04192b2a4"}));
 ck("actual selected source audit whole bytes",pin(A.source_file,sr.source)&&pin(A.audit_file,sr.audit));
 ck("three operative grafts31 8 8",eq(S.graft_prefixes,["carry_source","twentieth_review","twentieth_root_authentication"])&&eq(S.grafts.map(x=>x.file_count),[31,8,8]));
 ck("current Root body exact dc0",RB.commit==="dc0aa5983e859d6c62c9f11da22e438ba6c8ddac"&&pin("twentieth_root_authentication/ROOT_SOURCE_AUTHENTICATION.json",{bytes:39822,sha256:"776b5edcbdf80be208a6a050e61bf9155145759b776a1ae9b1b28993211be4d9",git_blob_sha1:"dfb475db1954e40dd1a7843a873f01f81ba61fff"}));
 ck("Root exact schema status",R.schema===1&&R.status==="PASS_ROOT_GENUINE_TWENTIETH_SOURCE_AUTHENTICATION");
 ck("Root current source candidate",eq(R.source,sr.candidate));
 ck("Root genuine source review commit",R.genuine_source_review.commit===A.review_commit);
 ck("Root exact source audit descriptors",eq(R.source_binding,sr.source)&&eq(R.audit_binding,sr.audit));
 ck("Root full types telescope",R.complete_source_type===sr.complete_source_type&&R.complete_literal_audit_type===sr.complete_literal_audit_type&&R.public_telescope===sr.public_telescope);
 ck("Root current60 context",eq(R.current_source_context,sr.current_source_context)&&R.current_source_context.accepted_inputs===60&&R.current_source_context.graph_nodes===61&&R.current_source_context.project_edges===98&&R.current_source_context.standard_edges===5);
 ck("Root admitted Case scope",R.current_native_dependency_resolution.accepted_inputs_now===60&&R.current_native_dependency_resolution.Case_admission==="a739c3bc775f8c56609afad0bc7386a444a0d348"&&R.current_native_dependency_resolution.Case_source_only_pending===false);
 ck("Root actual current schema23 and delta10",R.root_actual_reproduction.actual_root_schema.check_count===23&&R.root_actual_reproduction.actual_root_schema.failed_count===0&&R.root_actual_reproduction.actual_root_bindings.check_count===10&&R.root_actual_reproduction.actual_root_bindings.failed.length===0);
 ck("Root historical suites not rerun",R.root_actual_reproduction.root_independent2113_suite_reexecuted===false&&R.root_actual_reproduction.root_author1889_suite_reexecuted===false);
 ck("Root complete original17 14 five and no new premises",R.original_binders===17&&R.original_premises===14&&R.conclusion_implications===5&&R.additional_public_premises===0&&eq(R.new_public_premises,[])&&R.whole_prior_conclusion_preserved===true);
 ck("current actual acceptance boundaries remain false",R.native_acceptance===false&&R.control_approval===false&&R.source_only_uncompiled===true);
 return{schema:1,status:failed.length?"FAIL_CURRENT_CARRY60_SOURCE_AUTHORITY":"PASS_CURRENT_CARRY60_SOURCE_AUTHORITY",check_count:C.length,failed_count:failed.length,failed,checks:C};
}


function reviewTwentiethCarryGate(I,H){
 const F=I.files,rows=I.rows,by=Object.fromEntries(rows.map(r=>[r.path,r])),m=I.metadata,C=[],failed=[];
 const ck=(name,ok)=>{const pass=!!ok;C.push({name,pass});if(!pass)failed.push(name);},eq=(a,b)=>H.canon(a)===H.canon(b),J=p=>JSON.parse(F[p]);
 const pin=(r)=>({bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode}),fp=H.fingerprint;
 const P=J("gate_pins.json"),Q=J("CONTROL_REVIEW_REQUIREMENTS.json"),B=J("history/owner_string_actual/gate_pins.json"),D=J("CONTROLLER_DELTA.json"),W=J("WORKFLOW_DELTA.json"),cfg=J("CONFIG_DELTA.json"),pres=J("CARRY_BASELINE_PRESERVATION.json"),base=J("BASELINE_ACTUAL_ROWS.json"),S=J("SOURCE_CURRENT_BINDINGS.json"),API=J("ORIGINAL_INPUT_API_CONTRACT.json"),status=J("CURRENT_GATE_STATUS.json"),claim=J("ACTUAL_NATIVE_CLAIM.json");
 ck("actual immutable final commit and sole early parent",m.commit.sha==="3f715c1dc4ce4347cd5e105fd10e567e8ffda078"&&m.commit.tree.sha==="4dfa60bcfb9be62bf05a2c1399bba5e6537f3dd5"&&eq(m.commit.parents.map(x=>x.sha),["886c9e09d21cd181f52afba084fbe251afa3aba5"]));
 ck("actual complete packet tree",m.packet.sha==="23152f9b23e67cd84e015875562c80d20acca83a"&&m.packet.truncated===false&&m.packet.tree.length===4948);
 const raw=m.packet.tree.filter(r=>r.type==="blob");
 ck("all4112 unique physical modes sizes Git identities",rows.length===4112&&Object.keys(by).length===4112&&raw.length===4112&&raw.every(r=>by[r.path].mode===r.mode&&by[r.path].bytes===r.size&&by[r.path].git_blob_sha1===r.sha));
 ck("actual packet reconstructed independently",H.buildGitTree(rows,H).sha===m.packet.sha);
 for(const[k,exclude]of [["root","research"],["research","checkpoints"],["checkpoints","f86-twentieth60-carry-normalization-native-20261225"]]){
  const a=m.spines.current[k],b=m.spines.parent[k],clean=t=>t.tree.filter(x=>x.path!==exclude).map(({path,mode,type,sha})=>({path,mode,type,sha}));
  ck("actual outside-root preservation "+k,eq(clean(a),clean(b)));
  ck("actual direct tree hashes "+k,H.hashEntries(a.tree,H)===a.sha&&H.hashEntries(b.tree,H)===b.sha);
 }
 ck("exact final packet path",m.spines.current.checkpoints.tree.find(x=>x.path==="f86-twentieth60-carry-normalization-native-20261225").sha===m.packet.sha);
 ck("all nine early whole bodies unchanged",Object.keys(I.early_files).length===9&&Object.entries(I.early_files).every(([p,t])=>F[p]===t));
 ck("complete4111 pin names and immutable exclusion",eq(Object.keys(P.files).sort(),rows.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort())&&Object.keys(P.files).length===4111);
 ck("every current SHA pin bound to physical identity",Object.entries(P.files).every(([p,h])=>by[p].sha256===h));
 ck("exact4110 immutable approvals eleven code",Q.current_file_count===4112&&Q.pin_count===4111&&Q.immutable_approval_count===4110&&Object.keys(P.code_sha256).length===11&&eq(Q.immutable_approval_excludes_only,["INDEPENDENT_CONTROL_REVIEW.json"]));
 ck("code domain and actual input hashes exact",eq(Q.approved_code_sha256,P.code_sha256)&&eq(Object.keys(P.code_sha256).sort(),Object.keys(B.code_sha256).sort())&&Object.entries(P.code_sha256).every(([p,h])=>by[p].sha256===h&&(p==="run_gate.py"||h===B.code_sha256[p])));
 ck("all held whole texts match current leaves",Object.entries(F).every(([p,t])=>by[p]&&eq(fp(t),pin(by[p]))));
 const oldBy=Object.fromEntries(I.baseline_rows.map(r=>[r.path,r])),reloc=Object.fromEntries(pres.relocations.map(x=>[x.from,x.to]));
 ck("fresh actual4032 baseline authority",I.baseline_rows.length===4032&&H.buildGitTree(I.baseline_rows,H).sha==="c5f0571e481d481129356967033ccb67ecafc2a4"&&base.baseline.commit==="5270d66f6eff80d7a895d0bab94c5832825275ec");
 ck("author baseline rows equal independently authenticated actual rows",base.actual_leaf_count===4032&&base.rows.length===4032&&base.rows.every(r=>eq(pin(r),pin(oldBy[r.path]||{}))));
 ck("all4032 old actual identities preserved",I.baseline_rows.every(r=>by[reloc[r.path]||r.path]&&eq(pin(by[reloc[r.path]||r.path]),pin(r))));
 ck("exact35 relocation/config groups",pres.relocations.length===35&&cfg.operations.length===35&&Q.config_inverse_groups===35&&eq(pres.relocations.map(x=>x.from).sort(),cfg.operations.map(x=>x.path).sort()));
 ck("all194 original source files exact",I.baseline_rows.filter(r=>r.path.startsWith("twentieth_source/")).length===194&&I.baseline_rows.filter(r=>r.path.startsWith("twentieth_source/")).every(r=>eq(pin(by[r.path]),pin(r))));
 ck("full old17 review and4 Root grafts archived",I.baseline_rows.filter(r=>r.path.startsWith("twentieth_review/")).length===17&&I.baseline_rows.filter(r=>r.path.startsWith("twentieth_root_authentication/")).length===4&&I.baseline_rows.filter(r=>r.path.startsWith("twentieth_review/")||r.path.startsWith("twentieth_root_authentication/")).every(r=>eq(pin(by["history/owner_string_actual/"+r.path]),pin(r))));
 for(const o of cfg.operations){
  ck("config whole before "+o.path,eq(pin(by[o.archived_before_file]||{}),o.before)&&eq(pin(oldBy[o.path]||{}),o.before));
  ck("config whole after or explicit archive "+o.path,o.after?eq(pin(by[o.path]||{}),o.after):cfg.cycle_dependent_after_bodies_bound_by_actual_map.includes(o.path)||(o.current_path_disposition==="removed_from_current_authority_prefix_only"&&by[o.path]===undefined));
 }
 ck("two current cyclic files use actual complete map",eq(cfg.cycle_dependent_after_bodies_bound_by_actual_map,["gate_pins.json","CONFIG_DELTA.json"]));
 for(const[file,d,n]of [["run_gate.py",D,7],["WORKFLOW.yml",W,8]]){
  const old=F["history/owner_string_actual/"+file],now=F[file];let a=old,b=now;
  ck(file+" exact complete delta descriptors",eq(fp(old),pin(d.baseline))&&eq(fp(now),pin(d.current))&&d.operations.length===n);
  for(const o of d.operations){ck(file+" unique forward "+o.id,a.split(o.before).length===2&&eq(fp(o.before),o.before_pin)&&eq(fp(o.after),o.after_pin));a=a.replace(o.before,o.after);}
  for(const o of [...d.operations].reverse()){ck(file+" unique inverse "+o.id,b.split(o.after).length===2);b=b.replace(o.after,o.before);}
  ck(file+" full two-way inverse",a===now&&b===old);
 }
 const unit=J("NATIVE_UNIT_BOUNDARY.json"),span=t=>t.slice(t.indexOf(unit.start_marker),t.indexOf(unit.following_marker)),provider=t=>t.slice(t.indexOf("def validate_original_authority("),t.indexOf("def validate_current_source_boundary(")),code=F["run_gate.py"],oldCode=F["history/owner_string_actual/run_gate.py"];
 ck("native3921 unchanged complete unit",span(code)===span(oldCode)&&fp(span(code)).bytes===3921&&fp(span(code)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 ck("entire strict admitted Case provider exact",provider(code)===provider(oldCode)&&provider(code).includes('acceptance["admission_owner"] == "Root64 / bowen"'));
 ck("genuine current claim exact original issuance text",F["carry_authority/CARRY_NORMALIZATION_NATIVE_CLAIM.json"]===m.root_claim_text&&eq(claim.task,J("carry_authority/CARRY_NORMALIZATION_NATIVE_CLAIM.json")));
 ck("actual Root64 task f1",claim.task.taskId==="p196-r64-fourteen-three-nine-seven-twentieth-carry-normalization-native-60-1-1"&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.fence===1&&claim.task.status==="active"&&claim.task.resultEventId===null);
 ck("actual issuance timestamps preserved",claim.task.updatedAt===1798393370907&&claim.task.expiresAt===1798394270907&&Q.claim_is_snapshot_root_live_check_required===true);
 ck("strict code and pins use current task/fence",code.includes('TASK = "'+claim.task.taskId+'"')&&code.includes("NATIVE_FENCE = 1")&&P.native_task===claim.task.taskId&&P.native_task_fence===1&&eq(Q.current_claim,claim.task)&&eq(status.claim,claim.task));
 const route={branch:"research/f86-twentieth60-carry-normalization-native-20261225",workflow:".github/workflows/research-f86-twentieth60-carry-normalization-native-20261225.yml",packet_root:"research/checkpoints/f86-twentieth60-carry-normalization-native-20261225"};
 ck("current exact route bindings",P.proposed_branch===route.branch&&P.proposed_workflow===route.workflow&&Object.keys(route).every(k=>API.current_retry[k]===route[k])&&code.includes('BRANCH = "'+route.branch+'"'));
 ck("current first push workflow and own live path",F["WORKFLOW.yml"].includes("branches: ["+route.branch+"]")&&F["WORKFLOW.yml"].includes("'refs/heads/"+route.branch+"'")&&F["WORKFLOW.yml"].includes("Path('"+route.workflow+"')")&&F["WORKFLOW.yml"].includes(route.packet_root));
 const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864},supplier={...limits,cpu_seconds:300,wall_seconds:300};
 ck("unchanged current60 one target full endpoint three stages",eq(P.new_scope,{accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3})&&eq(P.new_scope,Q.approved_scope));
 ck("supplier300 consumer1200 separated exactly",eq(P.limits,limits)&&eq(Q.limits,limits)&&eq(API.consumer_limits,limits)&&eq(Q.supplier_limits,supplier)&&eq(API.supplier_limits,supplier));
 for(const p of ["accepted_imports.json","ACCEPTED60_HANDOFF.json","EXACT_SOURCE_CLOSURE.json","CASE59_ADMISSION_BINDING.json","runtime_manifest.json","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"]){ck("unchanged actual operative input "+p,P.files[p]===B.files[p]);}
 ck("runtime closure descriptors exact",eq(P.runtime,B.runtime)&&eq(P.closure,B.closure));
 ck("same60 accepted restore-only inputs",J("accepted_imports.json").imports.length===60&&J("ACCEPTED60_HANDOFF.json").all_original_accepted_stages_restore_only===true&&J("ACCEPTED60_HANDOFF.json").new_consumers_accepted===false);
 const graph=J("EXACT_SOURCE_CLOSURE.json");
 ck("same reachable61 98 5 cone",graph.accepted_inputs===60&&graph.total_nodes===61&&graph.project_edges===98&&graph.standard_edges===5&&graph.all_nodes_reachable_from_target===true);
 for(const g of S.grafts){const a=rows.filter(r=>r.path.startsWith(g.prefix+"/"));ck("complete exact operative graft "+g.prefix,a.length===g.file_count&&a.length===g.rows.length&&g.rows.every(r=>eq(pin(by[g.prefix+"/"+r.path]),pin(r)))&&H.buildGitTree(g.rows,H).sha===g.packet_tree);}
 const A=Object.values(S.source_authorities)[0],sr=J(A.file),oldS=J("history/owner_string_actual/SOURCE_CURRENT_BINDINGS.json"),oldA=Object.values(oldS.source_authorities)[0],target=P.targets[0],endpoint=J("ENDPOINTS.json").endpoints[0];
 ck("current sources map exact selected authority",eq(P.source_authorities,S.source_authorities)&&P.targets.length===1&&target.source_file===A.source_file&&target.audit_file===A.audit_file);
 ck("new source old audit complete types and telescope retained",sr.complete_source_type===endpoint.literal_type&&sr.complete_literal_audit_type===endpoint.audit_literal_type&&sr.public_telescope===endpoint.public_telescope&&sr.public_telescope===oldA.public_telescope_schema);
 ck("genuine source raw literal boundaries",F[target.source_file].split("theorem "+sr.endpoint.split(".").at(-1))[1].split(" := by")[0]===sr.complete_source_type&&F[target.audit_file].split("\nexample")[1].split(" :=")[0]===sr.complete_literal_audit_type);
 const delta=J("carry_source/SOURCE_DELTA.json");let restored=F[target.source_file];for(const o of [...delta.operations].reverse()){if(restored.split(o.after).length!==2)throw Error("Nonunique five-source inverse");restored=restored.replace(o.after,o.before);}
 ck("complete five-proof inverse retained with old source",delta.operations.length===5&&restored===F["twentieth_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethSupport.lean.txt"]);
 ck("exact current source exporter pair",fp(F[target.source_file]).bytes===68294&&fp(F[target.source_file]).sha256==="ff303be5544132dcfad4c4790f727fcf390584402a8f8d2ac2c93ee8c1cb7e8f"&&F["WORKFLOW.yml"].includes("{'bytes': 68294, 'sha256': '"+target.source_sha256+"'}"));
 const projection=J("CURRENT_PROJECTION_CONTRACT.json"),oldProjection=m.baseline_projection;
 ck("all nine original member paths unchanged",projection.expected_paths.length===9&&eq(projection.expected_paths,oldProjection.expected_paths));
 ck("unchanged projection bounds and original sealed ZIP sequence",projection.raw_bytes_limit===16777216&&projection.compressed_bytes_limit===4194304&&projection.chunk_bytes===24576&&projection.entire_sealed_zip_precedes_projection===true);
 ck("current original verifier21751 and review path unchanged",fp(F[API.verifier.file]).bytes===21751&&fp(F[API.verifier.file]).sha256==="0ad11b6bf4459c50c8478d4b62f863a8936da8e606799fc788ffbfbefdb2295e"&&F[API.verifier.file].includes('twentieth_review/INDEPENDENT_SOURCE_REVIEW.json')&&API.current_retry.operative_source_review_path==="twentieth_review/INDEPENDENT_SOURCE_REVIEW.json");

 ck("codec exact approved identity",fp(F[API.codec.file]).bytes===14038&&fp(F[API.codec.file]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf"&&eq(API.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"]));
 ck("unchanged current receipt and export schemas",code.includes("SCHEMA = 'p196-r64-fourteen-three-nine-seven-twentieth-native-v1'")&&F["WORKFLOW.yml"].includes("'p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1'"));
 const failure=J("ACTUAL_COMPILE_FAILURE_BOUNDARY.json"),finish=J("prior_failure/OWNER_STRING_SERVER_FINISH.json").server_finish.task;
 ck("actual prior compile failure scope",failure.actual.head==="5270d66f6eff80d7a895d0bab94c5832825275ec"&&failure.actual.run_id===52145942551&&failure.compile.returncode===1&&failure.compile.seconds===46.044580532&&eq(failure.diagnostic_lines,[1036,1040,1055,1070,1087])&&failure.new_object===null);
 ck("previous original ledger and failed task closed",failure.LOG===1&&failure.ART===0&&failure.decoder===1&&failure.success_verifier===0&&finish.status==="failed"&&finish.resultEventId===10945);
 ck("fresh route has no actual execution or object",Object.values(API.current_Twentieth_invocations).every(x=>x===0)&&API.actual_new_head===null&&API.actual_new_run===null&&API.actual_new_object===null&&status.new_head===null&&status.new_run===null&&status.new_object===null);
 ck("disabled current review and explicit Root activation gate",P.enabled===false&&status.enabled===false&&status.activation===false&&API.current_genuine_control_review===null&&API.root_alone_finalizes_activates_and_acquires_originals===true&&P.activation_blockers.length===3&&J("INDEPENDENT_CONTROL_REVIEW.json").candidate_enabled===false&&J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_CURRENT_CARRY_NORMALIZATION_CONTROL_REVIEW");
 ck("current269 author report reproduced whole once",I.author_report.check_count===269&&I.author_report.failed.length===0&&JSON.stringify(I.author_report,null,2)+"\n"===F["CARRY_AUTHOR_DATA.json"]);
 ck("no historical suite replay requested",J("CARRY_DATA_INPUT_RECIPE.json").historical_suites_rerun===false&&Q.historical_suites_rerun===0);
 const a=reviewCarry60Authority(F,H);for(const r of a.checks)ck("current authority: "+r.name,r.pass);
 return{schema:1,status:failed.length?"FAIL_TWENTIETH_CARRY_CURRENT_CONTROL_DATA":"PASS_TWENTIETH_CARRY_CURRENT_CONTROL_DATA_INACTIVE",check_count:C.length,failed_count:failed.length,failed,checks:C,execution:{controller:0,project_helper:0,Python_AST:0,Lean:0,native:0,original_provider:0,compact_decoder:0,original_verifier:0,historical_suites:0,branch_ref_main_mutations:0},scope:{accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3}};
}
