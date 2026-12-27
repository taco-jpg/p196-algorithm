"use strict";
function reviewTwentiethOwnerRetry(I,H){
 const F=I.files,rows=I.rows,by=Object.fromEntries(rows.map(r=>[r.path,r])),C=[],fail=[];
 const ck=(name,ok)=>{const pass=!!ok;C.push({name,pass});if(!pass)fail.push(name);};
 const eq=(a,b)=>H.canon(a)===H.canon(b),J=p=>JSON.parse(F[p]),cache=new Map();
 const fp=s=>{if(!cache.has(s))cache.set(s,H.fingerprint(s));return cache.get(s);};
 const samePin=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>b[k]===undefined||a[k]===b[k]);
 const bodyPin=(p,b)=>typeof F[p]==="string"&&samePin(fp(F[p]),b);
 const P=J("gate_pins.json"),Q=J("CONTROL_REVIEW_REQUIREMENTS.json"),B=J("history/failed_first_twentieth/gate_pins.json");
 const D=J("CONTROLLER_DELTA.json"),W=J("WORKFLOW_DELTA.json"),cfg=J("CONFIG_DELTA.json"),R=J("RETRY_BASELINE_RECOVERY.json");
 const claim=J("ACTUAL_NATIVE_CLAIM.json"),API=J("ORIGINAL_INPUT_API_CONTRACT.json"),S=J("CURRENT_GATE_STATUS.json"),hist=J("RETRY_HISTORY_QUALIFICATION.json");
 const rr=J("owner_repair_review/INDEPENDENT_REPAIR_REVIEW.json"),old=J("history/previous_genuine_control/INDEPENDENT_CONTROL_REVIEW.json");
 const m=I.metadata;
 ck("actual candidate and sole early parent",m.commit.sha==="6df583ad3548a45796991732f3b35757f27d2851"&&m.commit.tree.sha==="25f71eb1d715792c22aa093316d4d0ae45f1e4cf"&&eq(m.commit.parents.map(x=>x.sha),["4697483195c491c6d8e63a3e4bdf38ab408e3ff4"]));
 ck("actual recursive packet complete",m.packet.sha==="fb58d3f973fccb95ef6502c3085cdaede5f1f0d0"&&m.packet.truncated===false&&m.packet.tree.length===4855);
 const raw=m.packet.tree.filter(x=>x.type==="blob");
 ck("all4032 physical modes sizes Git blobs",rows.length===4032&&raw.length===4032&&Object.keys(by).length===4032&&raw.every(r=>by[r.path]?.mode===r.mode&&by[r.path]?.bytes===r.size&&by[r.path]?.git_blob_sha1===r.sha));
 ck("normalized rows reconstruct actual packet",H.buildGitTree(rows,H).sha===m.packet.sha);
 for(const [key,excluded] of [["root","research"],["research","checkpoints"],["checkpoints","f86-twentieth60-owner-string-native-20261225"]]){
  const a=m.spines.current[key],b=m.spines.parent[key],clean=t=>t.tree.filter(x=>x.path!==excluded).map(({path,mode,type,sha})=>({path,mode,type,sha}));
  ck("actual outside-root unchanged "+key,eq(clean(a),clean(b)));
  ck("actual tree bytes match "+key,H.hashEntries(a.tree,H)===a.sha&&H.hashEntries(b.tree,H)===b.sha);
 }
 ck("current packet occurs at actual path",m.spines.current.checkpoints.tree.find(x=>x.path==="f86-twentieth60-owner-string-native-20261225")?.sha===m.packet.sha);
 const early=m.parent_packet.tree.filter(x=>x.type==="blob");
 ck("early seven bodies retained exact",early.length===7&&early.every(r=>by[r.path]?.mode===r.mode&&by[r.path]?.bytes===r.size&&by[r.path]?.git_blob_sha1===r.sha));
 ck("exact4025 additions no early modifications",rows.length-early.length===4025&&early.every(x=>by[x.path]));
 ck("complete4031 pin domain",Object.keys(P.files).length===4031&&eq(Object.keys(P.files).sort(),rows.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort()));
 ck("all4031 immutable pin values match physical identities",Object.entries(P.files).every(([p,h])=>by[p]?.sha256===h));
 ck("4030 approvals and eleven code exact counts",Q.current_file_count===4032&&Q.pin_count===4031&&Q.immutable_approval_count===4030&&Object.keys(P.code_sha256).length===11);
 ck("requirements exact code map and immutable exclusions",eq(Q.approved_code_sha256,P.code_sha256)&&eq(Q.immutable_approval_excludes_only,["INDEPENDENT_CONTROL_REVIEW.json"]));
 ck("all selected whole text bodies exact current identities",Object.keys(F).every(p=>by[p]&&bodyPin(p,by[p])));
 const oldRows=I.baseline_rows,arcs=Object.fromEntries(R.archived_before.map(x=>[x.path,x.archive]));
 ck("prior actual3985 baseline identities retained",oldRows.length===3985&&oldRows.every(r=>samePin(by[arcs[r.path]||r.path]||{},r)));
 ck("prior baseline tree authority exact",H.buildGitTree(oldRows,H).sha==="b38cbb3c6e9195f26d314c03706e0318cffa3331"&&R.baseline.commit==="6b90d72edaaaa409958a5c61193d1f29161983f3");
 ck("exact11 modifications47 additions against prior gate",cfg.operations.length===11&&R.changed_paths.length===11&&rows.length-oldRows.length===47&&eq(cfg.operations.map(x=>x.path).sort(),R.changed_paths.slice().sort()));
 for(const [p,d,count] of [["run_gate.py",D,5],["WORKFLOW.yml",W,7]]){
  const before=F["history/failed_first_twentieth/"+p],after=F[p];let f=before,b=after;
  ck(p+" exact full descriptors",bodyPin(p,d.current)&&bodyPin("history/failed_first_twentieth/"+p,d.baseline));
  ck(p+" exact delta group count",d.operations.length===count);
  for(let i=0;i<d.operations.length;i++){const o=d.operations[i];ck(p+" unique full forward "+i,f.split(o.before).length===2);f=f.replace(o.before,o.after);}
  for(let i=d.operations.length-1;i>=0;i--){const o=d.operations[i];ck(p+" unique full inverse "+i,b.split(o.after).length===2);b=b.replace(o.after,o.before);}
  ck(p+" complete two-direction reconstruction",f===after&&b===before);
 }
 for(const o of cfg.operations){
  ck("exact config before "+o.path,bodyPin(o.archived_before_file,o.before)&&samePin(by[o.archived_before_file],oldRows.find(x=>x.path===o.path)));
  ck("exact config after "+o.path,bodyPin(o.path,o.after||by[o.path]));
 }
 ck("cyclic config pins use actual physical rows",eq(cfg.cycle_dependent_after_bodies_bound_by_actual_map,["CONFIG_DELTA.json","gate_pins.json"]));
 const N=D.native_unit_unchanged,unit=s=>s.slice(s.indexOf(N.start_marker),s.indexOf(N.following_marker));
 ck("native3921 full span unchanged",unit(F["run_gate.py"])===unit(F["history/failed_first_twentieth/run_gate.py"])&&samePin(fp(unit(F["run_gate.py"])),N)&&N.bytes===3921&&N.sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 ck("genuine f4ca body exact",bodyPin("owner_repair_review/INDEPENDENT_REPAIR_REVIEW.json",{bytes:11970,sha256:"11879533404688dbffc964f4b5cd19afba46c40a0eb87bbec49354d46dcd2100",git_blob_sha1:"0f502ccf179fef4b1f85b7ad2c680a864291f08c"})&&rr.status==="PASS_STRICT_ADMISSION_OWNER_SELECTOR_REPAIR_UNEXECUTED");
 ck("historical167 downstream and46 component report preserved",rr.current_checks.downstream_metadata===167&&rr.current_checks.downstream_failed===0&&rr.current_checks.component===46&&rr.current_checks.component_failed===0&&rr.current_checks.author===36);
 let r=F["run_gate.py"];for(const o of D.operations.slice(1).reverse())r=r.replace(o.after,o.before);
 ck("whole current code equals genuine repaired body plus four route constants",r===F["owner_repair/run_gate.py"]&&samePin(fp(r),rr.current_controller));
 ck("current downstream provider exact reviewed body",bodyPin("CASE60_PROVIDER_CURRENT.py.txt",rr.current_provider_mirror)&&F["run_gate.py"].includes(F["CASE60_PROVIDER_CURRENT.py.txt"]));
 ck("strict factual owner comparison retained",D.operations[0].after==='and acceptance["admission_owner"] == "Root64 / bowen"'&&J("case_admission/ROOT_NATIVE_ACCEPTANCE.json").admission_owner==="Root64 / bowen");
 ck("old genuine review preserved with explicit miss",bodyPin("history/previous_genuine_control/INDEPENDENT_CONTROL_REVIEW.json",{bytes:881638,sha256:"effa71065fe8a2e4fb5fde42773fdd5da0bae3ff28423b2e220cb93cbaf5e91a"})&&hist.prior_genuine_controls.qualification.includes("missed"));
 ck("genuine prior full scope not replaced by component",eq(old.approved_scope,P.new_scope)&&rr.activation_authority===false&&rr.native_acceptance===false);
 ck("genuine fresh claim external body exact",F["retry_authority/OWNER_STRING_NATIVE_CLAIM.json"]===m.root_claim_text&&bodyPin("retry_authority/OWNER_STRING_NATIVE_CLAIM.json",claim.source));
 ck("exact current task identity and issuance fence",eq(claim.task,J("retry_authority/OWNER_STRING_NATIVE_CLAIM.json"))&&claim.task.taskId==="p196-r64-fourteen-three-nine-seven-twentieth-owner-string-native-60-1-1"&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.fence===1&&claim.task.status==="active"&&claim.task.resultEventId===null);
 ck("issuance timestamp bound not a live authority claim",claim.task.updatedAt===1798390544654&&claim.task.expiresAt===1798391444654&&claim.task.expiresAt-claim.task.updatedAt===900000&&claim.activation_authority===false&&Q.claim_is_snapshot_root_live_check_required===true);
 ck("task scope identical across strict code maps",P.native_task===claim.task.taskId&&P.native_task_fence===1&&eq(Q.current_claim,claim.task)&&eq(S.claim,claim.task)&&eq(API.current_retry.task,claim.task)&&F["run_gate.py"].includes('TASK = "'+claim.task.taskId+'"')&&F["run_gate.py"].includes("NATIVE_FENCE = 1"));
 const route={branch:"research/f86-twentieth60-owner-string-native-20261225",workflow:".github/workflows/research-f86-twentieth60-owner-string-native-20261225.yml",packet_root:"research/checkpoints/f86-twentieth60-owner-string-native-20261225"};
 ck("all current route descriptors agree",P.proposed_branch===route.branch&&P.proposed_workflow===route.workflow&&eq(S.route,route)&&Object.keys(route).every(k=>API.current_retry[k]===route[k]));
 ck("workflow own push and exact active path",F["WORKFLOW.yml"].includes("branches: ["+route.branch+"]")&&F["WORKFLOW.yml"].includes("'refs/heads/"+route.branch+"'")&&F["WORKFLOW.yml"].includes("Path('"+route.workflow+"')")&&F["WORKFLOW.yml"].includes(route.packet_root));
 ck("only current executable hash changes from baseline",eq(Object.keys(P.code_sha256).sort(),Object.keys(B.code_sha256).sort())&&Object.entries(P.code_sha256).every(([p,h])=>p==="run_gate.py"?h===by[p].sha256:h===B.code_sha256[p]));
 for(const p of ["accepted_imports.json","EXACT_SOURCE_CLOSURE.json","ACCEPTED60_HANDOFF.json","ENDPOINTS.json","TARGETS.json","CURRENT_PROJECTION_CONTRACT.json","runtime_manifest.json","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"]){ck("unchanged operative input "+p,P.files[p]===B.files[p]);}
 ck("scope60 one full target three stages retained",eq(P.new_scope,{accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3})&&eq(P.new_scope,Q.approved_scope));
 const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864},supplier={...limits,cpu_seconds:300,wall_seconds:300};
 ck("consumer1200 and supplier300 limits explicitly separate",eq(P.limits,limits)&&eq(Q.limits,limits)&&eq(API.consumer_limits,limits)&&eq(Q.supplier_limits,supplier)&&eq(API.supplier_limits,supplier));
 const G=J("EXACT_SOURCE_CLOSURE.json"),hand=J("ACCEPTED60_HANDOFF.json");
 ck("unchanged actual61/98/5 reachable cone",G.accepted_inputs===60&&G.total_nodes===61&&G.project_edges===98&&G.standard_edges===5&&G.all_nodes_reachable_from_target===true);
 ck("all60 inputs restore only",J("accepted_imports.json").imports.length===60&&hand.all_original_accepted_stages_restore_only===true&&hand.new_consumers_accepted===false);
 ck("current actual supplier admission unchanged",Q.actual_Case_admission==="a739c3bc775f8c56609afad0bc7386a444a0d348"&&P.files["case_admission/ROOT_NATIVE_ACCEPTANCE.json"]===B.files["case_admission/ROOT_NATIVE_ACCEPTANCE.json"]);
 ck("current source audit authorities and runtime all unchanged",eq(P.targets,B.targets)&&eq(P.source_authorities,B.source_authorities)&&eq(P.runtime,B.runtime)&&eq(P.closure,B.closure));
 const sr=J("twentieth_review/INDEPENDENT_SOURCE_REVIEW.json");
 for(const key of ["complete_source_type","complete_literal_audit_type","full_type","full_literal_type","public_telescope"]){ck("complete retained type "+key,typeof sr[key]==="string"&&sr[key]===old[key]);}
 ck("full original17/14/five boundary",sr.original_binders===17&&sr.original_premises===14&&sr.conclusion_implications===5&&old.additional_public_premises===0);
 for(const t of P.targets){ck("exact current source audit "+t.label,by[t.source_file].bytes===t.source_bytes&&by[t.source_file].sha256===t.source_sha256&&by[t.audit_file].bytes===t.audit_bytes&&by[t.audit_file].sha256===t.audit_sha256);}
 ck("unchanged reviewed21751 original verifier",API.verifier.bytes===21751&&API.verifier.sha256==="0ad11b6bf4459c50c8478d4b62f863a8936da8e606799fc788ffbfbefdb2295e"&&bodyPin(API.verifier.file,API.verifier)&&P.files[API.verifier.file]===B.files[API.verifier.file]);
 ck("all three codec exports and qualified unchanged body",eq(API.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"])&&API.codec.sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf"&&P.files[API.codec.file]===B.files[API.codec.file]);
 ck("current receipt export schemas unchanged",P.schema===B.schema&&F["run_gate.py"].includes("SCHEMA = 'p196-r64-fourteen-three-nine-seven-twentieth-native-v1'")&&F["WORKFLOW.yml"].includes("'p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1'"));
 const proj=J("CURRENT_PROJECTION_CONTRACT.json");
 ck("same nine projection paths and bounds",proj.expected_paths.length===9&&proj.raw_bytes_limit===16777216&&proj.compressed_bytes_limit===4194304&&proj.chunk_bytes===24576&&proj.entire_sealed_zip_precedes_projection===true);
 const oldFailure=J("prior_failure/ROOT_FAILURE_BOUNDARY.json");
 ck("exact previous failed identity retained",oldFailure.head==="22ff53f6992dae33eda88b7e3ac0d47267895346"&&oldFailure.run_id===52139994827&&oldFailure.job_id===161226459283&&oldFailure.native_acceptance===false&&oldFailure.native_run_json===null);
 ck("old bootstrap evidence no native interpretation",oldFailure.status==="ACTUAL_BOOTSTRAP_FAILURE_BEFORE_NATIVE_STAGE"&&F["prior_failure/r64-fourteen-three-nine-seven-twentieth-bootstrap.log"].includes("RuntimeError: Genuine actual Root Case admission differs"));
 ck("closed old original request counters retained",oldFailure.log_acquisitions===1&&oldFailure.artifact_acquisitions===0&&oldFailure.compact_decoder_invocations===1&&oldFailure.success_verifier_invocations===0);
 ck("current route original and native counters zero",Object.values(API.current_Twentieth_invocations).every(x=>x===0)&&hist.current_originals===0&&hist.current_verifier===0&&hist.current_decoder===0&&hist.current_native===0);
 ck("current actual identities remain null",API.actual_new_head===null&&API.actual_new_run===null&&API.actual_new_object===null&&S.actual_new_head===null&&S.actual_new_run===null&&S.actual_new_object===null);
 ck("disabled candidate and fresh approval placeholder",P.enabled===false&&S.enabled===false&&J("INDEPENDENT_CONTROL_REVIEW.json").current_approval===false&&S.current_genuine_control_review===null);
 ck("separate current context and Root activation retained",S.current_retry_context_review_pending===true&&API.root_alone_finalizes_activates_and_acquires_originals===true&&Q.original_bootstrap_failure.independent_failure_closure_required_before_activation===true);
 ck("current69 author records exact once",I.author_report.check_count===69&&I.author_report.failed_count===0&&JSON.stringify(I.author_report,null,2)+"\n"===F["OWNER_RETRY_DATA_CHECKS.json"]);
 ck("historical suites explicitly not rerun",hist.old_suites_rerun===false&&J("OWNER_RETRY_DATA_INPUT_RECIPE.json").historical_suites_rerun===false);
 ck("author readback exact candidate and counts",m.author_readback.candidate.commit===m.commit.sha&&m.author_readback.candidate.packet_tree===m.packet.sha&&m.author_readback.verification.leaf_count===4032&&m.author_readback.verification.actual_identity_failures.length===0);
 return{schema:1,status:fail.length?"FAIL_TWENTIETH_OWNER_RETRY_CONTROL_DATA":"PASS_TWENTIETH_OWNER_RETRY_CONTROL_DATA_INACTIVE",check_count:C.length,failed_count:fail.length,failed:fail,checks:C,reused_without_execution:{prior_downstream_metadata:167,component:46,prior_control_report:275,prior_author_report:72},execution:{current_author_DATA:1,current_independent_DATA:1,controller:0,project_helper:0,Python_AST:0,Lean:0,native:0,original_provider:0,compact_decoder:0,original_verifier:0,historical_suites:0,branch_ref_main_mutations:0}};
}
