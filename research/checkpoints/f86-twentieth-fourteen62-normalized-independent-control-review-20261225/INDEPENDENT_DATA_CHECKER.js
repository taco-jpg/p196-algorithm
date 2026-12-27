"use strict";
/* Independent bounded DATA over saved complete texts and actual Git identities.
   No controller, proof, codec, original verifier, provider, shell or native invocation. */
function verifyNormalizedFourteen62Review(input,H) {
 const F=input.files,G=input.context,E=input.evidence,checks=[],names=new Set();
 const same=(a,b)=>H.canon(a)===H.canon(b),J=p=>JSON.parse(F[p]),K=p=>JSON.parse(G[p]);
 const ck=(name,value,detail)=>{if(names.has(name))throw Error("duplicate check "+name);names.add(name);const r={name,passed:!!value};if(!value&&detail!==undefined)r.detail=detail;checks.push(r);};
 const memo=new Map(),fp=s=>{if(!memo.has(s))memo.set(s,H.fingerprint(s));return memo.get(s);};
 const pins=J("gate_pins.json"),old=J("history/failed_active62/gate_pins.json"),manifest=J("SOURCE_MANIFEST.json");
 const B=J("BASELINE62_PRESERVATION.json"),bb=J("BODY_BINDINGS.json"),req=J("CONTROL_REVIEW_REQUIREMENTS.json");
 const R=E.rows,rm=new Map(R.map(r=>[r.path,r])),bm=new Map(B.rows.map(r=>[r.path,r]));
 const raw=E.tree.tree.filter(x=>x.type==="blob"),rawMap=new Map(raw.map(r=>[r.path,r]));
 const small=r=>({mode:r.mode,bytes:r.bytes,git_blob_sha1:r.git_blob_sha1});
 ck("git.current_commit",E.raw.sha===E.candidate.commit&&E.raw.tree.sha===E.candidate.tree&&E.raw.parents.length===1&&E.raw.parents[0].sha===E.early.commit);
 ck("git.current_packet",E.tree.sha===E.candidate.packet_tree&&!E.tree.truncated&&raw.length===4996&&R.length===4996);
 ck("git.current_paths_unique",rm.size===4996&&rawMap.size===4996);
 ck("git.every_current_raw_leaf",R.every(r=>{const z=rawMap.get(r.path);return z&&z.mode===r.mode&&z.size===r.bytes&&z.sha===r.git_blob_sha1;}));
 ck("git.current_tree_reconstructed",H.buildGitTree(R,H).sha===E.candidate.packet_tree);
 ck("git.baseline_commit",E.baseline_raw.sha===B.actual_commit&&E.baseline_raw.tree.sha===B.whole_tree);
 ck("git.baseline_actual_tree",E.baseline_tree.sha===B.packet_tree&&!E.baseline_tree.truncated&&B.rows.length===4895);
 const brm=new Map(E.baseline_tree.tree.filter(x=>x.type==="blob").map(r=>[r.path,r]));
 ck("git.every_baseline_raw_leaf",brm.size===4895&&B.rows.every(r=>{const z=brm.get(r.path);return z&&z.mode===r.mode&&z.size===r.bytes&&z.sha===r.git_blob_sha1;}));
 ck("git.baseline_tree_reconstructed",H.buildGitTree(B.rows,H).sha===B.packet_tree);
 ck("baseline.old_pin_hashes",B.rows.every(r=>r.path==="gate_pins.json"?same(fp(F["history/failed_active62/gate_pins.json"]),{...small(r),sha256:r.sha256}):old.files[r.path]===r.sha256));
 ck("baseline.actual_pins_enabled",old.enabled===true&&old.activation_blockers.length===0);
 ck("baseline.old_genuine_control_whole",fp(F["history/failed_active62/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="2c79d02c235ebe94b5d28dd9ef6e4a99f48abbeb569c0830a3faafd3dffea87a");
 const prior=J("history/failed_active62/INDEPENDENT_CONTROL_REVIEW.json");
 ck("baseline.genuine_immutable_map",same(prior.approved_immutable_input_sha256,Object.fromEntries(Object.entries(old.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 ck("baseline.genuine_code_map",same(prior.approved_code_sha256,old.code_sha256));
 ck("baseline.exact_42_archives",B.overwritten_paths.length===42&&new Set(B.overwritten_paths).size===42&&B.archived_prefix==="history/failed_active62");
 ck("baseline.all4895_preserved",B.rows.every(r=>{const z=rm.get(B.overwritten_paths.includes(r.path)?B.archived_prefix+"/"+r.path:r.path);return z&&same(small(z),small(r))&&z.sha256===r.sha256;}));
 ck("baseline.old18_review_preserved",B.rows.filter(r=>r.path.startsWith("twentieth_fourteen_review/")).length===18&&B.whole_old_source_review_graft_archived===true);
 ck("baseline.no_unsupported_new_identity",R.every(r=>{
   if(Object.values(E.whole_bindings).some(z=>z.git_blob_sha1===r.git_blob_sha1&&z.sha256===r.sha256&&z.bytes===r.bytes&&z.mode===r.mode))return true;
   if(B.rows.some(z=>z.git_blob_sha1===r.git_blob_sha1&&z.sha256===r.sha256&&z.bytes===r.bytes&&z.mode===r.mode))return true;
   return E.grafts.some(g=>g.rows.some(z=>z.git_blob_sha1===r.git_blob_sha1&&z.sha256===r.sha256&&z.bytes===r.bytes&&z.mode===r.mode));
 }));
 for(const [path,body] of Object.entries(F)){const r=rm.get(path);ck("current.whole."+path,!!r&&same(fp(body),{...small(r),sha256:r.sha256}));}
 ck("pins.complete4995",Object.keys(pins.files).length===4995&&same(Object.keys(pins.files).sort(),R.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort()));
 ck("pins.every_sha256",Object.entries(pins.files).every(([p,h])=>rm.get(p)?.sha256===h));
 ck("pins.code13_exact",Object.keys(pins.code_sha256).length===13&&same(Object.keys(pins.code_sha256).sort(),req.code_files.slice().sort())&&Object.entries(pins.code_sha256).every(([p,h])=>pins.files[p]===h));
 ck("pins.immutable4994",Object.keys(pins.files).filter(x=>x!=="INDEPENDENT_CONTROL_REVIEW.json").length===4994);
 ck("bodymap.complete4991",bb.rows.length===4991&&bb.file_count===4991&&same(bb.excluded,["gate_pins.json","BODY_BINDINGS.json","SOURCE_MANIFEST.json","AUTHOR_DATA_INPUT_RECIPE.json","AUTHOR_DATA_CHECKS.json"]));
 ck("bodymap.every_identity",bb.rows.every(r=>{const z=rm.get(r.path);return z&&same(small(z),small(r))&&z.sha256===r.sha256;})&&same(bb.rows.map(r=>r.path).sort(),R.filter(r=>!bb.excluded.includes(r.path)).map(r=>r.path).sort()));
 ck("manifest.exact_counts",manifest.file_count===4996&&manifest.pin_count===4995&&manifest.immutable_approval_count===4994&&manifest.code_count===13);
 ck("manifest.disabled",manifest.native_acceptance===false&&manifest.activation===false&&manifest.source_compiled===false&&pins.enabled===false);
 for(const s of E.spines){
   let sha=s.whole_tree,ok=true;
   for(const q of s.steps){const e=q.raw.tree.find(x=>x.path===q.component&&x.type==="tree"&&x.mode==="040000");ok=ok&&q.raw.sha===sha&&!q.raw.truncated&&!!e&&e.sha===q.child;sha=q.child;}
   ck("git.path_spine."+s.label,ok&&sha===s.packet_tree);
 }
 ck("git.six_outside_root_comparisons",E.outside_root_checks.length===6&&E.outside_root_checks.every(x=>x.passed));
 const early=E.early_data;
 ck("early.current_checks_reused",early.check_count===39&&early.failed.length===0&&early.checks.every(x=>x.passed));
 ck("early.exact34_inverses_reused",early.inverse_checks.length===34&&early.inverse_checks.every(x=>x.passed));
 ck("early.current_code_bytes_unchanged",fp(F["run_gate.py"]).sha256===E.early_code.controller.sha256&&fp(F["WORKFLOW.yml"]).sha256===E.early_code.workflow.sha256);
 ck("delta.exact9_controller4_workflow",J("CONTROLLER_DELTA.json").operations.length===9&&J("WORKFLOW_DELTA.json").operations.length===4);
 ck("delta.whole_current_code_pins",same(fp(F["run_gate.py"]),J("CONTROLLER_DELTA.json").after)&&same(fp(F["WORKFLOW.yml"]),J("WORKFLOW_DELTA.json").after));
 const cd=J("CONFIG_DELTA.json"),header=x=>Object.fromEntries(Object.entries(x).filter(([k])=>!["files","code_sha256"].includes(k)));
 const next=JSON.parse(JSON.stringify(header(old))),back=JSON.parse(JSON.stringify(header(pins)));
 ck("config.nine_groups",cd.operations.length===9);
 for(const o of cd.operations){ck("config.before."+o.key,same(next[o.key],o.before));ck("config.after."+o.key,same(back[o.key],o.after));next[o.key]=o.after;back[o.key]=o.before;}
 ck("config.full_forward",same(next,header(pins)));ck("config.full_inverse",same(back,header(old)));
 const claim=J("ACTUAL_NATIVE_CLAIM.json"),claims=J("authority/CURRENT_CLAIMS_82.json"),closed=J("history/failed_active62/CLOSED_TASK_SNAPSHOT.json");
 ck("claim.authentic_root82_text",F["authority/CURRENT_CLAIMS_82.json"]===E.actual_root82_claims_text);
 ck("claim.issuance_exact",same(claim.task,claims[claim.task.taskId]));
 ck("claim.fresh_distinct_root64_f1",claim.task.taskId==="p196-r64-fourteen62-incoming21-normalization-native-62-1-1"&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.fence===1&&claim.task.status==="active"&&claim.task.resultEventId===null&&pins.native_task===claim.task.taskId&&pins.native_task_fence===1);
 ck("claim.prior_genuinely_closed",same(closed.task,claims[closed.task.taskId])&&closed.task.status==="failed"&&closed.task.resultEventId===11161&&closed.task.taskId!==claim.task.taskId);
 ck("claim.prior_originals_exact",same(closed.closed_originals,J("incoming21_source/failure/CLOSED_ORIGINAL_INVOCATION_LEDGER.json")));
 const scope={accepted_inputs:62,new_modules:1,new_endpoints:1,native_stages:3},limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 ck("scope.exact62_1_1_3",same(pins.new_scope,scope)&&same(req.scope,scope));
 ck("limits.exact1200",same(pins.limits,limits)&&same(pins.limits,old.limits)&&same(req.limits,limits));
 ck("route.distinct_owned",pins.proposed_branch==="research/f86-fourteen-three-nine-seven-twentieth-fourteen-normalized-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-fourteen-three-nine-seven-twentieth-fourteen-normalized-native-20261225.yml"&&pins.proposed_branch!==old.proposed_branch&&pins.proposed_workflow!==old.proposed_workflow);
 ck("code.unchanged_other12",Object.entries(pins.code_sha256).filter(([p])=>p!=="run_gate.py").every(([p,h])=>old.code_sha256[p]===h));
 ck("accepted.runtime.verifier.codec.unchanged",["accepted_imports.json","runtime_manifest.json","original_data/VERIFY_TWENTIETH_FOURTEEN62_ORIGINAL.js","original_data/COMPACT_ORIGINAL_CODEC.js","ACCEPTED62_HANDOFF.json"].every(p=>pins.files[p]===old.files[p]));
 ck("runtime.configuration_unchanged",same(pins.runtime,old.runtime)&&pins.runtime.actual_runtime_entry_count===5151&&pins.runtime.inventory_entry_count===5145&&pins.runtime.inventory_regular_file_count===4672&&pins.runtime.hydrator_parent_count===6);
 const nb=J("NATIVE_UNIT_BOUNDARY.json"),code=F["run_gate.py"],start=code.indexOf(nb.start),end=code.indexOf(nb.end,start),unit=code.slice(start,end);
 ck("native.exact3921",start>=0&&end>start&&fp(unit).bytes===3921&&fp(unit).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"&&nb.exact_baseline_unit_unchanged===true);
 ck("source.current_genuine_grafts",E.grafts.length===2&&E.grafts.every(g=>{
    const declared=J("SOURCE_CURRENT_BINDINGS.json").grafts.find(x=>x.prefix===g.prefix);
    return declared&&declared.commit===g.commit&&declared.packet_tree===g.packet_tree&&g.rows.length===declared.file_count&&H.buildGitTree(g.rows,H).sha===g.packet_tree&&g.rows.every(r=>{const z=rm.get(g.prefix+"/"+r.path);return z&&same(small(z),small(r))&&z.sha256===r.sha256;});
 }));
 const target=pins.targets[0],sr=J("twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json"),ep=J("ENDPOINTS.json").endpoints[0],graph=J("EXACT_SOURCE_CLOSURE.json");
 ck("source.current_source_identity",pins.targets.length===1&&target.source_bytes===90214&&target.source_sha256==="5f6fe94d92943979b9772c4003dfdb6c5ba1dafd9ee3fc480e758c94163e520e"&&fp(F[target.source_file]).sha256===target.source_sha256);
 ck("source.current_audit_identity",target.audit_bytes===14746&&target.audit_sha256==="ecd9f3349d5661dceb706f54d10d345886a76a509bcc9759127288d17edfdfe8"&&fp(F[target.audit_file]).sha256===target.audit_sha256);
 ck("source.genuine5dea_complete",fp(F["twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="7df06bbf1837b3bb21ab6ade31376d7cbe00951d8482c9f2fe767acc443033a0"&&sr.candidate.commit==="bb5878c2f33d86d2a76bf75629fe86dbd8274f2b");
 ck("source.real_false_null_false_schema",sr.native_acceptance===false&&sr.new_object===null&&sr.control_approval===false&&sr.compiled===false&&sr.status==="PASS_UNCOMPILED");
 ck("source.full_types",ep.literal_type===sr.complete_source_type&&sr.full_type===sr.complete_source_type&&ep.audit_literal_type===sr.complete_literal_audit_type&&sr.full_literal_type===sr.complete_literal_audit_type&&ep.public_telescope===sr.public_telescope);
 ck("source.full17_14_five",sr.original_binders===17&&sr.original_premises===14&&sr.original_conclusion_implications===5&&ep.explicit_arguments===17&&ep.proof_premises===14&&ep.conclusion_implications===5&&sr.additional_public_premises===0&&same(sr.new_public_premises,[]));
 ck("source.entire_public_boundary",sr.whole_prior_conclusion_preserved===true&&sr.public_statement_unchanged===true&&sr.public_proof_unchanged===true&&sr.entire_public_suffix_unchanged===true&&sr.private_proof_changed===true);
 ck("source.graph63_100_5_unchanged",graph.accepted_inputs===62&&graph.total_nodes===63&&graph.project_edges===100&&graph.standard_edges===5&&same(graph,J("incoming21_source/prior/EXACT_SOURCE_CLOSURE.json")));
 const projection=J("CURRENT_PROJECTION_CONTRACT.json"),previousProjection=J("history/failed_active62/CURRENT_PROJECTION_CONTRACT.json");
 ck("projection.same_nine_paths",same(projection.expected_paths,previousProjection.expected_paths)&&projection.expected_paths.length===9);
 ck("projection.exact_current_source",same(projection.source,{bytes:90214,sha256:target.source_sha256})&&same(projection.audit,{bytes:14746,sha256:target.audit_sha256}));
 ck("projection.same_bounds",projection.raw_bytes_limit===16777216&&projection.compressed_bytes_limit===4194304&&projection.chunk_bytes===24576);
 ck("projection.native_pending",projection.native_head===null&&projection.native_run===null&&projection.native_job===null&&projection.object===null&&projection.source_native_acceptance_claimed===false);
 const c=K("CURRENT_ORIGINAL_CONTEXT.json"),t=K("ROOT_INPUT_TEMPLATE.json"),ct=E.context_tree,cr=new Map(ct.tree.filter(x=>x.type==="blob").map(r=>[r.path,r]));
 ck("context.actual_commit",E.context_raw.sha===E.context_candidate.commit&&E.context_raw.tree.sha===E.context_candidate.tree&&E.context_raw.parents.length===1&&E.context_raw.parents[0].sha===E.candidate.commit);
 ck("context.whole37",!ct.truncated&&ct.sha===E.context_candidate.packet_tree&&cr.size===37&&Object.keys(G).length===37);
 for(const [path,body] of Object.entries(G)){const r=cr.get(path),q=fp(body);ck("context.whole."+path,!!r&&r.sha===q.git_blob_sha1&&r.mode===q.mode&&r.size===q.bytes);}
 ck("context.packet_reconstructed",H.buildGitTree(Object.entries(G).map(([path,b])=>({path,...fp(b)})),H).sha===E.context_candidate.packet_tree);
 ck("context.current_candidate",c.candidate.commit===E.candidate.commit&&c.candidate.root===E.candidate.root&&c.candidate.packet_tree===E.candidate.packet_tree&&c.candidate.whole_tree===E.candidate.tree);
 ck("context.route_scope_limits",c.branch===pins.proposed_branch&&c.workflow===pins.proposed_workflow&&same(c.scope,scope)&&same(c.limits,limits));
 ck("context.actual_target_endpoint",same(c.target,target)&&same(c.endpoint,ep));
 ck("context.reference12",Object.keys(c.reference_bindings).length===12);
 for(const [path,pin] of Object.entries(c.reference_bindings)){ck("context.current_ref."+path,G["reference/"+path]===F[path]&&same(fp(G["reference/"+path]),pin)&&same(pin,t.known_reference_bindings[path]));}
 ck("context.same_graph_runtime",same(c.expected_graph,graph.graph)&&same(c.runtime,JSON.parse(G["history/PRIOR_CURRENT_ORIGINAL_CONTEXT.json"]).runtime));
 ck("context.current_snapshot62",c.accepted_import_count===62&&Object.keys(c.expected_snapshot).length===62&&same(c.expected_snapshot,Object.fromEntries(J("accepted_imports.json").imports.map(r=>[r.module.replace(/\./g,"/")+".olean",r.object.sha256]))));
 ck("context.source_review_current",c.authority.current_source_review.review_commit==="5dea421c5adeed6725ecb178653623ec58e97ba4"&&c.authority.current_source_review.sha256===fp(F["twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256);
 ck("context.current_fresh_claim",same(c.authority.native_task_snapshot,claim)&&same(t.required_current_resolution.current_native_issuance,claim));
 ck("context.pending_control_not_native",c.authority.current_control_review===null&&c.authority.activation===null&&c.current_original_api.verifier.current_genuine_review===null&&Object.values(c.actual).every(v=>v===null)&&Object.values(t.actual).every(v=>v===null)&&t.control_review_commit===null);
 ck("context.current_zero_closed_prior",same(K("CURRENT_ORIGINAL_INVOCATION_LEDGER.json").counts,{original_log:0,artifact:0,compact_decoder:0,original_verifier:0})&&same(K("history/CLOSED_PRIOR_FAILED_TASK.json"),closed));
 ck("context.no_fabricated_root_authentication",c.authority.root_source_authentication===null);
 const expected=c.compact_decoder.expected_projection;
 ck("context.correct_source_projection",same(expected.bindings[c.paths.source],projection.source));
 ck("context.correct_audit_projection",same(expected.bindings[c.paths.audit],projection.audit));
 ck("context.current_nine_paths",same(expected.paths.slice().sort(),projection.expected_paths.slice().sort()));
 ck("context.bounded_projection",expected.raw_bound===16777216&&expected.compressed_bound===4194304&&expected.chunk_bound===24576);
 const cor=K("history/COMPACT_CONTEXT_SOURCE_BINDING_CORRECTION.json"),bad=K("history/PREPARATION_STALE_COMPACT_CONTEXT.json");
 ck("context.unpublished_stale_body_retained",same(fp(G["history/PREPARATION_STALE_COMPACT_CONTEXT.json"]),cor.prior_context)&&bad.compact_decoder.expected_projection.bindings[c.paths.source].bytes===90113);
 const fixed=JSON.parse(JSON.stringify(bad));fixed.compact_decoder.expected_projection.bindings=cor.after;
 ck("context.exact_preparation_correction",same(fixed,c)&&same(cor.before,bad.compact_decoder.expected_projection.bindings)&&same(cor.after,expected.bindings)&&cor.source_gate_verifier_codec_changes===0);
 const delta=K("CURRENT_CONTEXT_DELTA.json"),oldContext=K("history/PRIOR_CURRENT_ORIGINAL_CONTEXT.json"),oldTemplate=K("history/PRIOR_ROOT_INPUT_TEMPLATE.json");
 function inverse(obj,ops,prior,label){const x=JSON.parse(JSON.stringify(obj));for(const [i,o] of ops.entries()){const ks=o.path.split("."),last=ks.pop();let q=x;for(const k of ks)q=q[k];ck(label+".current."+String(i+1).padStart(2,"0")+"."+o.path,same(q[last],o.after));if(o.existed_before)q[last]=o.before;else delete q[last];}ck(label+".full_inverse",same(x,prior));}
 ck("context.delta22_template6",delta.context_operations.length===22&&delta.template_operations.length===6);
 inverse(c,delta.context_operations,oldContext,"context.delta");inverse(t,delta.template_operations,oldTemplate,"template.delta");
 const api=c.current_original_api;
 ck("original.verifier_exact21804",fp(G[api.verifier.file]).bytes===21804&&fp(G[api.verifier.file]).sha256==="4397baaa78e5716d47251f3254bc94aad553aedc4b72fa85b04e8a1f92fed866"&&G[api.verifier.file]===F[api.verifier.file]);
 ck("original.verifier_review_key",G[api.verifier.file].includes('input.reference["twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json"]')&&c.reference_bindings["twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json"].sha256===fp(F["twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256);
 ck("original.codec_exact14038",fp(G[api.codec.file]).bytes===14038&&fp(G[api.codec.file]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf"&&G[api.codec.file]===F[api.codec.file]);
 ck("original.all_three_exports",same(api.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"]));
 ck("original.exact_provenance_fields",same(api.original_log_binding_required_fields,{acquisition_owner:"root",original_acquisitions:1})&&same(api.control_review_binding_required_fields,["bytes","sha256","git_blob_sha1","review_commit"]));
 ck("original.qualified_codec_reused",api.codec.genuine_review==="35b8b267690f05310257dc3137651d62c3e276fb"&&api.codec.qualification.includes("undersubscribed")&&api.codec.qualification.includes("CRC"));
 ck("original.output_type_compatibility",["complete_source_type","full_type","complete_literal_audit_type","full_literal_type","public_telescope"].every(k=>typeof sr[k]==="string")&&sr.original_binders===17&&sr.original_premises===14&&sr.original_conclusion_implications===5);
 const fin=J("FINALIZATION_CONTRACT.json");
 ck("finalization.exact_status",req.required_status==="PASS_FOURTEEN_THREE_NINE_SEVEN_TWENTIETH_FOURTEEN62_NORMALIZED_SOURCE_CONTROL_REVIEW_INACTIVE"&&fin.required_control_status===req.required_status);
 ck("finalization.only_two_packet_replacements",same(fin.allowed_packet_replacements,["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"])&&fin.all_other_packet_bytes_unchanged===true&&fin.all_other_pin_fields_unchanged===true);
 ck("finalization.original_context_required",fin.original_code_context.required===true&&fin.original_code_context.approval===null&&req.original_code_context_review_required===true);
 ck("finalization.Root_only_live_same_fence",fin.owner==="Root64 / bowen"&&fin.live_same_fence_and_unused_route_required===true&&fin.original_acquisitions_and_activation_owner==="Root only");
 ck("finalization.no_old_proof_execution",fin.no_accepted_source_compilation_or_replay===true);
 ck("author.gate124_exact_saved_reproduction",E.author_gate.check_count===124&&E.author_gate.failed.length===0&&E.author_gate_text===F["AUTHOR_DATA_CHECKS.json"]&&E.author_gate_executions===1);
 ck("author.context164_exact_saved_reproduction",E.author_context.check_count===164&&E.author_context.failed.length===0&&E.author_context_text===G["CURRENT_CONTEXT_DATA_REPORT.json"]&&E.author_context_executions===1);
 const sc=J("history/AUTHOR_SOURCE_BOUNDARY_SELECTOR_CORRECTION.json");
 ck("history.author_four_schema_misses_retained",sc.first_checks.filter(x=>!x.passed).length===4&&sc.current_checks.every(x=>x.passed)&&sc.source_edits===0);
 ck("history.early_pending_labels_retained",J("EARLY_NORMALIZED_STATUS.json").full_current_packet_pending===true&&J("EARLY_NORMALIZED_STATUS.json").current_control_review_pending===true);
 const failed=checks.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAIL_NORMALIZED_FOURTEEN62_INDEPENDENT_DATA":"PASS_NORMALIZED_FOURTEEN62_INDEPENDENT_DATA",candidate:E.candidate,context:E.context_candidate,check_count:checks.length,failed,checks,reused_current_early:{schema_checks:39,exact_code_inverse_checks:34,rerun:0},author_reproductions:{gate:124,context:164,each_executions:1,historical_suites:0},scope,limits,execution:{pure_DATA_only:true,controller:0,project_helpers:0,AST:0,Lean:0,native:0,compact_decoder:0,original_verifier:0,original_requests:0,refs:0},qualification:"Independent current inactive gate and original-code/context review. Exact current source/previous control authority is reused; no full endpoint compilation or native acceptance is inferred. Root still requires complete review publication, fresh same-fence ownership and unused-route checks before activation."};
}
