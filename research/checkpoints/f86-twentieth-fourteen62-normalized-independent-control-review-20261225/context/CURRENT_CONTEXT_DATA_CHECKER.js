"use strict";
/* Bounded current context DATA only. Never executes the verifier, codec, controller, Lean or a provider. */
function verifyFourteen62NormalizedContext(files,H) {
 const checks=[],seen=new Set(),same=(a,b)=>H.canon(a)===H.canon(b),J=p=>JSON.parse(files[p]);
 const check=(name,value)=>{if(seen.has(name))throw Error("duplicate DATA predicate "+name);seen.add(name);checks.push({name,passed:!!value});};
 const c=J("CURRENT_ORIGINAL_CONTEXT.json"),t=J("ROOT_INPUT_TEMPLATE.json"),d=J("CURRENT_CONTEXT_DELTA.json");
 const old=J("history/PRIOR_CURRENT_ORIGINAL_CONTEXT.json"),ot=J("history/PRIOR_ROOT_INPUT_TEMPLATE.json");
 const pins=J("reference/gate_pins.json"),a=J("reference/accepted_imports.json"),graph=J("reference/EXACT_SOURCE_CLOSURE.json"),ep=J("reference/ENDPOINTS.json");
 const sr=J("reference/twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json"),projection=J("reference/CURRENT_PROJECTION_CONTRACT.json");
 const claim=J("ACTUAL_NATIVE_CLAIM.json"),claims=J("authority/CURRENT_CLAIMS_82.json"),closed=J("history/CLOSED_PRIOR_FAILED_TASK.json"),ledger=J("CURRENT_ORIGINAL_INVOCATION_LEDGER.json");
 const api=J("CURRENT_ORIGINAL_API_CONTRACT.json");
 function inverse(current,operations,prior,label) {
  const x=JSON.parse(JSON.stringify(current));
  for(let i=operations.length-1;i>=0;i--){
   const o=operations[i],ks=o.path.split("."),last=ks.pop();let v=x;
   for(const k of ks)v=v[k];
   check(label+".forward."+String(i+1).padStart(2,"0")+"."+o.path,same(v[last],o.after));
   if(o.existed_before)v[last]=o.before;else delete v[last];
  }
  check(label+".whole_inverse",same(x,prior));
 }
 check("delta.context_count",d.context_operations.length===22);
 check("delta.template_count",d.template_operations.length===6);
 inverse(c,d.context_operations,old,"context");inverse(t,d.template_operations,ot,"template");
 check("candidate.commit",c.candidate.commit==="c4c514dbdf969d5d39bf304746e645e7e60acfb7");
 check("candidate.packet",c.candidate.packet_tree==="a72fa0ea16ab1d3c0514c4320c591fa1b5a6d623");
 check("candidate.whole_tree",c.candidate.whole_tree==="0881905d2aa8d996c1c9768a87053c7a2d888e3b");
 check("candidate.same_root",c.candidate.root===c.candidate_root&&c.preparation_candidate===c.candidate.commit);
 check("candidate.template",same(t.required_current_resolution.candidate,c.candidate));
 check("route.branch",c.branch===pins.proposed_branch&&c.branch==="research/f86-fourteen-three-nine-seven-twentieth-fourteen-normalized-native-20261225");
 check("route.workflow",c.workflow===pins.proposed_workflow);
 check("gate.disabled",pins.enabled===false);
 check("scope.62_1_1_3",same(c.scope,{accepted_inputs:62,new_modules:1,new_endpoints:1,native_stages:3})&&same(c.scope,pins.new_scope));
 check("limits.actual_current",same(c.limits,pins.limits));
 check("limits.exact",same(c.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 for(const k of ["scope","limits","toolchain","stem","prefix","bootstrap","closure","expected_graph","expected_snapshot","runtime","runtime_manifest_identity","runtime_records_sha256","runtime_symlink_mode_absence_paths","runtime_root","compiler","checker","flags","allowed_axioms","stage_order","paths","export_omission_expectation"])
  check("unchanged."+k,same(c[k],old[k]));
 check("reference.count",Object.keys(c.reference_bindings).length===12);
 for(const [path,pin] of Object.entries(c.reference_bindings)){
  const fp=H.fingerprint(files["reference/"+path]);check("reference.whole."+path,same(fp,pin));
  check("reference.template."+path,same(t.known_reference_bindings[path],pin));
  if(path!=="gate_pins.json")check("reference.gate_pin."+path,pins.files[path]===fp.sha256);
 }
 check("target.exact",pins.targets.length===1&&same(c.target,pins.targets[0]));
 check("endpoint.exact",ep.endpoints.length===1&&same(c.endpoint,ep.endpoints[0]));
 check("source.current_identity",c.target.source_bytes===90214&&c.target.source_sha256==="5f6fe94d92943979b9772c4003dfdb6c5ba1dafd9ee3fc480e758c94163e520e");
 check("audit.exact_identity",c.target.audit_bytes===14746&&c.target.audit_sha256==="ecd9f3349d5661dceb706f54d10d345886a76a509bcc9759127288d17edfdfe8");
 check("source.current_alias",c.target.source_file.startsWith("incoming21_source/draft/")&&c.target.audit_file==="incoming21_source/draft/FullTypeAudit.lean.txt");
 check("review.current_candidate",sr.candidate.commit==="bb5878c2f33d86d2a76bf75629fe86dbd8274f2b");
 check("review.genuine_identity",c.authority.current_source_review.review_commit==="5dea421c5adeed6725ecb178653623ec58e97ba4"&&c.authority.current_source_review.sha256===H.fingerprint(files["reference/twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256);
 check("review.schema_status",sr.schema===1&&sr.status==="PASS_UNCOMPILED");
 check("review.no_native_claim",sr.compiled===false&&sr.native_acceptance===false&&sr.control_approval===false&&sr.new_object===null);
 check("review.full_source_type",c.endpoint.literal_type===sr.complete_source_type&&sr.full_type===sr.complete_source_type);
 check("review.full_literal_audit",c.endpoint.audit_literal_type===sr.complete_literal_audit_type&&sr.full_literal_type===sr.complete_literal_audit_type);
 check("review.full_telescope",c.endpoint.public_telescope===sr.public_telescope);
 check("review.original_17_14_5",c.endpoint.explicit_arguments===17&&c.endpoint.proof_premises===14&&c.endpoint.conclusion_implications===5&&sr.original_binders===17&&sr.original_premises===14&&sr.original_conclusion_implications===5);
 check("review.no_added_premise",sr.additional_public_premises===0&&same(sr.new_public_premises,[])&&c.endpoint.additional_public_premises===0&&same(c.endpoint.new_public_premises,[]));
 check("closure.counts",c.closure.nodes===63&&c.closure.project_edges===100&&c.closure.standard_edges===5&&Object.keys(c.expected_graph).length===63);
 check("closure.current_graph",same(c.expected_graph,graph.graph));
 check("snapshot.count",Object.keys(c.expected_snapshot).length===62&&a.imports.length===62&&c.accepted_import_count===62);
 const snapshot=Object.fromEntries(a.imports.map(r=>[r.module.replace(/\./g,"/")+".olean",r.object.sha256]));
 check("snapshot.current_manifest",same(snapshot,c.expected_snapshot));
 check("manifest.whole_hash",H.fingerprint(files["reference/accepted_imports.json"]).sha256===c.accepted_imports_sha256);

 check("claim.context_exact",same(c.authority.native_task_snapshot,claim)&&same(t.required_current_resolution.current_native_issuance,claim));
 check("claim.actual_issuance",same(claim.task,claims[claim.task.taskId]));
 check("claim.current_task",claim.task.taskId==="p196-r64-fourteen62-incoming21-normalization-native-62-1-1"&&pins.native_task===claim.task.taskId);
 check("claim.current_fence",claim.task.fence===1&&pins.native_task_fence===1&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.status==="active"&&claim.task.resultEventId===null);
 check("claim.times",claim.task.updatedAt===1798409808336&&claim.task.expiresAt===1798410708336);
 check("claim.closed_prior_exact",same(closed.task,claims[closed.task.taskId]));
 check("claim.closed_prior_failed",closed.task.status==="failed"&&closed.task.resultEventId===11161&&closed.task.taskId!==claim.task.taskId);
 check("prior.closed_originals",same(closed.closed_originals.counts,{original_log:1,artifact:0,compact_decoder:1,original_verifier:1})&&closed.closed_originals.native_admission===false&&closed.closed_originals.project_accepted_count_unchanged===62);
 check("prior.failed_run",closed.closed_originals.run_id===52177365033&&closed.closed_originals.job_id===161346480951&&closed.closed_originals.head==="0cf887e6ef9eef95f750666000d68c5196aa7e09");
 check("prior.rejected_verifier",closed.closed_originals.verifier_status==="REJECTED_MISSING_NATIVE_EVIDENCE");
 check("prior.context_failed_identity",c.provenance.closed_Fourteen_first_attempt.run_id===52177365033&&c.provenance.closed_Fourteen_first_attempt.resultEventId===11161);
 check("ledger.current_task",same(ledger.task,claim.task));
 check("ledger.current_zero",same(ledger.counts,{original_log:0,artifact:0,compact_decoder:0,original_verifier:0}));
 check("ledger.current_actual_null",Object.values(ledger.actual).every(v=>v===null)&&ledger.activation===false);
 check("ledger.prior_separate",same(ledger.closed_prior_attempt.counts,closed.closed_originals.counts)&&ledger.closed_prior_attempt.resultEventId===11161);
 check("context.actual_null",Object.values(c.actual).every(v=>v===null));
 check("template.actual_null",Object.values(t.actual).every(v=>v===null)&&t.control_review_commit===null);
 check("context.pending_control",c.authority.current_control_review===null&&c.authority.activation===null&&c.provenance.independent_current_review===null&&c.current_original_api.verifier.current_genuine_review===null);
 check("context.no_invented_root_authentication",c.authority.root_source_authentication===null);
 check("current.api_zero",same(api.current_original_counts,{LOG:0,ART:0,decoder:0,verifier:0})&&Object.values(api.actual).every(v=>v===null));
 check("current.context_zero",same(c.provenance.current_Fourteen_invocations,{LOG:0,ART:0,decoder:0,verifier:0,native:0}));
 for(const k of ["verifier","codec","hash_helpers"]){
  const x=c.current_original_api[k],fp=H.fingerprint(files[x.file]);
  check("api.whole."+k,fp.bytes===x.bytes&&fp.sha256===x.sha256&&fp.git_blob_sha1===x.git_blob_sha1);
 }
 check("api.verifier_unchanged",c.current_original_api.verifier.bytes===21804&&c.current_original_api.verifier.sha256==="4397baaa78e5716d47251f3254bc94aad553aedc4b72fa85b04e8a1f92fed866");
 check("api.verifier_genuine_prior",c.current_original_api.verifier.unchanged_exact_verifier_review==="b49248e8813a8b87430537232d696b95f8c2bd88"&&c.current_original_api.verifier.current_code_changes===0);
 check("api.entrypoint",c.current_original_api.verifier.entrypoint==="verifyTwentiethFourteen62Original"&&files[c.current_original_api.verifier.file].includes('function verifyTwentiethFourteen62Original(input,H,C)'));
 check("api.literal_current_review_key",files[c.current_original_api.verifier.file].includes('input.reference["twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json"]'));
 check("api.codec_exact",c.current_original_api.codec.bytes===14038&&c.current_original_api.codec.sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 check("api.three_exports",same(c.current_original_api.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"]));
 check("api.log_provenance",same(c.current_original_api.original_log_binding_required_fields,{acquisition_owner:"root",original_acquisitions:1}));
 check("api.control_provenance",same(c.current_original_api.control_review_binding_required_fields,["bytes","sha256","git_blob_sha1","review_commit"]));
 const expected=c.compact_decoder.expected_projection;
 check("projection.nine_paths",expected.paths.length===9&&same([...expected.paths].sort(),[...projection.expected_paths].sort()));
 check("projection.source_binding",same(expected.bindings[c.paths.source],{bytes:c.target.source_bytes,sha256:c.target.source_sha256}));
 check("projection.audit_binding",same(expected.bindings[c.paths.audit],{bytes:c.target.audit_bytes,sha256:c.target.audit_sha256}));
 check("projection.producer_source",same(projection.source,expected.bindings[c.paths.source]));
 check("projection.producer_audit",same(projection.audit,expected.bindings[c.paths.audit]));
 check("projection.bounds",expected.raw_bound===projection.raw_bytes_limit&&expected.compressed_bound===projection.compressed_bytes_limit&&expected.chunk_bound===projection.chunk_bytes);
 check("projection.exact_limits",expected.raw_bound===16777216&&expected.compressed_bound===4194304&&expected.chunk_bound===24576);
 check("projection.no_actual_claim",projection.native_head===null&&projection.native_run===null&&projection.native_job===null&&projection.object===null&&projection.source_native_acceptance_claimed===false);
 check("projection.historical_binary_omissions",c.export_omission_expectation.historical_objects.length===13);
 const corr=J("history/COMPACT_CONTEXT_SOURCE_BINDING_CORRECTION.json"),bad=J("history/PREPARATION_STALE_COMPACT_CONTEXT.json");
 check("history.stale_context_whole",same(H.fingerprint(files["history/PREPARATION_STALE_COMPACT_CONTEXT.json"]),corr.prior_context));
 check("history.stale_source_preserved",bad.compact_decoder.expected_projection.bindings[c.paths.source].bytes===90113);
 check("history.current_source_correction",same(corr.after,expected.bindings)&&same(corr.before,bad.compact_decoder.expected_projection.bindings)&&corr.source_gate_verifier_codec_changes===0);
 const fixed=JSON.parse(JSON.stringify(bad));fixed.compact_decoder.expected_projection.bindings=corr.after;
 check("history.correction_only",same(fixed,c));
 const failed=checks.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAIL_CURRENT_NORMALIZED_FOURTEEN62_CONTEXT_DATA":"PASS_CURRENT_NORMALIZED_FOURTEEN62_CONTEXT_DATA",check_count:checks.length,failed,checks,scope:c.scope,execution:{pure_DATA_only:true,historical_suite_reruns:0,controller_executions:0,verifier_executions:0,codec_executions:0,native_executions:0,original_requests:0},qualification:"Author current-context checks only. Current genuine controls/context approval, Root live claim validation and actual activation remain required. All original fields are null; prior failed originals remain closed."};
}
