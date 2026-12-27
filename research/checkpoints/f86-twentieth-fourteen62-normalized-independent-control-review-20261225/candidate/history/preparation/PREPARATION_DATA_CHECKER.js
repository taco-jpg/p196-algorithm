"use strict";
function verifyFourteen62Preparation(files,H){
 const records=[],add=(id,pass)=>records.push({id,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b),p=n=>JSON.parse(files[n]);
 const c=files["run_gate.PREPARATION.py"],w=files["WORKFLOW.PREPARATION.yml"],v=files["original_data/VERIFY_TWENTIETH_FOURTEEN62_ORIGINAL.PREPARATION.js"];
 const status=p("PREPARATION_STATUS.json"),pending=p("PROVIDER_AND_CLAIM_PENDING.json"),target=p("TARGETS.json").targets[0],ep=p("ENDPOINTS.json").endpoints[0],review=p("source/INDEPENDENT_SOURCE_REVIEW.json"),authority=p("SOURCE_AUTHORITIES.json").authorities[target.module],graph=p("PLANNED_SOURCE_CLOSURE.json"),api=p("ORIGINAL_DATA_INTERFACE.json");
 for(const [key,final]of [["CONTROLLER_DELTA.json",c],["WORKFLOW_DELTA.json",w],["ORIGINAL_VERIFIER_DELTA.json",v]]){
  const d=p(key),before=files[d.baseline_file];let got=before;
  add(key+".before_identity",eq(H.fingerprint(before),d.before));
  add(key+".after_identity",eq(H.fingerprint(final),d.after));
  for(let i=0;i<d.operations.length;i++){const x=d.operations[i],count=x.count??1;add(key+".forward_count."+i,got.split(x.before).length-1===count);got=count===1?got.replace(x.before,x.after):got.split(x.before).join(x.after);}
  add(key+".whole_forward",got===final);
  for(let i=d.operations.length-1;i>=0;i--){const x=d.operations[i],count=x.count??1;add(key+".inverse_count."+i,got.split(x.after).length-1===count);got=count===1?got.replace(x.after,x.before):got.split(x.after).join(x.before);}
  add(key+".whole_inverse",got===before);
 }
 add("controller.seven_operations",p("CONTROLLER_DELTA.json").operations.length===7);
 add("workflow.five_operations",p("WORKFLOW_DELTA.json").operations.length===5);
 add("verifier.ten_operations",p("ORIGINAL_VERIFIER_DELTA.json").operations.length===10);
 const native=t=>t.slice(t.indexOf("        def stage(target, stage_name, command, new_object=None):\n"),t.indexOf('        need(len(record["targets"]) == 1 and len(record["stages"]) == 3\n'));
 add("native.whole_unit_exact",native(c)===native(files["baseline61/run_gate.py"])&&H.fingerprint(native(c)).bytes===3921&&H.fingerprint(native(c)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 add("controller.early_blocked",c.includes("CURRENT_PROVIDER_INTERFACE_COMPLETE = False")&&c.includes("ADMISSION_COMMIT = None")&&c.includes("NATIVE_FENCE = None")&&c.includes('need(False, "Actual Root Nine admission62, saved object and genuine current provider bindings are pending")'));
 add("controller.strict_preflight_preserved",c.includes("need(CURRENT_PROVIDER_INTERFACE_COMPLETE is True and ADMISSION_COMMIT is not None")&&c.includes('pins.get("enabled") is True')&&c.includes('pins.get("activation_blockers") == []'));
 add("controller.original_context_graph_guard",c.includes('dict(review["current_source_context"]["graph"]) ==')&&c.includes('read_json(packet / "EXACT_SOURCE_CLOSURE.json")["graph"]'));
 add("source.current_exact",H.fingerprint(files["source/Source.lean.txt"]).sha256===target.source_sha256&&H.fingerprint(files["source/Source.lean.txt"]).bytes===90113);
 add("audit.current_exact",H.fingerprint(files["source/FullTypeAudit.lean.txt"]).sha256===target.audit_sha256&&H.fingerprint(files["source/FullTypeAudit.lean.txt"]).bytes===14746);
 add("source.genuine_identity",H.fingerprint(files["source/INDEPENDENT_SOURCE_REVIEW.json"]).sha256===authority.sha256&&authority.review_commit==="b400f0074812602f0a8f442375197496b4e49e7f");
 add("source.genuine_candidate",eq(review.candidate,authority.bindings_candidate)&&eq(p("source/INDEPENDENT_BINDINGS.json").candidate,authority.bindings_candidate));
 add("source.genuine_585",review.status==="PASS_UNCOMPILED"&&review.static_verification.check_count===585&&review.static_verification.failed===0&&review.static_verification.author_records_reproduced===2521);
 add("source.root_review_independence",review.independence.reviewer==="Root64"&&review.independence.current_source_author==="Uniform"&&review.independence.current_source_authored_by_reviewer===false&&review.independence.current_source_edits===0);
 add("source.no_current_defect",review.current_findings.length===0&&review.candidate_correction_requested===false);
 add("source.native_pending",review.compiled===false&&review.native_acceptance===null&&review.new_object===null&&review.control_approval===null);
 add("source.full_scope",review.original_binders===17&&review.original_premises===14&&review.original_conclusion_implications===5&&review.additional_public_premises===0&&eq(review.new_public_premises,[]));
 const src=files["source/Source.lean.txt"],aud=files["source/FullTypeAudit.lean.txt"],name=target.endpoints[0].split(".").at(-1);
 const st=src.split("theorem "+name)[1].split(" := by")[0],at=aud.split("\nexample")[1].split(" :=")[0];
 add("source.entire_type",st===ep.literal_type&&st===review.complete_source_type&&st===review.full_type);
 add("audit.entire_literal_type",at===ep.audit_literal_type&&at===review.complete_literal_audit_type&&at===review.full_literal_type);
 add("source.public_telescope",review.public_telescope===ep.public_telescope&&review.public_telescope===authority.public_telescope_schema);
 add("source.full_prior_conclusion",review.whole_prior_conclusion_preserved===true);
 add("source.no_fabricated_root_auth",p("SOURCE_AUTHORITIES.json").review_is_root_authored===true&&p("SOURCE_AUTHORITIES.json").separate_fabricated_root_authentication===false);
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/mg)].flatMap(x=>x[1].trim().split(/\s+/));
 add("source.import_exact",eq(imports(src),target.source_imports)&&eq(imports(aud),[target.module]));
 add("graph.source_review_exact",eq(Object.fromEntries(review.current_source_context.graph),graph.graph));
 const edges=Object.values(graph.graph).flat();
 add("graph.actual_counts",Object.keys(graph.graph).length===63&&edges.filter(x=>x.startsWith("P196.")).length===100&&edges.filter(x=>!x.startsWith("P196.")).length===5);
 add("graph.not_admitted62",graph.accepted_inputs===null&&graph.actual_admission62===null&&graph.desired_restore_only_inputs===62&&graph.native_acceptance===false);
 add("scope.planned_only",eq(status.desired_scope,{accepted_inputs:62,new_modules:1,new_endpoints:1,native_stages:3})&&status.enabled===false&&status.activation===false&&status.branch_created===false);
 add("claim.pending",pending.actual_native_claim===null&&pending.native_fence===null&&status.actual_native_claim===null&&status.native_fence===null);
 add("admission.pending",pending.actual_root_admission62===null&&pending.actual_accepted62_manifest===null&&pending.actual_accepted62_snapshot===null&&pending.actual_nine_provider_record===null);
 add("codec.identity",H.fingerprint(files[api.codec.file]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 add("codec.three_exact_exports",eq(api.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"])&&api.codec.required_exports.every(x=>files[api.codec.file].includes("function "+x+"(")));
 add("verifier.interface",v.includes("function verifyTwentiethFourteen62Original(input,H,C)")&&api.verifier.entrypoint==="verifyTwentiethFourteen62Original"&&api.verifier.current_genuine_code_context_review===null);
 add("verifier.current_receipt_schema",v.includes("p196-r64-fourteen-three-nine-seven-twentieth-fourteen-native-v1-receipt")&&c.includes("p196-r64-fourteen-three-nine-seven-twentieth-fourteen-native-v1"));
 add("verifier.current_export_schema",v.includes("p196-r64-fourteen-three-nine-seven-twentieth-fourteen-evidence-export-v1")&&w.includes("p196-r64-fourteen-three-nine-seven-twentieth-fourteen-evidence-export-v1"));
 add("original.current_counts_zero",Object.values(api.invocations).every(x=>x===0)&&Object.values(api.current_actual).every(x=>x===null));
 add("original.prior_nine_closed",api.historical_nine_originals.run_id===52168817417&&api.historical_nine_originals.LOG===1&&api.historical_nine_originals.ART===0&&api.historical_nine_originals.decoder===1&&api.historical_nine_originals.verifier===1);
 add("original.full_provenance_contract",api.required_actual_provenance.original_log_binding.acquisition_owner==="root"&&api.required_actual_provenance.original_log_binding.original_acquisitions===1&&Object.hasOwn(api.required_actual_provenance.control_review_binding,"review_commit"));
 add("runtime.limit_preserved",c.match(/^LIMITS = .+$/m)[0]===files["baseline61/run_gate.py"].match(/^LIMITS = .+$/m)[0]);
 add("helpers.constants_preserved",c.match(/^EXACT_HELPERS = .+$/m)[0]===files["baseline61/run_gate.py"].match(/^EXACT_HELPERS = .+$/m)[0]);
 add("workflow.no_permissions_change",w.slice(w.indexOf("permissions:"),w.indexOf("concurrency:"))===files["baseline61/WORKFLOW.yml"].slice(files["baseline61/WORKFLOW.yml"].indexOf("permissions:"),files["baseline61/WORKFLOW.yml"].indexOf("concurrency:")));
 return {schema:1,status:records.every(x=>x.pass)?"PASS_BLOCKED_FOURTEEN62_PREPARATION_DATA":"FAIL_BLOCKED_FOURTEEN62_PREPARATION_DATA",check_count:records.length,failed:records.filter(x=>!x.pass),records,controller:0,Lean:0,native:0,decoder:0,original_verifier:0,original_requests:0,activation:false};
}
