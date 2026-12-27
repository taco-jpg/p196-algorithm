"use strict";
function verifyTwentieth60Controls(I,H) {
 const F=I.files, R=I.rows, M=I.meta, checks=[];
 const eq=(a,b)=>H.canon(a)===H.canon(b), fp=s=>H.fingerprint(s), J=n=>JSON.parse(F[n]);
 const ck=(name,value)=>checks.push({name,passed:!!value});
 const p=J("gate_pins.json"),req=J("CONTROL_REVIEW_REQUIREMENTS.json"),a=J("case_admission/ROOT_NATIVE_ACCEPTANCE.json");
 const code=F["run_gate.py"],wf=F["WORKFLOW.yml"],by=Object.fromEntries(R.map(r=>[r.path,r]));
 const old=J("case_admission/ACCEPTED_PREVIOUS59_IMPORTS.json"),manifest=J("accepted_imports.json");
 const supplier="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport";
 const target="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethSupport";
 const L1200={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 const L300={...L1200,cpu_seconds:300,wall_seconds:300};
 ck("actual_commit",M.raw_commit.sha===M.candidate&&M.raw_commit.tree.sha===M.whole_tree);
 ck("actual_parent",eq(M.raw_commit.parents.map(x=>x.sha),M.parents));
 ck("actual_packet_tree",H.buildGitTree(R,H).sha===M.packet_tree);
 ck("actual_inventory",R.length===M.file_count&&new Set(R.map(r=>r.path)).size===R.length&&R.every(r=>r.mode==="100644"));
 ck("complete_pinned_inventory",eq(Object.keys(p.files).concat("gate_pins.json").sort(),R.map(r=>r.path).sort()));
 ck("complete_pin_row_join",R.every(r=>r.path==="gate_pins.json"?eq(fp(F[r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode}):p.files[r.path]===r.sha256));
 for(const n of M.whole_text_paths){const r=by[n],h=fp(F[n]);ck("whole_current_text:"+n,!!r&&["bytes","sha256","git_blob_sha1","mode"].every(k=>h[k]===r[k]));}
 const base=J("BASELINE71DE_RECOVERY.json");
 ck("parked3905_recovered",base.rows.length===3905&&base.rows.every(r=>by[r.current_path]&&["bytes","sha256","git_blob_sha1","mode"].every(k=>by[r.current_path][k]===r[k])));
 ck("parked_tree_identity",H.buildGitTree(base.rows.map(r=>({...r,path:r.path})),H).sha==="a21d454d6af42cde1c9e2bb566fd5fad5265d2bd");
 ck("disabled_no_current_approval",p.enabled===false&&J("INDEPENDENT_CONTROL_REVIEW.json").status.startsWith("PENDING_"));
 ck("scope60_1_1_3",eq(p.new_scope,{accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3}));
 ck("consumer_limits1200",eq(p.limits,L1200)&&eq(req.limits,L1200));
 const claim=J("ACTUAL_NATIVE_CLAIM.json").task;
 ck("actual_fence5_snapshot",eq(claim,{taskId:"p196-r64-fourteen-three-nine-seven-twentieth-native-60-1-1",agentNumber:64,owner:"bowen",fence:5,expiresAt:1798387522954,status:"active",resultEventId:null,updatedAt:1798386622954}));
 ck("strict_fence5_guard",code.includes("NATIVE_FENCE = 5\n")&&code.includes('claim["fence"] == NATIVE_FENCE')&&p.native_task_fence===5);
 ck("strict_first_push_route",code.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&code.includes('os.environ.get("GITHUB_EVENT_NAME") == "push"')&&code.includes('os.environ.get("GITHUB_REF") == "refs/heads/"+BRANCH'));
 const codeNames=[...code.match(/^CODE = \(([^\n]+)\)/m)[1].matchAll(/"([^"]+)"/g)].map(m=>m[1]);
 ck("exact11_executable_paths",codeNames.length===11&&eq(codeNames,req.code_files));
 ck("exact_code_hash_map",eq(req.approved_code_sha256,p.code_sha256)&&codeNames.every(n=>p.files[n]===p.code_sha256[n]));
 ck("current_controller_same_as_reviewed_early",fp(code).sha256==="9f754d25b2023fb7d5afb00efd7c402bcc44eb04f7bda0d3a0fd3477926f867d");
 ck("current_workflow_same_as_reviewed_early",fp(wf).sha256==="de3dec2f6d9f043eb7c1c4156f2127b3d965fa731f42c0275aef6b7b7afc01cc");
 const delta=J("CONTROLLER_DELTA.json"),before=F["history/parked71de/run_gate.py"];let forward=before,reverse=code;
 for(const[i,o]of delta.operations.entries()){ck("controller_unique_forward:"+i,forward.split(o.before).length===2);forward=forward.replace(o.before,o.after);}
 for(const[i,o]of [...delta.operations].reverse().entries()){ck("controller_unique_inverse:"+i,reverse.split(o.after).length===2);reverse=reverse.replace(o.after,o.before);}
 ck("five_whole_controller_inverses",delta.operations.length===5&&forward===code&&reverse===before);
 ck("zero_workflow_edits",J("WORKFLOW_DELTA.json").operations.length===0);
 const nb=J("NATIVE_UNIT_BOUNDARY.json"),start=code.indexOf(nb.start_marker),end=code.indexOf(nb.following_marker,start),unit=code.slice(start,end);
 ck("native3921_exact",start>=0&&end>start&&fp(unit).bytes===3921&&fp(unit).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 ck("whole_native_main_unchanged",code.slice(code.indexOf("def main():"))===before.slice(before.indexOf("def main():")));
 ck("whole_restoration_unchanged",code.slice(code.indexOf("def bind_restored("),code.indexOf("def main():"))===before.slice(before.indexOf("def bind_restored("),before.indexOf("def main():")));
 ck("same_object_replay_and_audit",code.includes('need(digest(obj) == same_hash, "Same-object replay identity changed")')&&code.includes('need(digest(obj) == same_hash, "Same-object imported audit identity changed")'));
 ck("no_accepted_recompilation",code.includes('old_source_compilations": 0')&&code.includes('old_replays": 0')&&code.includes("for target in targets:")&&p.targets.length===1);
 ck("exact_warning_resource_flags",code.includes('["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]'));
 ck("source_validator_unchanged",code.slice(code.indexOf("def validate_current_source_boundary("),code.indexOf("def preflight("))===before.slice(before.indexOf("def validate_current_source_boundary("),before.indexOf("def preflight(")));
 const bind=J("CASE59_ADMISSION_BINDING.json"),sp=J("case_actual/gate_pins.json"),sc=J("case_actual/INDEPENDENT_CONTROL_REVIEW.json");
 ck("current_admission_exact",a.native_acceptance===true&&a.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CASE_DECLARATION38_LOW_CARRY_NATIVE_ORIGINAL"&&fp(F["case_admission/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="c95b5c26ec4a60f55789b892617f6e1d104bd40e0f888f9f9a54d020bb539f8f");
 ck("supplier300_three_authorities",eq(a.limits,L300)&&eq(sp.limits,L300)&&eq(sc.approved_limits,L300));
 ck("supplier300_three_code_guards",['acceptance["limits"] == SUPPLIER_LIMITS','supplier_pins["limits"] == SUPPLIER_LIMITS','supplier_review["approved_limits"] == SUPPLIER_LIMITS'].every(s=>code.includes(s)));
 ck("supplier_immutable_review_map",eq(sc.approved_immutable_input_sha256,Object.fromEntries(Object.entries(sp.files).filter(([n])=>n!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 ck("supplier_review_hash",fp(F["case_actual/INDEPENDENT_CONTROL_REVIEW.json"]).sha256===a.source_authority.current_control_review.sha256);
 ck("actual_custody_chain",eq(a.actual.original_custody.native_head_ancestry,["5c25024252ead3a2cbae4accf67ea56b7c188874","a8a8c2927e94ce210f11a053a6a23ba5e9b5900a","63f1b5dea8e7056e33c8b5a6832c0a170ffd5155","3c3ec38434c5b098541f4129baac19a66fe53de3","128e14868ce5405bd0b506b3c0464b19dc957dbb"]));
 ck("all_supplier_grafts_physical",bind.grafts.every(r=>by[r.path]&&["bytes","sha256","git_blob_sha1","mode"].every(k=>by[r.path][k]===r[k])));
 const rec=J("ONE_ACCEPTED_COMPONENT.json").accepted_record,loc=J("case_admission/SOURCE_OBJECT_LOCATORS.json");
 ck("one_new_provider_exact",eq(manifest.imports,[...old.imports,rec])&&rec.module===supplier&&eq(rec.source,loc.source)&&eq(rec.object,loc.object));
 ck("previous59_full_bytes",F["original59/accepted_imports.json"]===F["case_admission/ACCEPTED_PREVIOUS59_IMPORTS.json"]&&fp(F["original59/accepted_imports.json"]).sha256==="023fe192ecf6b2234291d5ab29f62b54fd2a3adfe8c8aecd6c357bf636a529fa");
 let inverse=F["accepted_imports.json"];const md=J("ACCEPTED60_MANIFEST_DELTA.json");for(const[i,o]of [...md.operations].reverse().entries()){ck("manifest_unique_inverse:"+i,inverse.split(o.after).length===2);inverse=inverse.replace(o.after,o.before);}
 ck("four_manifest_inverses",md.operations.length===4&&inverse===F["original59/accepted_imports.json"]);
 ck("all_old_authorities_preserved",eq(manifest.providers,old.providers)&&eq(manifest.records,old.records)&&Object.entries(old).filter(([k])=>k.endsWith("_extension_authority")).every(([k,v])=>eq(v,manifest[k])));
 ck("complete_supplier_admission_retained",eq(rec.original_acceptance.full_original_root_receipt,a)&&rec.original_acceptance.commit==="a739c3bc775f8c56609afad0bc7386a444a0d348");
 const graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports]));graph[target]=[supplier];const reached=new Set();function visit(n){if(["Std","Init"].includes(n)||reached.has(n))return;if(!graph[n])throw Error("missing graph "+n);reached.add(n);graph[n].forEach(visit);}visit(target);
 ck("exact61_98_5_graph",Object.keys(graph).length===61&&Object.values(graph).flat().filter(n=>!["Std","Init"].includes(n)).length===98&&Object.values(graph).flat().filter(n=>["Std","Init"].includes(n)).length===5&&reached.size===61&&eq(graph,J("EXACT_SOURCE_CLOSURE.json").graph));
 const t=p.targets[0],tr=J("twentieth_review/INDEPENDENT_SOURCE_REVIEW.json"),ra=J("twentieth_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"),ep=J("ENDPOINTS.json").endpoints[0];
 const short=t.endpoints[0].split(".").at(-1),sourceType=F[t.source_file].split("theorem "+short)[1].split(" := by")[0],auditType=F[t.audit_file].split("\nexample")[1].split(" :=")[0];
 ck("exact_target_source_and_audit",t.module===target&&fp(F[t.source_file]).sha256==="834f7f840292b49e5ec0869c22446f6956491c5765291241a15907d1e3f2574b"&&fp(F[t.audit_file]).sha256==="d1c5a147b608a85e424a5db154395d82575ce002f9496a282ad2c07627179f6e");
 ck("full_original_types",sourceType===tr.complete_source_type&&sourceType===ra.complete_source_type&&sourceType===ep.literal_type&&auditType===tr.complete_literal_audit_type&&auditType===ra.complete_literal_audit_type&&auditType===ep.audit_literal_type);
 ck("full17_14_five_no_extra",tr.original_binders===17&&tr.original_premises===14&&tr.original_conclusion_implications===5&&tr.additional_public_premises===0&&eq(tr.new_public_premises,[]));
 ck("target_source_only",tr.native_acceptance===null&&tr.new_object===null&&ra.native_acceptance===false&&tr.candidate.commit==="f1300886f27fab2d29a6f47121249655cf0d967f");
 ck("historical_source_labels_retained",ra.current_source_context.accepted_inputs===58&&ra.current_native_dependency_resolution.Case_source_only_pending===true);
 ck("projection_pair_current",wf.includes("67892")&&wf.includes(t.source_sha256)&&wf.includes("14176")&&wf.includes(t.audit_sha256));
 ck("projection_bounds_unchanged",wf.includes("total>16*1024*1024")&&wf.includes("compressed_total>4*1024*1024")&&wf.includes("24576")&&wf.includes("'native_acceptance_claimed':False"));
 ck("sealed_archive_before_projection",wf.indexOf("with zipfile.ZipFile(out,'w'")<wf.indexOf("# Read-only byte projection"));
 ck("artifact_preserved_on_projection_error",wf.includes("Projection failure never changes the sealed artifact")&&wf.includes("if: always()")&&wf.includes("actions/upload-artifact@v4"));
 const api=J("ORIGINAL_INPUT_API_CONTRACT.json"),v=F[api.verifier.file];
 ck("current_original_schema_pair",v.includes("p196-r64-fourteen-three-nine-seven-twentieth-native-v1-receipt")&&v.includes("p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1"));
 ck("current_original_codec_exports",eq(api.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"]));
 ck("no_original_invocations",Object.values(api.current_Twentieth_invocations).every(n=>n===0));
 ck("codec_exact_unchanged",fp(F[api.codec.file]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 ck("root_ownership_retained",api.root_alone_finalizes_activates_and_acquires_originals===true);
 ck("descriptor_exact_keys",eq(p.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:p.files["INDEPENDENT_CONTROL_REVIEW.json"]})&&eq(p.closure,{file:"accepted_imports.json",sha256:p.files["accepted_imports.json"],expected_import_count:60}));
 ck("requirements_counts",req.current_file_count===R.length&&req.pin_count===R.length-1&&req.immutable_approval_count===R.length-2);
 ck("fresh_author_result",I.author_result.failed_count===0&&I.author_report_text===JSON.stringify(I.author_result,null,2)+"\n");
 const failed=checks.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAIL_INDEPENDENT_TWENTIETH60_CONTROLS":"PASS_INDEPENDENT_TWENTIETH60_CONTROLS",check_count:checks.length,failed_count:failed.length,failed,checks,execution:{controller:0,project_helper:0,Python_AST:0,Lean:0,native:0,original_provider_requests:0,compact_decoder:0,original_success_verifier:0,historical_suites:0},qualification:"Pure current DATA and static source review. No original verifier, controller, provider, or Lean invocation. Candidate remains inactive; Root must authenticate controls and current live authority."};
}

function verifyTwentieth60SelectorAmendment(I,H) {
 const F=I.files,R=I.rows,J=n=>JSON.parse(F[n]),M=J("ORIGINAL_API_METADATA_AMENDMENT.json"),P=J("gate_pins.json"),B=J("history/f143_original_api/gate_pins.json"),C=[],eq=(a,b)=>H.canon(a)===H.canon(b),ck=(name,ok)=>C.push({name,passed:!!ok}),fp=H.fingerprint,by=Object.fromEntries(R.map(r=>[r.path,r])),ar=Object.fromEntries(M.archived_before.map(r=>[r.path,r]));
 const before=I.baseline_rows, bm=Object.fromEntries(before.map(r=>[r.path,r])),mods=R.filter(r=>bm[r.path]&&r.git_blob_sha1!==bm[r.path].git_blob_sha1),adds=R.filter(r=>!bm[r.path]);
 ck("amendment_exact_nine_metadata_modifications",eq(mods.map(r=>r.path).sort(),M.archived_before.map(r=>r.path).sort())&&mods.length===9);
 ck("amendment_exact_sixteen_additions",eq(adds.map(r=>r.path).sort(),J("CONFIG_DELTA.json").added_paths.slice().sort())&&adds.length===16);
 ck("amendment_no_removals",before.every(r=>by[r.path]));
 ck("all_f143_leaf_identities_recover",before.length===3969&&before.every(r=>{const n=ar[r.path]?ar[r.path].archive:r.path,q=by[n];return q&&["mode","bytes","sha256","git_blob_sha1"].every(k=>q[k]===r[k]);}));
 ck("all_f143_before_texts_exact",M.archived_before.every(r=>fp(F[r.archive]).git_blob_sha1===bm[r.path].git_blob_sha1));
 ck("all_native_pin_fields_unchanged",eq(Object.fromEntries(Object.entries(P).filter(([k])=>k!=="files")),Object.fromEntries(Object.entries(B).filter(([k])=>k!=="files"))));
 ck("current_api_selects21751",J("ORIGINAL_INPUT_API_CONTRACT.json").verifier.file==="original_data_current/VERIFY_TWENTIETH60_ORIGINAL.js"&&J("CONTROL_REVIEW_REQUIREMENTS.json").current_original_verifier.sha256==="0ad11b6bf4459c50c8478d4b62f863a8936da8e606799fc788ffbfbefdb2295e");
 const D=J("original_data_current/VERIFIER_SCHEMA_DELTA.json"),old=F["original_data/VERIFY_TWENTIETH60_ORIGINAL.DRAFT.js"],now=F["original_data_current/VERIFY_TWENTIETH60_ORIGINAL.js"];let fw=old,rv=now;
 ck("exact_two_declared_schema_literals",D.operations.length===2);
 for(const [i,o]of D.operations.entries()){ck("schema_unique_forward:"+i,fw.split(o.before).length===2);fw=fw.replace(o.before,o.after);}
 for(const [i,o]of D.operations.slice().reverse().entries()){ck("schema_unique_inverse:"+i,rv.split(o.after).length===2);rv=rv.replace(o.after,o.before);}
 ck("complete_two_literal_forward",fw===now);ck("complete_two_literal_inverse",rv===old);
 ck("schema_current_producer_receipt",F["run_gate.py"].includes("SCHEMA = 'p196-r64-fourteen-three-nine-seven-twentieth-native-v1'")&&F["run_gate.py"].includes('record = {"schema": SCHEMA + "-receipt"')&&now.includes('run.schema==="p196-r64-fourteen-three-nine-seven-twentieth-native-v1-receipt"'));
 ck("schema_current_export_producer",F["WORKFLOW.yml"].includes("p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1")&&now.includes('exported.schema==="p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1"'));
 ck("uniform_context_review_separately_pending",J("ORIGINAL_INPUT_API_CONTRACT.json").verifier.independent_code_acceptance===null&&J("ORIGINAL_INPUT_API_CONTRACT.json").verifier.current_independent_review_owner==="Uniform");
 ck("historical212_report_preserved_not_executed",J("history/f143_original_api/AUTHOR_CURRENT_DATA_CHECKS.json").check_count===212&&M.historical212_not_rerun===true);
 for(const [level,selected]of [["root","research"],["research","checkpoints"],["checkpoints","f86-fourteen-three-nine-seven-twentieth-native-20261225"]]){
 const a=I.spines["current_"+level],b=I.spines["parent_"+level],clean=t=>t.tree.filter(r=>r.path!==selected).map(({path,mode,type,sha})=>({path,mode,type,sha}));
 ck("outside_packet_unchanged:"+level,eq(clean(a),clean(b)));
 ck("raw_current_tree_hash:"+level,H.hashEntries(a.tree,H)===a.sha);
 ck("raw_parent_tree_hash:"+level,H.hashEntries(b.tree,H)===b.sha);
 }
 ck("current_packet_spine",I.spines.current_checkpoints.tree.find(r=>r.path==="f86-fourteen-three-nine-seven-twentieth-native-20261225").sha===I.meta.packet_tree);
 ck("parent_packet_is_exact_f143",I.spines.parent_checkpoints.tree.find(r=>r.path==="f86-fourteen-three-nine-seven-twentieth-native-20261225").sha===M.baseline.packet_tree);
 ck("corrected_code_parent_is_f143_child",I.parent_commit.sha==="ce64af0f45bc47c6bf156d6290f8094ac90293ac"&&eq(I.parent_commit.parents.map(x=>x.sha),[M.baseline.commit]));
 const failed=C.filter(x=>!x.passed);return{checks:C,failed,check_count:C.length,failed_count:failed.length};
}

function verifyTwentieth60Review(I,H) {
 const base=verifyTwentieth60Controls(I,H),delta=verifyTwentieth60SelectorAmendment(I,H),checks=[...base.checks,...delta.checks],failed=checks.filter(r=>!r.passed);
 return {...base,status:failed.length?"FAIL_INDEPENDENT_TWENTIETH60_CONTROLS":"PASS_INDEPENDENT_TWENTIETH60_CONTROLS",check_count:checks.length,failed_count:failed.length,failed,checks,sections:{native_promotion_and_current_map:base.check_count,metadata_selector_amendment:delta.check_count},author_report:{check_count:I.author_result.check_count,failed_count:I.author_result.failed_count,exact_whole_report:I.author_report_text===JSON.stringify(I.author_result,null,2)+"\n"},historical_212_suite_executed:false};
}
