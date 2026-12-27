"use strict";
const fs=require("fs"),path=require("path"),packet=process.argv[2],out=process.argv[3];if(!packet||!out)throw Error("Usage: node REPRODUCE_CONTROL.cjs PACKET OUTPUT_JSON");
const read=p=>fs.readFileSync(p,"utf8"),J=p=>JSON.parse(read(p)),base=__dirname,b=J(path.join(base,"INDEPENDENT_INPUT_BINDINGS.json")),F=Object.fromEntries(b.ordered_whole_text_paths.map(p=>[p,read(path.join(packet,p))]));
const H=eval(F["CARRY_HASH_HELPERS.js"]+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries})"),rows=J(path.join(base,"ACTUAL_GIT_ROWS.json")),metadata=J(path.join(base,"ACTUAL_GIT_METADATA.json"));
const old=JSON.parse(F["history/carry_fence1/gate_pins.json"]),by=Object.fromEntries(rows.map(r=>[r.path,r])),reloc=Object.fromEntries(JSON.parse(F["FENCE2_CONFIG_DELTA.json"]).operations.map(x=>[x.file,x.before_file]));
const baseline_rows=[...Object.keys(old.files),"gate_pins.json"].map(p=>({...by[reloc[p]||p],path:p}));
const author=eval(F["FENCE2_DATA_CHECKER.js"]+"\nverifyTwentiethCarryFence2")({files:F,rows},H);if(JSON.stringify(author,null,2)+"\n"!==read(path.join(base,"AUTHOR_FENCE2_DATA_REPRODUCED.json")))throw Error("Current55 author report differs");
const checker=eval(read(path.join(base,"INDEPENDENT_CONTROL_CHECKER.js"))+"\nreviewCarryFence2"),r=checker({files:F,rows,baseline_rows,metadata,author_report:author},H),t=JSON.stringify(r,null,2)+"\n";if(t!==read(path.join(base,"INDEPENDENT_CONTROL_CHECKS.json")))throw Error("Current independent report differs");fs.writeFileSync(out,t);if(r.failed_count)process.exitCode=1;

function checkReviewSchema(M,P,R,B,canon){const checks=[],ck=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>canon(a)===canon(b);
ck("required_schema_fields",R.required_review_fields.every(k=>Object.prototype.hasOwnProperty.call(M,k)));
ck("exact_current_status",M.schema===1&&M.status===R.required_status);
ck("exact_current_candidate",M.candidate.commit==="0ac4b8889e94f25d60f96bdb06614e717ec0a3a8"&&M.candidate_commit===M.candidate.commit&&M.candidate.tree==="3aa1c4c26d45069cd24837ddeda6a1c319ff481e"&&M.candidate.packet_tree==="f5b0c32cef3dbccdd5905e2162f1859a9369c53f");
ck("scope_and_limits",eq(M.approved_scope,R.approved_scope)&&eq(M.approved_limits,R.limits));
ck("exact_11_code_hashes",Object.keys(M.approved_code_sha256).length===11&&eq(M.approved_code_sha256,P.code_sha256));
const imm=Object.fromEntries(Object.entries(P.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
ck("exact_4126_immutable_hashes",Object.keys(imm).length===4126&&eq(M.approved_immutable_input_sha256,imm));
ck("workflow_and_handoff",M.approved_workflow_sha256===P.files["WORKFLOW.yml"]&&M.approved_input_handoff_sha256===P.files[R.approved_handoff_file]);
ck("exact_file_pin_approval_counts",M.current_file_count===4128&&M.pin_count===4127&&M.immutable_approval_count===4126&&M.code_hash_count===11);
ck("actual_fence2_issuance_snapshot",eq(M.current_claim,R.current_claim)&&M.current_claim.fence===2&&M.current_claim.agentNumber===64&&M.current_claim.owner==="bowen"&&M.claim_is_issuance_snapshot===true&&M.Root_live_authority_check_required===true);
ck("unchanged_source_audit_and_endpoint",eq(M.source,B.source)&&eq(M.audit,B.audit)&&M.module===B.module&&M.endpoint===B.endpoint);
ck("unchanged_complete_literal_types",["complete_source_type","complete_literal_audit_type","full_type","full_literal_type","public_telescope"].every(k=>typeof M[k]==="string"&&M[k]===B[k]));
ck("full17_14_five_no_new_premise",M.original_binders===17&&M.original_premises===14&&M.conclusion_implications===5&&M.additional_public_premises===0&&eq(M.new_public_premises,[]));
ck("current45_55_and3_pass",M.static_verification.independent_check_count===45&&M.static_verification.independent_failed===0&&M.static_verification.current_author_check_count===55&&M.static_verification.current_author_failed===0&&M.static_verification.author_readback_binding_checks===3&&M.static_verification.author_readback_failed===0);
ck("historical_f1_review_preserved_not_rerun",M.prior_review.commit==="f3d7aec493c2439405cf78b4e0decd0a0e1add3f"&&M.prior_review.readback==="1db1a8af84fadd9f2fb2c2e1a8aa7f56683fc9fb"&&M.static_verification.historical_suites_rerun===false);
ck("inactive_pending_context_no_result",M.enabled===false&&M.native_acceptance===false&&M.new_object===null&&M.actual_head===null&&M.actual_run===null&&M.original_data_interface.current_context_approval_separate_and_pending===true);
ck("zero_forbidden_execution",Object.values(M.execution).every(x=>x===0)&&M.candidate_change_requested===false&&M.P196==="UNDECIDED");
return {schema:1,status:checks.every(c=>c.pass)?"PASS_CURRENT_REVIEW_SCHEMA":"FAIL_CURRENT_REVIEW_SCHEMA",check_count:checks.length,failed_count:checks.filter(c=>!c.pass).length,checks};}
const main=J(path.join(base,"INDEPENDENT_CONTROL_REVIEW.json")),currentPins=JSON.parse(F["gate_pins.json"]),requirements=JSON.parse(F["CONTROL_REVIEW_REQUIREMENTS.json"]),priorMain=JSON.parse(F["history/carry_fence1/GENUINE_CONTROL_REVIEW.json"]),schema=checkReviewSchema(main,currentPins,requirements,priorMain,H.canon);if(JSON.stringify(schema,null,2)+"\n"!==read(path.join(base,"CURRENT_REVIEW_SCHEMA_CHECKS.json")))throw Error("Review schema report differs");
