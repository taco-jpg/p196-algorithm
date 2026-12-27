function verifyCarry57ComposedControls(input,H){
"use strict";
const F=input.files,rows=input.rows,oldRows=input.prior_rows,G=input.git,D=input.decoder_files,W=input.workflow_unit;
const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint,J=p=>JSON.parse(F[p]);
const req=J("CONTROL_REVIEW_REQUIREMENTS.json"),pins=J("gate_pins.json"),fin=J("FINALIZATION_CONTRACT.json"),authority=J("FENCE2_AUTHORITY_AMENDMENT.json");
const M=new Map(rows.map(r=>[r.path,r])),O=new Map(oldRows.map(r=>[r.path,r])),R=new Map(G.current_packet.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
const scope={accepted_inputs:57,new_modules:1,new_endpoints:1,native_stages:3},limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
C("current_raw_commit",G.current_commit.sha==="ee791e79c4dc6ebecdf44046a54fc70b461af187"&&G.current_commit.tree.sha==="00f96e7119facee7922e3a378cb402cef817b8fc");
C("current_raw_sole_parent",eq(G.current_commit.parents.map(p=>p.sha),["92f0241de82585ca0a84ef4f6358eec040291677"]));
C("current_raw_packet",G.current_packet.sha==="6d4f3a7f1b4fd8b1c00e7d692360095d75071f1f"&&!G.current_packet.truncated&&G.current_packet.tree.length===3759);
C("complete_maps",rows.length===3115&&M.size===3115&&R.size===3115&&oldRows.length===3064&&O.size===3064&&Object.keys(pins.files).length===3114);
const changed=[],added=[],same=[];
for(const r of rows){
 const a=R.get(r.path),b=O.get(r.path);
 C("path:"+r.path,!r.path.startsWith("/")&&!r.path.split("/").some(x=>x===".."||x==="."||!x));
 C("actual_leaf:"+r.path,!!a&&a.mode===r.mode&&a.sha===r.git_blob_sha1&&a.size===r.bytes&&r.mode==="100644");
 C("pin:"+r.path,r.path==="gate_pins.json"?!Object.hasOwn(pins.files,r.path):pins.files[r.path]===r.sha256);
 if(b&&b.git_blob_sha1===r.git_blob_sha1){same.push(r.path);C("prior_same:"+r.path,b.bytes===r.bytes&&b.sha256===r.sha256&&b.mode===r.mode);}
 else{(b?changed:added).push(r.path);C("current_changed_body:"+r.path,typeof F[r.path]==="string");}
}
C("complete_delta",changed.length===14&&added.length===51&&same.length===3050&&oldRows.every(r=>M.has(r.path)));
C("declared_modified_paths",eq(changed.slice().sort(),J("CURRENT_COMPOSED_AMENDMENT.json").modified_paths.slice().sort()));
for(const p of Object.keys(F).sort()){const q=fp(F[p]),r=M.get(p);C("whole_size:"+p,!!r&&q.bytes===r.bytes&&q.mode===r.mode);C("whole_sha:"+p,!!r&&q.sha256===r.sha256);C("whole_git:"+p,!!r&&q.git_blob_sha1===r.git_blob_sha1);}
C("whole_text_coverage",Object.keys(F).length===91&&changed.concat(added).every(p=>Object.hasOwn(F,p)));
const bt=H.buildGitTree(rows,H),trees=new Map(G.current_packet.tree.filter(r=>r.type==="tree").map(r=>[r.path,r.sha]));
C("packet_reconstructed",bt.sha===G.current_packet.sha&&bt.tree_count===645);
for(const t of bt.trees)C("nested_tree:"+t.path,t.path?trees.get(t.path)===t.sha:t.sha===G.current_packet.sha);
let cps=G.prior_spine.checkpoints.tree.map(r=>({...r})),research=G.prior_spine.research.tree.map(r=>({...r})),root=G.prior_spine.root.tree.map(r=>({...r}));
const steps=[
["f86-seventeenth-carry-modulo-independent-control-review-20261225","9670419c122f6135daac01eecbead13275a81d5e","34a8fecb5fa4d54f1f39c6e341560f21b882e39d","add"],
["f86-seventeenth-carry-modulo-fence2-authority-preparation-20261225","4c1dd420901271af0785132e65146ebcb91ae2e6","9af058a02c17a82dd3b2fd289b876f0ee6c14183","add"],
["f86-seventeenth-compact-original-projection-20261225","098ea48bd83e7ae7df4602d5f66a819617f778b1","789a738c69eb584f4e422ad857b7a1293cf58a16","add"],
["f86-seventeenth-carry-modulo-native-20261225",G.current_packet.sha,G.current_commit.tree.sha,"replace"]];
for(const[path,sha,whole,op]of steps){
 const b=cps.find(r=>r.path===path);C("ancestor_delta:"+path,op==="add"?!b:b&&b.sha==="7cf8bba240facc2b72ec8963e63d924431439766");
 cps=cps.filter(r=>r.path!==path).concat({path,sha,mode:"040000",type:"tree"});const a=H.hashEntries(cps,H);
 research=research.map(r=>r.path==="checkpoints"?{...r,sha:a}:r);const bsha=H.hashEntries(research,H);
 root=root.map(r=>r.path==="research"?{...r,sha:bsha}:r);C("whole_ancestor_identity:"+path,H.hashEntries(root,H)===whole);
}
const prior=J("prior/fence1_full_control_review/INDEPENDENT_CONTROL_REVIEW.json");
C("historical_genuine_main",fp(F["prior/fence1_full_control_review/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="87489422393f8d34e9b0b17ed9f7eaa00aa13edae4d7acefd63e055bd821125b");
C("historical_candidate",prior.status===req.required_status&&prior.candidate.commit==="54ce06228a83e4fee204ea3e6173c4ed5343a621");
for(const r of oldRows.filter(r=>!["gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"].includes(r.path)))C("genuine_old_approval:"+r.path,prior.approved_immutable_input_sha256[r.path]===r.sha256);
const claim=J("ACTUAL_NATIVE_CLAIM.json").task,expectedClaim={taskId:"p196-r64-seventeenth-carry-modulo-native-57-1-1",agentNumber:64,owner:"bowen",fence:2,expiresAt:1798343523640,status:"active",resultEventId:null,updatedAt:1798342623640};
C("exact_current_claim",eq(claim,expectedClaim)&&eq(claim,req.current_claim)&&eq(claim,fin.actual_frozen_claim)&&eq(claim,authority.actual_current_claim));
C("genuine_claim_origin",fp(F["FENCE2_ROOT_ISSUANCE.json"]).sha256==="d7a2db9cf9f7487c13ced90d0afa2cf973483a2b4852114fb93a8652623aed73"&&eq(J("FENCE2_ROOT_ISSUANCE.json").claims[7].newClaim,claim));
C("snapshot_not_live",fin.snapshot_is_not_a_live_lease_claim===true&&fin.permitted_finalization.root_live_same_owner_fence_recheck===true&&authority.root_live_ownership_check_required===true);
C("disabled_scope_limits",pins.enabled===false&&eq(pins.new_scope,scope)&&eq(req.approved_scope,scope)&&eq(fin.scope,scope)&&eq(pins.limits,limits)&&eq(req.limits,limits));
C("pinned_toolchain",pins.toolchain==="leanprover/lean4:v4.19.0");
const replace=(s,groups,direction,label)=>{let out=s;for(const[gidx,g]of(direction==="inverse"?groups.slice().reverse():groups).entries()){const a=direction==="inverse"?g.after:g.before,b=direction==="inverse"?g.before:g.after;C(label+":"+direction+":"+gidx,a.length>0&&out.split(a).length-1===(g.count??1));out=out.split(a).join(b);}return out;};
const ctl=F["run_gate.py"],oldCtl=F["history/fence1_54ce/run_gate.py"],wf=F["WORKFLOW.yml"],oldWf=F["history/fence1_54ce/WORKFLOW.yml"];
C("fence_forward_exact",replace(oldCtl,authority.controller_groups,"forward","strictfence")===ctl);
C("fence_inverse_exact",replace(ctl,authority.controller_groups,"inverse","strictfence")===oldCtl);
C("only_two_strict_literals",authority.controller_groups.length===1&&pins.native_task_fence===2&&ctl.includes('type(claim.get("fence")) is int and claim["fence"] == 2')&&ctl.includes('type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 2'));


const cd=J("CARRY_CONTROLLER_DELTA.json"),wd=J("CARRY_WORKFLOW_DELTA.json"),cfg=J("CARRY_CONFIG_DELTA.json"),bctl=F["prior/normalization57_actual/run_gate.py"],bwf=F["prior/normalization57_actual/WORKFLOW.yml"],bp=J("prior/normalization57_actual/gate_pins.json");
C("complete_inverse_counts",cd.groups.length===9&&wd.groups.length===5&&cfg.groups.length===9);
for(const[label,b,a,d]of[["controller",bctl,ctl,cd],["workflow",bwf,wf,wd]]){C(label+"_forward",replace(b,d.groups,"forward",label)===a);C(label+"_inverse",replace(a,d.groups,"inverse",label)===b);C(label+"_identities",eq(fp(b),d.before)&&eq(fp(a),d.after));}
const bm=new Map(G.actual_failed_baseline_packet.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
for(const g of cfg.groups){if(g.kind==="whole_text"){const r=bm.get(g.path),p=fp(g.before);C("config_current:"+g.path,F[g.path]===g.after&&eq(fp(g.after),g.after_identity));C("config_old:"+g.path,!!r&&r.sha===p.git_blob_sha1&&r.size===p.bytes&&r.mode===p.mode&&eq(p,g.before_identity));}else{const project=o=>Object.fromEntries(Object.entries(o).filter(([k])=>!g.excluded_dependent_maps.includes(k)));C("config_pins_projection",eq(project(bp),g.before)&&eq(project(pins),g.after));}}
const fd=J("FENCE2_FILE_DELTA.json");C("whole_text_inverse_count",fd.whole_text_groups.length===13);
for(const g of fd.whole_text_groups){C("whole_inverse:"+g.path,eq(fp(F[g.before_file]),g.before)&&eq(fp(F[g.path]),g.after));C("archived_original:"+g.path,O.get(g.path)?.git_blob_sha1===fp(F[g.before_file]).git_blob_sha1);}
const oldPins=J("history/fence1_54ce/gate_pins.json"),project=o=>Object.fromEntries(Object.entries(o).filter(([k])=>!["files","control_review","native_task_fence"].includes(k)));
C("fence_pins_projection",eq(project(oldPins),project(pins))&&eq(project(oldPins),fd.pins_projection.before)&&eq(project(pins),fd.pins_projection.after)&&oldPins.native_task_fence===1&&pins.native_task_fence===2);
C("all14_old_bodies_preserved",changed.every(p=>typeof F["history/fence1_54ce/"+p]==="string"&&fp(F["history/fence1_54ce/"+p]).git_blob_sha1===O.get(p).git_blob_sha1));
const amendment=J("CURRENT_COMPOSED_AMENDMENT.json"),groups=authority.full_checker_groups.concat(amendment.transport_full_checker_groups);
C("optional_checker_forward",replace(F["history/fence1_54ce/CARRY_AUTHOR_DATA_CHECKER.js"],groups,"forward","optional_checker")===F["CARRY_AUTHOR_DATA_CHECKER.js"]);
C("optional_checker_inverse",replace(F["CARRY_AUTHOR_DATA_CHECKER.js"],groups,"inverse","optional_checker")===F["history/fence1_54ce/CARRY_AUTHOR_DATA_CHECKER.js"]);
C("old9465_not_reexecuted",req.historical_full9465_report_reexecuted===false&&J("FENCE2_DATA_REPORT.json").historical_full9465_report_reexecuted===false);
const from=(s,a)=>s.slice(s.indexOf(a)),between=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)+a.length));
C("complete_restore_main_identical",ctl.includes("def bind_restored(")&&from(ctl,"def bind_restored(")===from(oldCtl,"def bind_restored(")&&from(ctl,"def bind_restored(")===from(bctl,"def bind_restored("));
const native=between(ctl,"        def stage(",'        need(len(record["targets"])');
C("native3921_exact",fp(native).bytes===3921&&fp(native).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
for(const s of ['type(admitted["additional_public_premises"]) is list','admitted["additional_public_premises"] == []','need(digest(obj) == same_hash, "Same-object replay identity changed")','need(digest(obj) == same_hash, "Same-object imported audit identity changed")','raise RuntimeError("Actual stage failure: " + label)','"-DwarningAsError=true"','"-DautoImplicit=false"','"-DElab.async=false"'])C("unchanged_guard:"+s,ctl.includes(s)&&oldCtl.includes(s));
for(const p of req.code_files)C("code_hash:"+p,fp(F[p]).sha256===req.approved_code_sha256[p]&&pins.files[p]===req.approved_code_sha256[p]);
C("code_scope8",req.code_files.length===8&&Object.keys(req.approved_code_sha256).length===8);
const trans=J("COMPACT_TRANSPORT_BINDING.json"),td=J("transport/TRANSPORT_DELTA.json"),unit=JSON.parse(W.review_body);
C("exact_transport_supplier",trans.supplier_commit==="92f0241de82585ca0a84ef4f6358eec040291677"&&trans.supplier_parent==="93a8d535557163b70f457ecc4502afe3dddc7f0a"&&trans.complete_supplier_files.length===20);
for(const r of trans.complete_supplier_files)C("transport_graft:"+r.path,eq(fp(F["transport/"+r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode}));
C("transport_forward",replace(oldWf,td.groups,"forward","compact")===wf);
C("transport_inverse",replace(wf,td.groups,"inverse","compact")===oldWf);
C("supplier_workflows",F["transport/WORKFLOW_BEFORE.yml"]===oldWf&&F["transport/WORKFLOW_AFTER.yml"]===wf);
C("genuine_workflow_unit",fp(W.review_body).sha256==="583540a32f8bfe0b99ac655537c9b61502bf0800b626d1eab8554b646e4d94e4"&&unit.status==="PASS_COMPACT_POST_PRESERVATION_WORKFLOW_UNIT_REVIEW_UNEXECUTED"&&unit.candidate.commit===trans.supplier_commit&&unit.full_native_gate_approval===false);
C("workflow_unit_exact",eq(unit.approved_workflow_after,fp(wf))&&eq(unit.codec_interface_identity,fp(F["transport/COMPACT_PROJECTION_CODEC.js"]))&&unit.verification.independent_checks===130&&unit.verification.failed===0);
C("workflow_unit_report",eq(fp(W.report_body),unit.verification.DATA_report_binding)&&JSON.parse(W.report_body).failed.length===0);
C("preservation_boundaries",td.groups.length===1&&td.outside_projection_prefix_unchanged===true&&td.outside_projection_suffix_unchanged===true&&td.sealed_archive_creation_unchanged===true);
C("genuine_component_required",req.separate_transport_component_review_required===true&&req.required_decoder_component_reviewer==="Audit"&&req.required_decoder_component_supplier===trans.supplier_commit&&req.required_decoder_sha256===fp(F["transport/COMPACT_PROJECTION_CODEC.js"]).sha256&&fin.current_whole_control_review_must_bind_genuine_component_review===true);
C("frozen_pending_component_not_rewritten",trans.component_review===null&&trans.whole_control_review===null&&fin.current_component_review===null&&amendment.current_component_review===null);
const dep=J("accepted_imports.json"),closure=J("EXACT_SOURCE_CLOSURE.json"),handoff=J("ACCEPTED57_HANDOFF.json");
C("original57_manifest",fp(F["accepted_imports.json"]).sha256==="93aa0f9b3d1b86c0c5e09c1fe35148a0fdd36abd8d16a64d2942b51d960b857c"&&dep.imports.length===57&&dep.pending_roots.length===0&&dep.pending_producers.length===0&&dep.context_conflicts.length===0);
C("closure58_95_5",closure.accepted_inputs===57&&closure.pending_inputs===0&&closure.pending_admission_inputs===0&&closure.new_modules===1&&closure.endpoints===1&&closure.native_stages===3&&closure.total_nodes===58&&closure.project_edges===95&&closure.standard_edges===5);
C("restore_only57",handoff.all_original_accepted_stages_restore_only===true&&handoff.old_source_compilations===0&&handoff.old_replays===0);
C("runtime_same",eq(oldPins.runtime,pins.runtime)&&pins.runtime.actual_runtime_entry_count===5151);
const target=pins.targets[0],source=F[target.source_file],audit=F[target.audit_file],sr=J("carry_source_review/INDEPENDENT_SOURCE_REVIEW.json"),auth=J("carry_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"),ep=J("ENDPOINTS.json").endpoints[0];
C("single_full_target",pins.targets.length===1&&target.endpoints.length===1&&ep.endpoint===target.endpoints[0]&&ep.module===target.module&&J("ENDPOINTS.json").endpoints.length===1);
C("source_identity",fp(source).bytes===68755&&fp(source).sha256==="d0b51b8d23792633c11ec4b13db817077148dd80226820063362449193b46432"&&target.source_sha256===fp(source).sha256);
C("audit_identity",fp(audit).bytes===10750&&fp(audit).sha256==="b283b183f3dbb8ebf2b92767abefdc319a088e43aea74ab8561a6915eeacb404"&&target.audit_sha256===fp(audit).sha256);
const short=target.endpoints[0].split(".").at(-1),start=source.indexOf("theorem "+short),ts=start+("theorem "+short).length,te=source.indexOf(" := by",ts),as=audit.indexOf("example"),ae=audit.indexOf(" := by",as);
C("complete_source_type",start>=0&&te>ts&&source.slice(ts,te)===ep.literal_type&&ep.literal_type===sr.complete_source_type&&ep.literal_type===auth.complete_source_type);
C("complete_literal_audit_type",as>=0&&ae>as&&audit.slice(as+7,ae)===ep.audit_literal_type&&ep.audit_literal_type===sr.complete_literal_audit_type&&ep.audit_literal_type===auth.complete_literal_audit_type);
C("full17_14_five",source.includes(ep.full_declaration)&&ep.public_telescope===sr.public_telescope&&ep.public_telescope===auth.public_telescope&&ep.explicit_arguments===17&&ep.proof_premises===14&&ep.conclusion_implications===5&&ep.additional_public_premises===0);
C("genuine_source_schema",sr.schema===1&&sr.status==="PASS_UNCOMPILED"&&sr.candidate_commit==="a7df426dae7cec5c0927c61b0e06ada2658e9935"&&eq(sr.exact_source_scope,{new_modules:1,endpoints:1})&&sr.original_binders===17&&sr.original_premises===14&&sr.conclusion_implications===5&&eq(sr.additional_public_premises,[]));
C("genuine_source_hash",fp(F["carry_source_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="cc7007bece815c8e0fcc2d56753e7195638d64b8580490cc53b9ccfa63834bff");
C("root_source_actual_schema",auth.status==="PASS_ROOT_GENUINE_SEVENTEENTH_CARRY_MODULO_SOURCE_AUTHENTICATION"&&auth.source_only_uncompiled===true&&auth.native_acceptance===null&&auth.root_actual_reproduction.independent_checks===278&&auth.root_actual_reproduction.structural_author_records_reproduced===83&&auth.root_actual_reproduction.saved_author_records_authenticated===85&&auth.root_actual_reproduction.author_arithmetic_enumeration_predicates_rerun===0);
for(const p of ["accepted_imports.json","ACCEPTED57_HANDOFF.json","EXACT_SOURCE_CLOSURE.json","ENDPOINTS.json","TARGET_CONTRACTS.json","SOURCE_CURRENT_BINDINGS.json","carry_source_review/INDEPENDENT_SOURCE_REVIEW.json","carry_root_authentication/ROOT_SOURCE_AUTHENTICATION.json",target.source_file,target.audit_file])C("critical_unchanged:"+p,M.get(p).git_blob_sha1===O.get(p).git_blob_sha1&&M.get(p).sha256===O.get(p).sha256);
const originals=oldRows.filter(r=>r.path.startsWith("prior_normalization_failure/"));C("original_failure_count15",originals.length===15);for(const r of originals)C("original_failure_unchanged:"+r.path,M.get(r.path)?.git_blob_sha1===r.git_blob_sha1&&M.get(r.path)?.sha256===r.sha256);


const dr=JSON.parse(D["INDEPENDENT_DECODER_REVIEW.json"]),ds=JSON.parse(D["INPUT_SCHEMA.json"]),dq=JSON.parse(D["UNDERSUBSCRIBED_TREE_QUALIFICATION.json"]),db=JSON.parse(D["SOURCE_READBACK.json"]);
C("genuine_decoder_main",fp(D["INDEPENDENT_DECODER_REVIEW.json"]).sha256==="3ab4ff6908c34d48ecde9d21cf040ddf1f5b670abd8aeee9cf8ed5f292d596f8"&&dr.status==="PASS_COMPACT_ORIGINAL_DECODER_INDEPENDENT_DATA_REVIEW_QUALIFIED");
C("genuine_decoder_candidate",dr.candidate.commit===trans.supplier_commit&&dr.reviewer==="audit_existing"&&dr.author==="root"&&dr.component_scope==="DECODER_ONLY");
C("genuine_decoder_exact_current",dr.reviewed_component.sha256===fp(F["transport/COMPACT_PROJECTION_CODEC.js"]).sha256&&dr.reviewed_component.bytes===14038&&dr.reviewed_component.git_blob_sha1===fp(F["transport/COMPACT_PROJECTION_CODEC.js"]).git_blob_sha1);
C("genuine_decoder_counts",dr.verification.independent_check_count===270&&dr.verification.independent_failed.length===0&&dr.verification.author_check_count===79&&dr.verification.author_failed.length===0&&dr.verification.author_complete_report_byte_equal===true&&dr.verification.actual_execution==="Cloud Functions JavaScript");
C("decoder_schema_identity",fp(D["INPUT_SCHEMA.json"]).sha256==="ce504d37383b69b77147affedbb44046d04418be6f0b651886cec539f9386daa"&&ds.codec.sha256===dr.reviewed_component.sha256&&ds.codec.bytes===14038);
C("decoder_current_expected9_exact",eq(ds.fixed_current_expectation,J("transport/EXPECTED_PROJECTION.json"))&&ds.fixed_current_expectation.paths.length===9);
C("decoder_pinned_hash_helper",ds.hash_helper.sha256===fp(F["transport/HASH_HELPERS.js"]).sha256&&ds.hash_helper.bytes===fp(F["transport/HASH_HELPERS.js"]).bytes);
C("decoder_preserves_bounds",ds.protocol_contract.raw_file_and_aggregate_limit===16777216&&ds.protocol_contract.compressed_file_and_aggregate_limit===4194304&&ds.protocol_contract.chunk_bytes===24576&&ds.protocol_contract.success_requires_all_nine===true);
C("decoder_preserves_modes",eq(ds.protocol_contract.allowed_file_type_bits,[0,32768])&&ds.protocol_contract.permission_mask===4095&&eq(ds.protocol_contract.raw_zip_mode_range,[0,65535]));
C("decoder_qualification_retained",dr.qualification.incomplete_tree_observed===true&&dr.qualification.zlib_equivalent_malformed_rejection_claimed===false&&dq.status==="PASS_QUALIFIED"&&dq.check_count===9&&dq.failed.length===0&&fp(D["UNDERSUBSCRIBED_TREE_QUALIFICATION.json"]).sha256==="5163d7bdea7717b217ca0ca1ac0ec0929b5f94ca7d0ab56a6d4c0fed3d56be96");
C("decoder_no_archive_or_native_acceptance",dr.native_acceptance===false&&dr.whole_original51_archive_review_complete===false&&dr.final_workflow_control_approval===false&&ds.protocol_contract.native_acceptance_claimed===false&&ds.protocol_contract.projected_partial_objects_are_not_accepted===true&&ds.output_contract.native_acceptance===false);
C("decoder_no_exporter_execution",dr.verification.Python_exporter_executed===false&&dr.verification.local_Node_wrapper_executed===false&&dr.actions.original_endpoint_requests===0&&dr.actions.Lean_processes===0&&dr.actions.controller_processes===0);
C("decoder_saved_binary_only",dr.real_fixture_evidence.external_saved_binary.bytes===5224416&&dr.real_fixture_evidence.external_saved_binary.sha256==="83dfa07fe488360e8650b2aa3befd849e3a2c64a3d4a60266b6b185967b519ce"&&dr.real_fixture_evidence.external_saved_binary.original_endpoint_requests===0);
C("decoder_actual_raw_commit",input.decoder_commit.sha==="35b8b267690f05310257dc3137651d62c3e276fb"&&input.decoder_commit.tree.sha==="2703079afcdd7060c1a1d19ac681ac6bde560f98"&&eq(input.decoder_commit.parents.map(x=>x.sha),[trans.supplier_commit]));
C("decoder_whole_readback_identity",fp(D["SOURCE_READBACK.json"]).sha256==="1184069e8001826f4456c2683b8f97d820ea29c1171ba8d14ae656c96297b0fb"&&db.review_commit===input.decoder_commit.sha&&db.review_tree===input.decoder_commit.tree.sha&&db.complete_whole_reads===18);
const ar=input.author_reproduction,report=J("FENCE2_DATA_REPORT.json"),recipe=J("FENCE2_DATA_INPUT_RECIPE.json"),readback=JSON.parse(input.author_readback_body);
C("current202_exact_reproduction",ar.runtime==="Cloud Functions JavaScript"&&ar.checks===202&&ar.failed===0&&ar.exact_report===true&&eq(ar.report_pin,fp(F["FENCE2_DATA_REPORT.json"]))&&report.checks===202&&report.failed.length===0&&recipe.paths.length===71);
C("no_old_native_tests_reexecuted",ar.historical_full9465_reexecuted===false&&ar.decoder_tests_executed===false&&ar.Python_exporter_executed===false&&ar.controller===0&&ar.Lean===0&&ar.models===0&&ar.original_endpoints===0&&ar.refs===0);
C("author_current_readback",fp(input.author_readback_body).sha256==="d103fc88d0bfbbeef33070a924fa8f380aee5d1bf96e5679109fd8f271694e14"&&readback.candidate==="ee791e79c4dc6ebecdf44046a54fc70b461af187"&&readback.packet===G.current_packet.sha);
C("required_current_status",req.required_status==="PASS_SEVENTEENTH_CARRY_MODULO57_SOURCE_CONTROL_REVIEW_INACTIVE"&&fin.required_control_status===req.required_status);
C("strict_review_descriptor",eq(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===fp(F["INDEPENDENT_CONTROL_REVIEW.json"]).sha256);
C("pending_review_not_self_approval",J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_CURRENT_CONTROLS"&&J("INDEPENDENT_CONTROL_REVIEW.json").approved_scope===null&&J("INDEPENDENT_CONTROL_REVIEW.json").native_acceptance===null);
C("full_immutable_scope",req.immutable_approval_count===3113&&req.current_file_count===3115&&req.pin_count===3114&&eq(req.immutable_approval_excludes_only,["INDEPENDENT_CONTROL_REVIEW.json"])&&Object.keys(pins.files).filter(p=>p!=="INDEPENDENT_CONTROL_REVIEW.json").length===3113);
C("only_exact_finalization_changes",eq(Object.keys(fin.permitted_finalization).sort(),["replace_exact_pending_review","enable_gate","clear_activation_blockers","update_only_review_descriptor_and_review_file_pin","copy_exact_WORKFLOW_to_dedicated_route","source_runtime_resources_all_other_pins_unchanged","root_live_same_owner_fence_recheck"].sort())&&Object.values(fin.permitted_finalization).every(v=>v===true)&&fin.root_only_dispatch_and_intake===true&&fin.future_preflight_required===true&&fin.optional_local_project_preflight_executed===false);
C("same_unused_route_preparation",pins.proposed_branch===oldPins.proposed_branch&&pins.proposed_workflow===oldPins.proposed_workflow&&fin.branch===pins.proposed_branch&&fin.workflow===pins.proposed_workflow&&fin.current_workflow_is_inactive_packet_text===true);
const failed=checks.filter(r=>!r.pass);return{schema:1,status:failed.length?"FAIL_CURRENT_COMPOSED_CONTROL_DATA":"PASS_CURRENT_COMPOSED_CONTROL_DATA",candidate:"ee791e79c4dc6ebecdf44046a54fc70b461af187",checks:checks.length,failed,records:checks,scope,counts:{files:3115,pins:3114,immutable:3113,code:8,whole_texts:Object.keys(F).length,unchanged_prior:3050,modified_prior:14,added:51},separate_decoder_review:"35b8b267690f05310257dc3137651d62c3e276fb",qualification_preserved:true,historical_full9465_reexecuted:false,execution:{runtime:"Cloud Functions JavaScript",controller:0,project_helpers:0,AST:0,Lean:0,models:0,original_endpoints:0,refs:0},native_acceptance:false};
}
