function reviewBoundRepair(I,U,P){
 const checks=[],C=(id,ok,detail={})=>{checks.push({id,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(id);};
 const B=s=>U.utf8encode(s),H=s=>U.sha256(B(s)),J=s=>JSON.parse(s),stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const pin=(text,p,id,blob)=>C(id,B(text).length===p.bytes&&H(text)===p.sha256&&(!blob||blob===(p.git_blob||p.git_blob_sha1)));
 C("base_review_pass",I.baseReview.checks_failed===0&&I.baseReview.checks_passed===191);
 let derived=I.baseController;
 for(const [label,d] of [["carrier",I.carrierDelta],["intake",I.intakeDelta]]){
  const p=d.controller_patch,prior=derived;
  C(label+"_one_literal_input_pin_edit",p.occurrences===1&&derived.split(p.before).length===2);
  derived=derived.replace(p.before,p.after);
  C(label+"_whole_inverse",derived.replace(p.after,p.before)===prior);
 }
 C("actual_bound_controller_whole_forward",derived===I.files["prepare_ten_thirteen_parent_bits_gate.py"].content);
 const old=P(I.baseController),now=P(derived);
 C("exact_36_region_set",old.length===36&&now.length===36&&old.every((r,i)=>r.name===now[i].name));
 for(let i=0;i<old.length;i++)C("unchanged_executable_region_"+old[i].name,old[i].body===now[i].body);
 for(const frame of I.intakeDelta.metadata_frames){
  const name=frame.path.split("/").pop();
  pin(frame.before,frame.before_pin,"intake_frame_before_"+name);
  pin(frame.after,frame.after_pin,"intake_frame_after_"+name);
  C("actual_core_frame_"+name,I.files[name].content===frame.after);
 }
 let changedFields=0;
 for(const frame of I.finalDelta.frames){
  const name=frame.path.split("/").pop(),before=J(frame.before),after=J(frame.after);
  C("final_before_actual_"+name,I.files[name].content===frame.before);
  C("final_after_actual_"+name,I.finalFiles[name].content===frame.after);
  const keys=Object.keys(before).filter(k=>stable(before[k])!==stable(after[k]));
  changedFields+=keys.length;
  C("only_documentary_snapshot_"+name,keys.length>0&&keys.every(k=>["source_commit","reviewed_commit","source_snapshot"].includes(k)&&after[k]===I.core));
 }
 C("five_files_seven_documentary_fields",I.finalDelta.frames.length===5&&changedFields===7);
 const contract=J(I.finalFiles["CONTROL_REVIEW_CONTRACT.json"].content),scope=J(I.finalFiles["scope.json"].content),descriptor=J(I.files["SIX_ZERO_INTAKE.json"].content),project=J(I.files["PROJECT_CLOSURE.json"].content);
 C("required_actual_snapshot",contract.reviewed_commit===I.core&&contract.source_snapshot===I.core&&scope.source_commit===I.core);
 C("unarmed_scope",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 C("fixed_1_full2_3_2",[scope.new_module_count,scope.new_endpoint_count,scope.new_native_stages,scope.old_module_count].join(",")==="1,2,3,2");
 C("old_native_reexecution_zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&project.native_reexecution_of_old===0);
 C("actual_target_descriptor",H(stable(scope.targets))===contract.target_descriptor_sha256&&contract.target_descriptor_sha256==="2c9359208ac40cefbaad0bb0eb9f2537e760c2769cf6e1b4e047a0e6f0f82938");
 for(const [role,p] of Object.entries(contract.roles)){const name=p.path.replace(I.prefix+"/","");const file=I.files[name];pin(file.content,p,"actual_role_"+role,file.sha);}
 C("all_eight_roles",Object.keys(contract.roles).length===8);
 C("genuine_intake_exact_bytes",I.files["SIX_ZERO_ORIGINAL_BYTE_INTAKE_REVIEW.json"].content===I.intakeText);
 const intake=J(I.intakeText);
 C("actual_intake438_complete",intake.status==="ORIGINAL_BYTES_AND_THREE_ACCEPTED_RECEIPTS_VERIFIED"&&intake.checks_passed===438&&intake.checks_failed===0&&intake.blockers.length===0);
 C("genuine_intake_pin",descriptor.genuine_intake_review.commit===I.intakePin.commit&&descriptor.genuine_intake_review.path===I.intakePin.path&&descriptor.genuine_intake_review.git_blob_sha1===I.intakePin.git_blob&&descriptor.genuine_intake_review.sha256===I.intakePin.sha256&&descriptor.genuine_intake_review.bytes===I.intakePin.bytes);
 C("custody_ready",scope.accepted_six_zero_custody_ready===true&&descriptor.status==="BOUND_ORIGINAL_SIX_ZERO_BYTES"&&descriptor.blockers.length===0);
 C("original_partial_exact_bytes",I.files["SIX_ZERO_ORIGINAL_PARTIAL_ACCEPTANCE.json"].content===I.originalPartial);
 C("same_actual_carrier",descriptor.artifact.carrier_commit===intake.carrier.commit&&descriptor.artifact.carrier_path===intake.carrier.prefix&&descriptor.artifact.git_blob===intake.archive.computed_git_blob);
 C("whole_zip_stored_absent",descriptor.artifact.whole_zip_blob_stored===false&&intake.archive.path===null&&intake.archive.git_blob===null);
 const parts=descriptor.artifact.parts;C("four_original_chunks",parts.length===4);
 for(const p of parts){const original=I.chunks.chunks[p.index],graft=I.graftEntries.find(x=>x.name===p.file.split("/").pop());C("exact_original_chunk_"+p.index,["bytes","git_blob","sha256","offset"].every(k=>p[k]===original[k])&&graft.sha===p.git_blob&&graft.size===p.bytes);}
 C("one_old_module_only_restored_from_zip",intake.modules.length===1&&intake.failed_second_compile.native_acceptance===false);
 C("old_module_source_object_bound",["source","object","audit"].every(role=>descriptor[role].bytes===intake.modules[0][role].bytes&&descriptor[role].sha256===intake.modules[0][role].sha256));
 C("null_trace_and_key",descriptor.trace===null&&descriptor.canonical_replay_key===null&&intake.trace===null&&intake.canonical_replay_key===null);
 const t=scope.targets[0],src=I.files["sources/TenThirteenFifteenParentBitZero.lean.txt"],audit=I.files["sources/ParentBitZeroImportedAudit.lean.txt"],peerFile=I.files["reviews/ParentBitZero.COMBINED_REVIEW.json"],peer=J(peerFile.content);
 pin(src.content,I.sourcePin,"exact_a19a_source",src.sha);pin(audit.content,I.auditPin,"exact_a19a_audit",audit.sha);pin(peerFile.content,I.peerPin,"genuine_c178_peer",peerFile.sha);
 C("source_peer_complete",peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.checks_failed===0&&peer.blockers.length===0&&peer.native_acceptance===false&&peer.reviewed_commit==="a19a7a9ec60cc123aa857f6970fe2249bd77acf5");
 const publicTypes={},expanded={};
 for(const m of src.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){publicTypes[t.module+"."+m[1]]=src.content.slice(m.index+m[0].length,src.content.indexOf(":=",m.index+m[0].length)).trim();}
 const examples=[...audit.content.matchAll(/^example\b/gm)];
 for(let i=0;i<examples.length;i++){const m=examples[i];expanded[t.endpoints[i]]=audit.content.slice(m.index+m[0].length,audit.content.indexOf(":=",m.index+m[0].length)).trim();}
 C("full_two_type_maps_match",Object.keys(publicTypes).length===2&&stable(publicTypes)===stable(expanded)&&stable(publicTypes)===stable(peer.full_public_types)&&stable(expanded)===stable(peer.full_expanded_types));
 C("new_source_has_no_holes",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(src.content+"\n"+audit.content));
 return {schema:contract.required_schema,status:contract.required_status,reviewer:"root95",reviewed_commit:I.core,reviewed_source_snapshot:I.core,prepared_final:I.final,new_module_count:1,new_endpoint_count:2,old_module_count:2,new_native_stages:3,target_descriptor_sha256:contract.target_descriptor_sha256,source_api_reviews_preserved:true,source_audit_changed:false,blockers:[],...contract.roles,base_review:I.baseReview,actual_binding_checks:checks,checks_passed:I.baseReview.checks_passed+checks.length,checks_failed:0,native_invocations:0,original_endpoint_requests:0,source_audit_edited:false,actual_original_intake:I.intakePin,qualification:"Control/source approval for one new repaired module only. Actual native proof acceptance remains pending."};
}
