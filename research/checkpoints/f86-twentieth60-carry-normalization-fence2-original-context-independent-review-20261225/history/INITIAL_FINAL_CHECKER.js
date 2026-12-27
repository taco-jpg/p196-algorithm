function exactJsonDelta(beforeText,afterText,operations,H){
 const before=JSON.parse(beforeText),after=JSON.parse(afterText);
 const copy=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>H.canon(a)===H.canon(b);
 const get=(o,p)=>p.reduce((v,k)=>v[k],o);
 const set=(o,p,v)=>{let q=o;for(const k of p.slice(0,-1))q=q[k];q[p.at(-1)]=copy(v);};
 const forward=copy(before),reverse=copy(after),checks=[];
 for(let i=0;i<operations.length;i++){const x=operations[i];checks.push({id:"forward."+i,pass:same(get(forward,x.path),x.before)});set(forward,x.path,x.after);}
 for(let i=operations.length-1;i>=0;i--){const x=operations[i];checks.push({id:"inverse."+i,pass:same(get(reverse,x.path),x.after)});set(reverse,x.path,x.before);}
 checks.push({id:"whole_forward",pass:JSON.stringify(forward,null,2)+"\n"===afterText},{id:"whole_inverse",pass:JSON.stringify(reverse,null,2)+"\n"===beforeText});
 return checks;
}

function checkCarryFence2FinalContext(input,H){
 const B=input.files,M=input.metadata,J=p=>JSON.parse(B[p]),eq=(a,b)=>H.canon(a)===H.canon(b),C=[],c=(id,p)=>C.push({id,pass:p===true}),fp=(s,p)=>{const q=H.fingerprint(s);return["bytes","sha256","git_blob_sha1","mode"].every(k=>q[k]===p[k]);};
 const E=J("CURRENT_ORIGINAL_CONTEXT.json"),T=J("ROOT_INPUT_TEMPLATE.json"),late=J("CURRENT_CONTROL_BINDING_DELTA.json"),full=J("CONTEXT_TRANSFER_DELTA.json"),ctrl=J("CURRENT_CONTROL_REVIEW.json"),identity=J("CONTROL_REVIEW_IDENTITY.json");
 const raw=JSON.parse(M.FINAL_RAW_COMMIT),tree=JSON.parse(M.FINAL_RAW_PACKET),cr=JSON.parse(M.CONTROL_RAW_COMMIT),rr=JSON.parse(M.CONTROL_READBACK_RAW_COMMIT);
 c("final.raw",raw.sha==="39cbf26af36ddbd3dbbdd573010f201c6947d792"&&raw.tree.sha==="3af99263c1aa410158439e0fb3272ea7ac9d6e84"&&raw.parents.length===1&&raw.parents[0].sha==="335299ec8533569ef5fa7e256b740574f64d0050");
 c("final.actual75",tree.sha==="5d02a472f9c557a050265212385da9a7d6d3615c"&&tree.truncated===false&&tree.tree.filter(x=>x.type==="blob").length===75);
 const rows=tree.tree.filter(x=>x.type==="blob"),map=Object.fromEntries(rows.map(x=>[x.path,x]));
 for(const [path,s]of Object.entries(B)){const p=H.fingerprint(s),r=map[path];c("final.whole."+path,!!r&&p.bytes===r.size&&p.git_blob_sha1===r.sha&&p.mode===r.mode);}
 c("final.whole74_runtime_identity",Object.keys(B).length===74&&map["reference/runtime_manifest.json"].sha===E.reference_bindings["runtime_manifest.json"].git_blob_sha1&&map["reference/runtime_manifest.json"].size===E.reference_bindings["runtime_manifest.json"].bytes);
 c("late.inverse_scope",late.groups.length===2&&late.groups[0].operations.length===2&&late.groups[1].operations.length===5);
 for(const g of late.groups){const before=input.early[g.file],after=B[g.file];c("late.before_pin."+g.file,fp(before,g.before));c("late.after_pin."+g.file,fp(after,g.after));for(const x of exactJsonDelta(before,after,g.operations,H))C.push({id:"late."+g.file+"."+x.id,pass:x.pass});}
 c("full.composed_scope",full.groups.length===2&&full.groups[0].operations.length===24&&full.groups[1].operations.length===27);
 for(const g of full.groups){const before=B[g.baseline_file],after=B[g.file];c("full.before_pin."+g.file,fp(before,g.before));c("full.after_pin."+g.file,fp(after,g.after));const result=exactJsonDelta(before,after,g.operations,H);c("full.composed_whole_inverse."+g.file,result.every(x=>x.pass));}
 c("control.current_raw",cr.sha==="19009474886f7a066147da05546ff010c80990d8"&&cr.parents.length===1&&cr.parents[0].sha===E.candidate.commit);
 c("control.current_context_pin",fp(B["CURRENT_CONTROL_REVIEW.json"],E.authority.current_control_review)&&E.authority.current_control_review.commit===cr.sha&&E.authority.current_control_review.candidate_commit===E.candidate.commit);
 c("control.required_positive_status",ctrl.schema===1&&ctrl.status==="PASS_FOURTEEN_THREE_NINE_SEVEN_TWENTIETH60_SOURCE_CONTROL_REVIEW_INACTIVE"&&ctrl.current_claim.fence===2&&ctrl.enabled===false&&ctrl.native_acceptance===false);
 c("control.current_template",T.control_review_commit===cr.sha&&T.actual.control_review_binding.review_commit===cr.sha&&fp(B["CURRENT_CONTROL_REVIEW.json"],T.actual.control_review_binding)&&eq(T.required_current_resolution.final_control,E.authority.current_control_review));
 c("control.current_saved_original_descriptor",fp(B["CURRENT_CONTROL_REVIEW.json"],T.required_saved_originals.current_control_review)&&T.required_saved_originals.current_control_review.review_commit===cr.sha);
 c("control.complete_readback",fp(B["authority/CONTROL_SOURCE_READBACK.json"],identity.complete_readback)&&identity.complete_readback.commit==="62a72f5a35106b7a8c03106800d7b0fba5523cd3"&&rr.sha===identity.complete_readback.commit&&rr.parents.length===1&&rr.parents[0].sha===cr.sha);

 const api=J("ORIGINAL_API_CONTRACT.json"),earlyApi=JSON.parse(input.early["ORIGINAL_API_CONTRACT.json"]),producer=J("CURRENT_PRODUCER_BINDINGS.json"),earlyProd=JSON.parse(input.early["CURRENT_PRODUCER_BINDINGS.json"]);
 const diff=(a,b)=>[...new Set([...Object.keys(a),...Object.keys(b)])].filter(k=>!eq(a[k],b[k]));
 c("api.exact_late_metadata_fields",eq(diff(api,earlyApi),["status","current_genuine_control_review"])&&eq(api.current_genuine_control_review,E.authority.current_control_review));
 c("producer.exact_late_metadata_fields",eq(diff(producer,earlyProd),["status","current_control_review"])&&eq(producer.current_control_review,E.authority.current_control_review));
 c("reference.no_late_change",eq(E.reference_bindings,JSON.parse(input.early["CURRENT_ORIGINAL_CONTEXT.json"]).reference_bindings)&&eq(T.known_reference_bindings,E.reference_bindings));
 c("claim.no_late_change",eq(E.authority.native_task_snapshot,JSON.parse(input.early["CURRENT_ORIGINAL_CONTEXT.json"]).authority.native_task_snapshot)&&E.authority.native_task_snapshot.task.fence===2);
 c("actual.all_pending",Object.values(E.actual).every(x=>x===null)&&E.authority.activation===null&&Object.entries(T.actual).filter(([k])=>k!=="control_review_binding").every(([,v])=>v===null));
 c("counters.zero",Object.values(E.provenance.current_Twentieth_invocations).every(x=>x===0)&&Object.values(producer.execution).every(x=>x===0));
 c("source_and_stage_contract_inherited",eq(E.target,JSON.parse(input.early["CURRENT_ORIGINAL_CONTEXT.json"]).target)&&eq(E.endpoint,JSON.parse(input.early["CURRENT_ORIGINAL_CONTEXT.json"]).endpoint)&&E.scope.accepted_inputs===60&&E.scope.native_stages===3&&E.limits.cpu_seconds===1200);
 c("interface.code_unchanged",api.verifier.sha256==="0ad11b6bf4459c50c8478d4b62f863a8936da8e606799fc788ffbfbefdb2295e"&&api.codec.sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf"&&eq(api.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"]));
 const author=J("CURRENT_CONTEXT_DATA.json");
 c("author126.authenticated_not_rerun",author.check_count===126&&author.failed_count===0&&author.failed.length===0&&author.checks.length===126&&author.checks.every(x=>x.pass===true)&&author.current_fence===2);
 c("author.no_execution_or_historical_rerun",author.verifier_executed===false&&author.codec_executed===false&&author.controller_executed===false&&author.native_executed===false&&author.original_acquisitions===0&&author.historical_suites_reexecuted===false);
 const failed=C.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_BOUNDED_FENCE2_FINAL_CONTEXT":"PASS_BOUNDED_FENCE2_FINAL_CONTEXT",candidate:E.candidate,context:{commit:raw.sha,tree:raw.tree.sha,packet_tree:tree.sha},check_count:C.length,failed_count:failed.length,failed,checks:C,execution:{bounded_DATA:1,historical_suites:0,author_checker:0,controller:0,original_verifier:0,compact_decoder:0,provider_originals:0,native:0},activation:false,native_acceptance:false};
}
