return function inspect(input,H) {
 "use strict";
 const checks=[],models=[];
 const check=(name,ok,detail=null)=>checks.push({name,ok:!!ok,...(detail===null?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const body=n=>input.files[n].body,j=n=>JSON.parse(body(n));
 const canonicalPin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const s=body("Controller"),w=body("Workflow"),plan=j("Plan"),oldPlan=j("OriginalPlan"),activation=j("ActivationTemplate"),stage=j("StageContract"),delta=j("Delta");
 function functionBody(source,name){const all=Array.from(source.matchAll(/^(?:def|class) (\w+)[(:]/gm),m=>({name:m[1],at:m.index})),i=all.findIndex(x=>x.name===name);if(i<0)return null;return source.slice(all[i].at,i+1<all.length?all[i+1].at:source.indexOf('if __name__==')).trimEnd()+"\n\n";}
 function apply(before,edits,inverse){const lines=before.split("\n");for(const e of [...edits].reverse()){const p=inverse?e.new_start:e.old_start,a=inverse?e.new_lines:e.old_lines,b=inverse?e.old_lines:e.new_lines;if(!same(lines.slice(p,p+a.length),a))throw Error("Invalid inverse segment");lines.splice(p,a.length,...b);}return lines.join("\n");}
 for(const [name,file] of Object.entries(input.files))check("identity."+name,same(H.pin(file.body),canonicalPin(file.pin)));
 for(const [name,part] of [["Controller","controller"],["Workflow","workflow"]]){
  check("delta."+part+".forward",apply(body("Original"+name),delta[part].edits,false)===body(name));
  check("delta."+part+".inverse",apply(body(name),delta[part].edits,true)===body("Original"+name));
  check("delta."+part+".pins",same(delta[part].original,canonicalPin(input.files["Original"+name].pin))&&same(delta[part].selected,canonicalPin(input.files[name].pin)));
 }
 for(const [name,pin] of Object.entries(delta.literal_reused_functions)){
  const a=functionBody(body("OriginalController"),name),b=functionBody(s,name);
  check("literal_reuse."+name,a!==null&&a===b&&same(H.pin(b),canonicalPin(pin)));
 }
 const fix=j("PreentryCorrection");
 check("preentry_diagnostic.inverse",body("Controller").replace(fix.after,fix.before)===body("InitialController")&&fix.exact_inverse===true);
 check("preentry_diagnostic.not_native",fix.python_run===false&&fix.post_attempts===0&&fix.wrapper_acquisitions===0);
 check("plan.fixed_wrapper",same(plan.wrapper,input.root_supplied_wrapper)&&plan.wrapper.artifact===18335453247&&plan.wrapper.archive_bytes===4359724&&plan.wrapper.archive_sha256==="b6d167d6243734285ed4c89c45d72fa3dfd829e081efd12f74125df45fb795d2"&&plan.wrapper.expected_file_count===44);
 check("plan.original_literal",same(plan.original,oldPlan.original));
 check("plan.selection_literal",same(plan.selections,oldPlan.selections)&&plan.selections.length===14);
 check("plan.stages_literal",same(plan.stages,oldPlan.stages)&&plan.stages.length===4);
 const roleNames=plan.selections.map(r=>r.role);
 check("plan.unique_roles",new Set(roleNames).size===14);
 for(const row of plan.selections){
  check("selection."+row.role+".canonical_suffix",row.unique_component_suffix.split("/").every(p=>p&&![".",".."].includes(p))&&!/[\\:\0]/.test(row.unique_component_suffix));
  check("selection."+row.role+".controller",s.includes(JSON.stringify([row.role,row.unique_component_suffix])));
 }
 check("plan.explicit_write_permissions",same(plan.permissions,{contents:"write",actions:"read"}));
 check("plan.fixed_post_endpoint",plan.write_policy.endpoint==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"&&plan.write_policy.method==="POST"&&plan.write_policy.encoding==="base64");
 check("plan.budget_and_fail_closed",plan.write_policy.maximum_original_roles===14&&plan.write_policy.maximum_post_attempts_including_manifest===15&&plan.write_policy.all_original_members_verified_before_first_post===true&&plan.write_policy.whole_git_blob_readback_after_each_post===true&&plan.write_policy.automatic_retry===false&&plan.write_policy.other_git_writes===0);
 check("plan.original_requests_zero",plan.io_policy.original_artifact_download_requests===0&&plan.io_policy.wrapper_artifact_download_requests===1&&plan.io_policy.job_log_requests===0);
 check("plan.no_execution",["compiler_calls","provider_calls","runtime_calls","test_calls","target_calls"].every(k=>plan.io_policy[k]===0));
 check("controller.plan_pin",s.includes("PLAN_PIN="+JSON.stringify(canonicalPin(input.files.Plan.pin))));
 for(const [name,value] of [["RUN",plan.wrapper.run],["JOB",plan.wrapper.job],["ARTIFACT",plan.wrapper.artifact],["SIZE",plan.wrapper.archive_bytes]]){
  check("controller.constant."+name,s.includes(name+"="+value+"\n"));
 }
 check("controller.head_digest",s.includes('HEAD="'+plan.wrapper.head+'"')&&s.includes('DIGEST="'+plan.wrapper.archive_sha256+'"'));
 const guard=functionBody(s,"guard"),main=functionBody(s,"main"),post=functionBody(s,"publish_one"),verify=functionBody(s,"verified_wrapper"),download=functionBody(s,"download");
 const ordered=(t,parts)=>parts.every((p,i)=>t.indexOf(p)>=0&&(i===0||t.indexOf(parts[i-1])<t.indexOf(p)));
 check("control.guard_before_acquisition_and_post",ordered(main,["guard()","download()","verified_wrapper(wrapper_raw,plan)","PUBLICATION_QUEUE=queue",'save_local("PREWRITE_VERIFIED.json"',"PREWRITE_AUTHORIZED=True","publish_one(index)"]));
 check("control.exact_only_added_activation",guard.includes('len(diff["files"])==1')&&guard.includes('diff["files"][0]["filename"]==CONTROL')&&guard.includes('diff["files"][0]["status"]=="added"'));
 check("control.sole_parent_event",guard.includes('[p["sha"] for p in head["parents"]]==[parent]')&&guard.includes('event["before"]==parent and event["after"]==trigger')&&guard.includes('event["ref"]=="refs/heads/main"'));
 check("control.main_first_push",guard.includes('os.environ.get("GITHUB_EVENT_NAME")=="push"')&&guard.includes('os.environ.get("GITHUB_REF")=="refs/heads/main"')&&guard.includes('os.environ.get("GITHUB_RUN_ATTEMPT")=="1"')&&guard.includes('os.environ.get("GITHUB_RUN_NUMBER")=="1"'));
 check("control.distinct_explicit_write_review",guard.includes('peer["status"]=="PASS_HOSTED646137_BOUNDED_BLOB_PUBLICATION_REVIEW"')&&guard.includes('peer["write_policy"]==WRITE_POLICY')&&guard.includes('peer["script"]==source')&&guard.includes('peer["workflow"]==workflow_pin')&&guard.includes('peer["plan"]==PLAN_PIN')&&guard.includes('peer["failed"]==0'));
 check("control.current_and_parent_files",guard.includes('file_at(WORKFLOW,trigger)')&&guard.includes('(PACKET+"/PUBLISH.py",source)')&&guard.includes('(PACKET+"/PLAN.json",PLAN_PIN)')&&guard.includes('file_at(path,parent)'));
 check("control.wrapper_metadata_only",guard.includes('run["conclusion"]=="failure"')&&guard.includes('job["conclusion"]=="failure"')&&guard.includes('artifact["id"]==ARTIFACT')&&guard.includes('artifact["digest"]=="sha256:"+DIGEST'));
 check("transport.one_wrapper_download",download.includes('DOWNLOAD_CAPTURE["artifact_api_requests"]==1')&&download.includes('"/actions/artifacts/"+str(ARTIFACT)+"/zip"')&&(s.match(/archive_raw=download\(\)|wrapper_raw=download\(\)/g)||[]).length===1);
 check("transport.token_free_signed_request",download.includes('urllib.request.urlopen(urllib.request.Request(url),timeout=180)')&&download.includes('parsed.scheme=="https"'));
 check("transport.complete_wrapper_identity",download.includes('len(data)==SIZE and hashlib.sha256(data).hexdigest()==DIGEST'));
 check("transport.no_job_log_endpoint",!/(?:\/actions\/jobs\/|\/actions\/runs\/)[^"\n]*\/logs/.test(s));
 check("wrapper.safe_both_zip_inventories",verify.includes("validate_members(items)")&&verify.includes("validate_members(original_items)")&&verify.includes('sum(not x.is_dir() for x in items)==44'));
 check("wrapper.embedded_archive_binding",verify.includes('member("archive/HOSTED646137_VERIFIED_ORIGINAL.zip")')&&verify.includes('"sha256":original["archive_sha256"]},"embedded original archive"'));
 check("wrapper.original_receipt_verifier_reused",verify.includes("choose_and_bind(original_reader,original_items,plan)"));
 check("wrapper.all_member_hashes",verify.includes("member_pin(wrapper_reader,item,True)")&&verify.includes('wrapper_inventory.append({"name":item.filename,**measured'));
 check("wrapper.old_manifest_and_inventory",verify.includes('manifest["members"]==original_inventory')&&verify.includes('manifest["links"]==links')&&verify.includes('summary["manifest"]==original_metadata["MANIFEST.json"]["pin"]'));
 check("wrapper.capture_failure_bound",verify.includes('failure["owned_message"]=="One compressed evidence payload exceeds the decoder bound; full archive and selected bytes preserved"')&&verify.includes('failure["git_writes"]==0')&&verify.includes('failure["download"]["artifact_api_requests"]==1'));
 check("wrapper.exact_saved_fourteen",verify.includes('len(manifest["selected"])==14')&&verify.includes('[r["role"] for r in manifest["selected"]]==[r[0] for r in SELECTORS]'));
 check("wrapper.exact_original_copy_bytes",verify.includes('pin(saved_raw)==chosen["original"] and saved_raw==chosen["raw"]')&&verify.includes('records[0]["member"]==chosen["member"]')&&verify.includes('records[0]["original"]==chosen["original"]'));
 check("wrapper.selected_total_bound",verify.includes('sum(x["original"]["bytes"] for x in copies)<=33554432'));
 check("prewrite.original_set",main.includes('len(copies)==14 and 1<=len(queue)<=14'));
 check("prewrite.identical_alias_bytes",main.includes('prior["original"]==row["original"] and prior["raw"]==raw'));
 check("prewrite.complete_queue_identity",main.includes('len(queue)<=15 and all(pin(x["raw"])==x["original"] for x in queue)'));
 check("prewrite.manifest_first_hashed_last_posted",ordered(main,['manifest_raw=serial(manifest)','manifest_pin=save_local("PUBLICATION_MANIFEST.json"','queue.append({"roles":["manifest"]','save_local("PREWRITE_VERIFIED.json"','publish_one(index)'])&&main.includes('PUBLISHED[-1]["roles"]==["manifest"]'));
 check("prewrite.manifest_size",main.includes('len(manifest_raw)<=1048576'));
 check("post.fixed_queue_no_external_payload",post.includes("entry=PUBLICATION_QUEUE[index]")&&post.includes("index==len(POST_ATTEMPTS) and 0<=index<len(PUBLICATION_QUEUE)<=15"));
 check("post.prewrite_guard",post.includes('need(PREWRITE_AUTHORIZED,"All original byte verification must precede every POST")'));
 check("post.raw_rechecked",post.includes('pin(raw)==expected and len(raw)<=16777216'));
 check("post.literal_endpoint",post.includes('POST_URL=="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"'));
 check("post.base64_wire_keys",post.includes('{"content":base64.b64encode(raw).decode("ascii"),"encoding":"base64"}'));
 check("post.wire_response_bounds",post.includes("len(wire)<=22369752")&&post.includes("response.read(65537)")&&post.includes("len(response_raw)<=65536"));
 check("post.attempt_before_network",ordered(post,['save_local("publication/"+str(index).zfill(2)+".started.json"',"POST_ATTEMPTS.append(attempt)","urllib.request.Request(POST_URL","build_opener(NoRedirect).open(req,timeout=180)"]));
 check("post.one_write_site",(s.match(/method="POST"/g)||[]).length===1&&(s.match(/publish_one\(index\)/g)||[]).length===2);
 check("post.no_write_redirect",post.includes("build_opener(NoRedirect).open(req,timeout=180)"));
 check("post.expected_identity_before_readback",ordered(post,['value["sha"]==expected["git_blob"]',"remote_raw=read_blob(expected)",'remote_raw==raw',"PUBLISHED.append(verified)"]));
 check("post.readback_uses_expected_pin",!post.includes('value["url"]')&&!post.includes('response["url"]'));
 check("post.unknown_outcome_stops",post.includes('"outcome_if_interrupted":"UNKNOWN_NO_RETRY"')&&s.includes('"UNKNOWN_OR_UNCONFIRMED_NO_RETRY"')&&s.includes("raise SystemExit(1)"));
 check("post.no_retry_function",!/def \w*retry\w*\(/.test(s)&&!/\b(?:PUT|PATCH|DELETE)\b/.test(s));
 check("post.no_other_git_write_routes",!/(?:\/git\/refs|\/git\/trees|\/git\/commits|\/contents\/).*method="POST"/.test(s));
 check("post.no_execution_routes",!/\b(?:subprocess|exec|eval)\s*\(|os\.system\s*\(|importlib/.test(s));
 check("failure.no_attempt_is_not_started",s.includes('"last_attempt_outcome":("NOT_STARTED" if not POST_ATTEMPTS else'));
 check("failure.signal_to_receipt",s.includes("signal.signal(signal.SIGTERM,interrupted)")&&s.includes('raise InterruptedError("Publication interrupted; no automatic retry")'));
 check("failure.original_archives_saved",ordered(main,['save_local("archive/RECOVERY1_WRAPPER.zip"',"verified_wrapper(wrapper_raw,plan)","publish_one(index)"])&&verify.includes('save_local("archive/HOSTED646137_VERIFIED_ORIGINAL.zip",archive_raw)'));
 check("failure.final_artifact_paths",w.includes("if: always()")&&w.includes("actions/upload-artifact@v4"));
 check("logging.no_bulk_frames",!s.includes("def compressed_payload(")&&!s.includes("import zlib")&&!s.includes("P196_COMPRESSED646_CHUNK"));
 check("logging.compact_bound",s.includes("MAX_LOG_BYTES=65536")&&functionBody(s,"emit").includes("LOG_BYTES+size<=MAX_LOG_BYTES"));
 check("workflow.explicit_contents_write",(w.match(/contents: write/g)||[]).length===1&&w.includes("actions: read"));
 check("workflow.only_new_activation_path",w.includes("      - "+plan.control.only_added_activation+"\n")&&!w.includes("workflow_dispatch"));
 check("workflow.literal_bootstrap_identity",w.includes("EXPECTED="+JSON.stringify(canonicalPin(input.files.Controller.pin))));
 check("workflow.exact_cli",w.includes("run: python3 -B publish_original_blobs.py "+input.files.Controller.pin.git_blob+"\n"));
 check("workflow.first_attempt",w.includes('assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"')&&w.includes('assert os.environ["GITHUB_RUN_NUMBER"]=="1"'));
 check("workflow.token_explicit",w.includes("GITHUB_TOKEN: \${{ github.token }}"));
 check("disabled.no_parent_or_peer",activation.expected_parent===null&&activation.independent_peer===null&&activation.status==="DISABLED_AWAITING_ROOT_EXPLICIT_WRITE_REVIEW_AND_PARENT");
 check("disabled.controls_bound",same(activation.script,canonicalPin(input.files.Controller.pin))&&same(activation.workflow,canonicalPin(input.files.Workflow.pin))&&same(activation.plan,canonicalPin(input.files.Plan.pin)));
 check("disabled.explicit_write_scope",same(activation.write_policy,plan.write_policy)&&same(activation.wrapper,plan.wrapper)&&same(activation.io_policy,plan.io_policy));
 check("stage.no_activation_by_author",stage.no_self_activation===true&&stage.status==="DISABLED_UNACTIVATED_NO_REF_ACTION");
 check("stage.required_three",stage.required_stage_files.length===3&&stage.required_stage_files.every(r=>r.mode==="100644"));
 for(const [index,name] of [[0,"Controller"],[1,"Plan"],[2,"Workflow"]])check("stage."+name+".pin",same(canonicalPin(stage.required_stage_files[index]),canonicalPin(input.files[name].pin)));
 check("stage.peer_matches_guard",stage.exact_peer_contract.status==="PASS_HOSTED646137_BOUNDED_BLOB_PUBLICATION_REVIEW"&&stage.exact_peer_contract.failed===0&&same(stage.exact_peer_contract.write_policy,plan.write_policy));
 check("stage.template_exact",same(stage.template,canonicalPin(input.files.ActivationTemplate.pin)));
 check("old.read_only_scope_unchanged",oldPlan.io_policy.git_writes===0&&body("OriginalWorkflow").includes("contents: read")&&delta.old_read_only_contract_preserved===true);
 function uniqueSuffix(paths,suffix){const pieces=suffix.split("/");if(pieces.some(p=>!p||p==="."||p==="..")||/[\\:\0]/.test(suffix))throw Error("unsafe suffix");const found=paths.filter(p=>p===suffix||p.endsWith("/"+suffix));if(found.length!==1)throw Error("ambiguous or missing");return found[0];}
 function model(name,fn,throws){let ok=false;try{const value=fn();ok=throws===false?value===true:false;}catch(_){ok=throws===true;}models.push({name,ok});}
 model("component_suffix_accepts_wrapped_member",()=>uniqueSuffix(["wrapper/original/a/b.log"],"original/a/b.log")==="wrapper/original/a/b.log",false);
 model("component_suffix_rejects_missing",()=>uniqueSuffix(["wrapper/original/a/b.log"],"a/c.log"),true);
 model("component_suffix_rejects_ambiguous",()=>uniqueSuffix(["one/original/a/b.log","two/original/a/b.log"],"original/a/b.log"),true);
 model("component_suffix_rejects_partial_name",()=>uniqueSuffix(["wrapper/notoriginal/a/b.log"],"original/a/b.log"),true);
 model("component_suffix_rejects_parent",()=>uniqueSuffix(["original/a/b.log"],"../original/a/b.log"),true);
 const outcome=(attempts,verified)=>attempts===0?"NOT_STARTED":attempts===verified?"VERIFIED":"UNKNOWN_OR_UNCONFIRMED_NO_RETRY";
 model("no_post_failure_is_not_started",()=>outcome(0,0)==="NOT_STARTED",false);
 model("unconfirmed_post_is_unknown",()=>outcome(1,0)==="UNKNOWN_OR_UNCONFIRMED_NO_RETRY",false);
 model("completed_post_is_verified",()=>outcome(1,1)==="VERIFIED",false);
 const bounded=(roles,unique)=>roles===14&&unique>=1&&unique<=14&&unique+1<=15;
 model("fourteen_originals_plus_manifest_allowed",()=>bounded(14,14),false);
 model("identical_object_alias_reduces_write_count",()=>bounded(14,13),false);
 model("fifteenth_original_rejected",()=>!bounded(15,15),false);
 model("missing_original_role_rejected",()=>!bounded(13,13),false);
 check("new_pure_models",models.every(x=>x.ok));
 return {schema:"P196_ROOT972_HOSTED646137_BLOB_PUBLICATION_AUTHOR_RESULT_V1",status:checks.every(x=>x.ok)&&models.every(x=>x.ok)?"PASS_STATIC_SOURCE_AND_METADATA_ONLY":"AUTHOR_CHECK_FAILURE",checks:checks.length,failed:checks.filter(x=>!x.ok).length,comparisons:checks,failures:checks.filter(x=>!x.ok),new_pure_models:models,model_count:models.length,model_failures:models.filter(x=>!x.ok).length,python_executed:false,wrapper_acquisitions:0,original_artifact_or_log_acquisitions:0,git_post_execution:0,native_execution:0,ref_actions:0,qualification:"Pure V8 comparison and new small boundary models only. The Python controller, ZIP acquisition, raw original byte verification, HTTP POST and readback have not executed. The original 14 and 359 tests were not repeated."};
};
