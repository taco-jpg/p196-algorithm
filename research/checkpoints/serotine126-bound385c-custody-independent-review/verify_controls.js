export function verifyBoundRecovery(i,pin) {
  const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const d=i.delta,c=i.contract,s=i.controller;
  for(const [role,p] of Object.entries(c.roles)){
    const v=pin(i.roles[role]);check("role-pin-"+role,v.bytes===p.bytes&&v.sha256===p.sha256&&v.git_blob_sha1===p.git_blob);
    check("role-current-snapshot-"+role,p.commit==="1fc5392f1d6234b6337925632996b6601527838e");
    const e=i.directory.find(x=>x.path===p.path);check("final-directory-identity-"+role,!!e&&e.sha===p.git_blob&&e.size===p.bytes);
  }
  function apply(src,patches,reverse,label) {
    const ps=reverse?[...patches].reverse():patches;
    for(const p of ps){
      const from=reverse?p.after:p.before,to=reverse?p.before:p.after;
      const ok=src.slice(p.offset_utf16,p.offset_utf16+from.length)===from;
      check(label+"-"+p.id+"-"+(reverse?"inverse":"forward"),ok);
      if(!ok)throw Error("patch mismatch "+p.id);
      src=src.slice(0,p.offset_utf16)+to+src.slice(p.offset_utf16+from.length);
    }
    return src;
  }
  check("controller-fifteen-patches",d.controller.patches.length===15);
  check("controller-whole-forward",apply(i.baselineController,d.controller.patches,false,"controller")===s);
  check("controller-whole-inverse",apply(s,d.controller.patches,true,"controller")===i.baselineController);
  check("workflow-four-patches",d.workflow.patches.length===4);
  check("workflow-whole-forward",apply(i.baselineWorkflow,d.workflow.patches,false,"workflow")===i.workflow);
  check("workflow-whole-inverse",apply(i.workflow,d.workflow.patches,true,"workflow")===i.baselineWorkflow);
  check("hook-unchanged",i.hook===i.baselineHook&&d.hook.patch_count===0);
  check("request-whole-before",d.request.whole_before===i.baselineRequest);
  check("request-whole-after",d.request.whole_after===i.requestText);
  check("request-32-fields",d.request.field_changes.length===32);
  const clone=x=>JSON.parse(JSON.stringify(x));
  function fieldApply(v,reverse) {
    v=clone(v);const ps=reverse?[...d.request.field_changes].reverse():d.request.field_changes;
    for(const p of ps){
      const parts=p.path.slice(1).split("/").map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));
      let obj=v;for(const k of parts.slice(0,-1))obj=obj[k];const k=parts.at(-1);
      const from=reverse?"after":"before",to=reverse?"before":"after";
      check("request-"+(reverse?"inverse":"forward")+p.path,p[from+"_absent"]?!Object.hasOwn(obj,k):eq(obj[k],p[from]));
      if(p[to+"_absent"])delete obj[k];else obj[k]=clone(p[to]);
    }return v;
  }
  function stable(v){if(Array.isArray(v))return v.map(stable);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]));return v;}
  check("request-fields-whole-forward",eq(stable(fieldApply(JSON.parse(i.baselineRequest),false)),stable(JSON.parse(i.requestText))));
  check("request-fields-whole-inverse",eq(stable(fieldApply(JSON.parse(i.requestText),true)),stable(JSON.parse(i.baselineRequest))));
  function functions(src){
    const all=[...src.matchAll(/^( *)(class|def) (\w+)/gm)];
    const out={};let top=null;
    for(let j=0;j<all.length;j++){
      const m=all[j],indent=m[1].length,kind=m[2],name=m[3];
      if(indent===0)top={kind,name};
      if(kind!=="def")continue;
      if(indent>0&&top.kind!=="class")continue;
      const label=indent?top.name+"."+name:name;
      let end=src.length;
      for(let k=j+1;k<all.length;k++)if(all[k][1].length<=indent){end=all[k].index;break;}
      out[label]=src.slice(m.index,end);
    }return out;
  }
  const before=functions(i.baselineController),after=functions(s),names=Object.keys(after);
  check("29-callable-inventory",names.length===29&&eq(Object.keys(before),names));
  const changed=names.filter(n=>before[n]!==after[n]),unchanged=names.filter(n=>before[n]===after[n]);
  check("six-exact-changed-callables",eq(changed,["validate_request","Export.__init__","Export.preserve_archive","Export.preserve_controls","Export.publish_commit","self_test"]));
  check("23-protected-callables",unchanged.length===23);
  for(const n of unchanged)check("unchanged-callable-"+n,before[n]===after[n]);
  for(const n of names){
    const b=i.functionBindings.bindings.find(x=>x.name===n);
    const p=pin(before[n]),q=pin(after[n]);
    check("callable-documentary-pins-"+n,!!b&&b.before.bytes===p.bytes&&b.before.sha256===p.sha256&&b.before.git_blob===p.git_blob_sha1&&b.after.bytes===q.bytes&&b.after.sha256===q.sha256&&b.after.git_blob===q.git_blob_sha1);
  }
  check("publish-commit-only-run-label",before["Export.publish_commit"].replace("51839752268","51857840855")===after["Export.publish_commit"]);
  check("member-loop-unchanged",before["Export.preserve_members"]===after["Export.preserve_members"]);
  check("request-null-approval",i.request.status==="UNFROZEN"&&i.request.root_control_review===null&&i.request.root_control_review_evidence===null&&i.request.expected_activation_parent_sha===null);
  check("request-source-control-pins",i.request.controller_sha256===pin(s).sha256&&i.request.hook_sha256===pin(i.hook).sha256&&i.request.workflow_sha256===pin(i.workflow).sha256);
  const original=JSON.parse(/ORIGINAL = (\{[\s\S]*?\n\})/.exec(s)[1]);
  const provenance=JSON.parse(/STORAGE_PROVENANCE=(\{[\s\S]*?\n\})/.exec(s)[1]);
  check("original-fixed-identity",eq(original,i.request.original)&&eq(original,i.observations.original)&&eq(original,i.storage.original)&&eq(original,i.intake.original));
  check("fixed-first-acquisition-0-1-1",eq(i.request.original_artifact_acquisitions,{prior:0,current:1,total:1})&&provenance.prior_acquisitions_of_this_artifact===0&&provenance.authorized_current_acquisitions===1&&provenance.authorized_total_acquisitions===1);
  check("exact-provenance-equality",eq(provenance,i.request.storage_provenance)&&eq(provenance,i.storage.storage_provenance));
  check("fixed-expected-module",eq(i.expected,i.observations.expected)&&eq(i.expected,i.intake.expected)&&i.expected.target_index===1&&i.expected.endpoints.length===2);
  check("failed-cohort-not-whole-acceptance",original.conclusion==="failure"&&i.observations.original_cohort_conclusion==="failure"&&i.observations.original_cohort_native_acceptance===false);
  check("one-accepted-module-observation",i.observations.selected_accepted_module_observation.module===i.expected.module&&i.observations.completed_stage_json_observations.length===3);
  check("accepted-object-observation",eq(i.intake.object_expected,{bytes:1640208,sha256:"baa931c10fa75bb971ee7af150b36cc6177c202d7025eeac37d76fdf225e4c71"})&&eq(i.intake.object_expected,i.observations.selected_accepted_module_observation.object));
  for(const x of i.observations.completed_stage_json_observations){
    check("original-observed-pass-"+x.name,x.status==="PASS"&&x.module===i.expected.module&&x.returncode===0&&!x.timed_out&&!x.interrupted);
    check("original-observed-source-stability-"+x.name,eq(x.source_hashes_before,x.source_hashes_after)&&x.source_hashes_after[i.expected.module]===i.expected.source.sha256);
    check("original-observed-object-"+x.name,eq(x.object_hashes_after[i.expected.module],i.intake.object_expected));
    check("original-context-consistency-"+x.name,x.dependency_context_sha256===i.intake.original_context.dependency_context_sha256&&eq(x.direct_dependency_bindings,i.intake.original_context.direct_object_bindings));
    check("original-log-pin-consistency-"+x.name,x.log_sha256===i.intake.stage_log_sha256[x.name]);
  }
  check("two-unaccepted-modules",i.observations.unaccepted_modules_observed.length===2&&i.observations.unaccepted_modules_observed[0].status==="FAILED_COMPILE_NO_OBJECT"&&i.observations.unaccepted_modules_observed[1].status==="NOT_ATTEMPTED_AFTER_PRIOR_FAILURE");
  check("failed-original-forward-observation",i.observations.failed_forward_stage_json_observation.status==="FAILED"&&i.observations.failed_forward_stage_json_observation.returncode===1&&Object.entries(i.observations.failed_forward_stage_json_observation.object_hashes_after).filter(([k,v])=>v!==null).length===1);
  check("nine-original-context-only",i.observations.original_context_modules.length===9&&eq(i.observations.original_context_modules,i.intake.original_context.modules)&&i.observations.old_builds===0&&i.observations.old_replays===0);
  check("trace-key-remain-null",i.observations.selected_accepted_module_observation.trace===null&&i.observations.selected_accepted_module_observation.canonical_replay_key===null);
  check("two-full-types-preserved",eq(i.intake.full_public_types,i.intake.full_expanded_types)&&eq(i.intake.full_public_types,i.observations.full_public_types)&&Object.keys(i.intake.full_public_types).length===2);
  const rec=i.observations.original_record,entry=i.originalDirectory.find(x=>x.path===rec.path);
  check("original-record-directory-pin",!!entry&&entry.sha===rec.git_blob&&entry.size===rec.bytes);
  const artifact=i.observations.original_artifact_metadata_observations.artifacts.find(x=>x.id===original.artifact_id);
  check("fixed-original-artifact-observation",artifact.size_in_bytes===original.artifact_bytes&&artifact.digest==="sha256:"+original.artifact_sha256&&artifact.workflow_run.id===original.run_id&&artifact.workflow_run.head_sha===original.head_sha);
  const caps={archive_bytes:64*1024**2,member_bytes:64*1024**2,total_expanded_bytes:256*1024**2,zip_members:263,carrier_files:300,api_response_bytes:16*1024**2,chunk_bytes:2*1024**2,copier_wall_seconds:1200,workflow_minutes:30};
  check("fixed-caps-contracts",eq(caps,i.storage.caps)&&eq(caps,i.intake.bounds)&&eq(caps,d.limits.after));
  for(const line of ["MAX_ARCHIVE=64*1024**2","MAX_MEMBER=64*1024**2","MAX_TOTAL=256*1024**2","MAX_MEMBERS=263","MAX_FILES=300","MAX_API=16*1024**2","CHUNK=2*1024**2","BUDGET=1200"])check("cap-code-"+line,s.includes(line+"\n"));
  check("workflow-timeout30",i.workflow.includes("timeout-minutes: 30"));
  check("27-chunk-layout",Math.ceil(original.artifact_bytes/caps.chunk_bytes)===27&&26*caps.chunk_bytes===54525952&&original.artifact_bytes-26*caps.chunk_bytes===248070);
  check("complete-300-path-bound",263+27+1+2+4+1+2===300&&d.carrier_count.bundled_maximum===300);
  check("uploader-count-not-zip-count",i.observations.observed_uploader_file_count===263&&i.observations.actual_zip_member_count===null&&i.observations.actual_manifest_pin_count===null);
  check("whole-zip-absent-not-stored",i.intake.storage.whole_zip_path===null&&i.intake.storage.whole_zip_git_blob===null&&i.intake.storage.whole_blob_status==="ABSENT"&&s.includes('need("original-artifact.zip" not in self.entries,"WHOLE_ZIP_STORAGE_FORBIDDEN")'));
  check("whole-git-computed-only",s.includes('"computed_original_zip_git_blob_status":"COMPUTED_ONLY"')&&s.includes("computed_whole=git_blob(raw)")&&!/self\.blob\("original-artifact\.zip"/.test(s));
  check("four-control-bundle-count",s.includes('need(len(controls)==4,"CONTROL_BUNDLE_CARDINALITY")'));
  check("four-control-bundle-original-bytes",s.includes('raw=(ROOT/path).read_bytes()\n            controls[path]={"bytes":len(raw),"sha256":sha(raw),"git_blob":git_blob(raw),\n                "encoding":"base64","content":base64.b64encode(raw).decode("ascii")}'));
  check("bundle-fixed-control-paths",s.includes('for path in (REQUEST_PATH,PACKET+"/archive_original.py",PACKET+"/expected_head_hook.py",TEMPLATE):'));
  check("bundle-stored-single-file",s.includes('self.blob("transport/CONTROL_BUNDLE.json",json_bytes({\n            "schema":"p196-bound385c-exact-transport-controls-v1","files":controls})'));
  check("no-original-members-bundled",i.storage.control_provenance.original_artifact_members_bundled===0&&before["Export.preserve_members"]===after["Export.preserve_members"]);
  check("all-original-member-guards",['"ZIP_MEMBER_CRC_MISMATCH"','"ORIGINAL_MANIFEST_MEMBER_SET_MISMATCH"','"ORIGINAL_MANIFEST_MEMBER_PIN_MISMATCH"','"ORIGINAL_RUN_IDENTITY_RUN_MISMATCH"'].every(x=>after["Export.preserve_members"].includes(x)));
  check("frozen-single-child-activation",after["Export.preflight"].includes('=={REQUEST_PATH,WORKFLOW} and len(files)==2')&&after["Export.preflight"].includes('==[self.request["expected_activation_parent_sha"]]'));
  check("root-review-marker-required",after.validate_request.includes('value.get("root_control_review")=="PASS"'));
  check("no-root-review-schema-invention",!s.includes("CONTROL_SOURCE_PASS")&&!s.includes("p196-r95-independent-fixed-custody-control-review"));
  check("single-download-attempt",after["Export.download_once"].includes('["artifact_download_attempts"]==0')&&after["Export.download_once"].includes('["artifact_download_attempts"]=1'));
  check("no-native-or-validator-execution",!/\b(?:lean|lake|lean4checker|canonical_verifier)\b/.test(s.replace(/^"""[\s\S]*?"""/m,"")));
  check("guarded-nonforce-publication",after["Export.publish_ref"]===before["Export.publish_ref"]&&i.hook===i.baselineHook);
  check("complete-tree-and-diff-required",after["Export.publish_commit"].includes('actual.get("truncated") is False')&&after["Export.publish_commit"].includes("len(changed)==len(expected)")&&after["Export.publish_commit"].includes("returned==self.transport_receipt"));
  check("failure-raw-zip-retained",i.workflow.includes("/original.zip")&&i.workflow.includes("steps.export.outputs.carrier_commit_sha == ''"));
  check("future-byte-bindings-null",Object.values(i.intake.pending_bindings).every(x=>x===null)&&i.storage.actual_carrier===null&&i.storage.actual_intake===null);
  check("current-no-acquisition",c.archive_acquired===false&&c.intake_invoked===false&&c.new_proof_calls===0);
  check("reviewer-native-scope-empty",i.intake.invocation_boundary.native_calls===0&&i.intake.invocation_boundary.original_intake_core_invocations===0);
  return {checks,failed:checks.filter(x=>!x.pass),counts:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},function_inventory:names.map(n=>({name:n,unchanged:before[n]===after[n],before:pin(before[n]),after:pin(after[n])})),changed_callables:changed};
}
