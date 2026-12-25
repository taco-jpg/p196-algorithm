function verifyLower3Custody(input,b,pin){
 const checks=[],check=(name,value,detail)=>checks.push({name,pass:!!value,...(detail===undefined?{}:{detail})}),eq=(a,z)=>JSON.stringify(a)===JSON.stringify(z);
 function patch(a,z,ps){let v=a;for(const p of ps){if(v.slice(p.offset,p.offset+p.old.length)!==p.old)return false;v=v.slice(0,p.offset)+p.new+v.slice(p.offset+p.old.length);}if(v!==z)return false;for(const p of [...ps].reverse()){if(v.slice(p.offset,p.offset+p.new.length)!==p.new)return false;v=v.slice(0,p.offset)+p.old+v.slice(p.offset+p.new.length);}return v===a;}
 function funcs(s){const lines=s.split("\n"),out=[];for(let n=0;n<lines.length;n++){const m=/^([ \t]*)def (\w+)\(/.exec(lines[n]);if(!m)continue;let e=n+1;while(e<lines.length&&(!lines[e].trim()||lines[e].search(/\S/)>m[1].length))e++;out.push({name:m[2],indent:m[1].length,body:lines.slice(n,e).join("\n").trimEnd()+"\n"});}return out;}
 check("controller four full forward/inverse substitutions",b.controllerPatches.length===4&&patch(input.controller,b.controller,b.controllerPatches));
 check("workflow four full forward/inverse substitutions",b.workflowPatches.length===4&&patch(input.workflow,b.workflow,b.workflowPatches));
 check("hook whole body unchanged",b.hook===input.hook);
 const old=funcs(input.controller),now=funcs(b.controller),functions=[];
 check("same complete callable inventory",eq(old.map(f=>[f.name,f.indent]),now.map(f=>[f.name,f.indent])));
 for(let n=0;n<old.length;n++){const a=old[n],z=now[n],expected=a.name==="publish_commit"?a.body.replace("Archive unchanged original run 51827009939 evidence bytes; no proof execution","Archive unchanged original run 51834876942 evidence bytes; no proof execution"):a.body;
  check("callable preserved "+a.indent+":"+a.name,z.body===expected);functions.push({name:a.name,indent:a.indent,old:pin(a.body),new:pin(z.body),change:a.name==="publish_commit"?"Original run label only":"none"});}
 const caps=["MAX_ARCHIVE=64*1024**2","MAX_MEMBER=64*1024**2","MAX_TOTAL=256*1024**2","MAX_MEMBERS=240","MAX_FILES=280","MAX_API=16*1024**2","CHUNK=2*1024**2","BUDGET=1200"];
 check("all eight resource constants unchanged",caps.every(x=>input.controller.includes(x)&&b.controller.includes(x)));
 check("same fixed archival branch",b.request.branch===input.rail&&b.controller.includes('BRANCH = "'+input.rail+'"')&&b.hook.includes('REF = "refs/heads/'+input.rail+'"'));
 check("same active workflow basename",b.request.workflow===".github/workflows/research-serotine95-head74-partial-archive.yml");
 check("request original is exact case constant",eq(b.request.original,b.original)&&eq(JSON.parse(b.controller.slice(b.controller.indexOf("ORIGINAL = ")+11,b.controller.indexOf("\nMAX_ARCHIVE="))),b.original));
 check("unfrozen root and activation null",b.request.status==="UNFROZEN"&&b.request.root_control_review===null&&b.request.expected_activation_parent_sha===null);
 check("complete controller hook workflow request pins",b.request.controller_sha256===pin(b.controller).sha256&&b.request.hook_sha256===pin(b.hook).sha256&&b.request.workflow_sha256===pin(b.workflow).sha256);
 check("one first-acquisition attempt and zero proof scope",b.request.artifact_download_attempts===1&&b.request.proof_native_commands===0&&b.request.publish_mode==="expected-head-nonforce-single-ref");
 const v=input.originalRecord,a=b.bindings.original_selected_artifact;
 check("saved original run job attempt head exact",v.run_id===51834876942&&v.job_id===160251939869&&v.attempt===1&&v.activation===b.original.head_sha);
 check("saved exact original artifact",a.id===17867642852&&a.size_in_bytes===8443049&&a.digest==="sha256:"+b.original.artifact_sha256&&a.workflow_run.id===b.original.run_id&&a.workflow_run.head_sha===b.original.head_sha);
 check("saved native scope 3 modules 4 endpoints 9 stages 7 original imports",v.scope.new_module_count===3&&v.scope.new_endpoint_count===4&&v.scope.new_native_stages===9&&v.scope.old_module_count===7);
 check("selected source audit identities match saved scope",b.selected.every((s,n)=>s.source.origin_commit===v.scope.targets[n].source_origin_commit&&s.source.sha256===v.scope.targets[n].source_sha256&&s.audit.sha256===v.scope.targets[n].audit_sha256));
 check("actual source snapshot exact",b.selected.every(s=>s.source.native_snapshot===v.source_packet&&s.audit.native_snapshot===v.source_packet));
 check("original accepted observations copied with exact identity",b.selected.every(s=>s.original_accepted_observation.source_commit===b.original.head_sha&&s.original_accepted_observation.original_source_packet_commit===v.source_packet&&s.original_accepted_observation.source_sha256===s.source.sha256));
 check("all nine saved stage observations copied",b.selected.every(s=>s.original_stage_observations.length===3&&s.original_stage_observations.every(x=>x.status==="PASS"&&x.module===s.module)));
 check("all four full reviewed types retained",b.selected.reduce((n,s)=>n+s.endpoints.length,0)===4&&b.selected.every(s=>s.endpoints.every(e=>typeof s.full_public_types[e]==="string"&&s.full_public_types[e]===input.types[e])));
 check("original trace and replay keys remain null",b.selected.every(s=>s.original_accepted_observation.trace===null&&s.original_accepted_observation.canonical_replay_key===null));
 const [lower,weak,finite]=b.selected;
 check("weak exact same-run Lower import",eq(weak.imports,[lower.module]));
 check("weak exact original Lower object in all stages",weak.original_stage_observations.every(s=>eq(s.direct_dependency_bindings,{[lower.module]:lower.original_accepted_observation.object})));
 check("finite4 exact Std import",eq(finite.imports,["Std"]));
 check("finite4 exact original runtime Std object",finite.original_stage_observations.every(s=>eq(s.direct_dependency_bindings,{Std:{bytes:17800,sha256:"7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1"}})));
 check("object Git and CRC still unknown",b.selected.every(s=>s.object.git_blob===null&&s.object.crc32===null));
 check("actual carrier receipt and descriptors still null",b.contract.actual_carrier===null&&b.contract.actual_intake_report===null&&b.contract.actual_reusable_descriptors===null&&b.contract.actual_original_receipt_files===null&&b.contract.archive.git_blob===null);
 check("uploader observation not actual ZIP directory claim",b.bindings.observed_uploader_file_count===168&&b.bindings.actual_zip_directory_count===null&&b.bindings.actual_total_uncompressed_bytes===null);
 check("reported archive members and objects fit unchanged caps",b.original.artifact_bytes<=64*1024**2&&input.uploaderCount<=240&&b.selected.every(s=>s.object.bytes<2097152));
 check("exact five consecutive original archive chunk contract",b.contract.archive.expected_chunk_count===5&&b.contract.archive.expected_last_chunk_bytes===54441&&4*2097152+54441===8443049);
 check("intake scope exactly 3/4/9",b.contract.target_count===3&&b.contract.endpoint_count===4&&b.contract.stage_count===9);
 check("all required original member paths unique",new Set(b.contract.required_original_members).size===b.contract.required_original_members.length);
 check("current old native collector original-head pin",b.bindings.original_collector.commit===b.original.head_sha);
 check("case has no prior payload or validator invocation",b.bindings.artifact_payload_acquisitions===0&&b.bindings.intake_validator_invocations===0&&b.contract.intake_invocations_here===0&&b.contract.artifact_payload_reads_here===0);
 return{schema:"p196-original-lower3-custody-static-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,functions,
  execution_scope:"V8 static text and observation-binding checks only. No Python self-test, copier execution, artifact payload, original intake validator or native proof was invoked.",
  acceptance_scope:"Saved original JSON observations are not fabricated original receipt-file bytes.",new_mathematical_credit:0};
}
