function checkScalarTransport(x,U) {
 const checks=[],ok=(name,v)=>{checks.push({name,passed:!!v});if(!v)throw Error(name);};
 function patch(s,ps,rev){for(const p of rev?[...ps].reverse():ps){const a=rev?p.new:p.old,b=rev?p.old:p.new;ok((rev?"inverse ":"forward ")+p.label,s.slice(p.sequential_offset,p.sequential_offset+a.length)===a);s=s.slice(0,p.sequential_offset)+b+s.slice(p.sequential_offset+a.length);}return s;}
 function spans(s,re){const m=[...s.matchAll(re)];return Object.fromEntries(m.map((v,i)=>[v[1],s.slice(v.index,i+1<m.length?m[i+1].index:s.length)]));}
 const b=x.base,n=x.built.source;
 ok("four case substitutions",x.built.patches.length===4);
 ok("controller complete forward",patch(b,x.built.patches,false)===n);ok("controller complete inverse",patch(n,x.built.patches,true)===b);
 ok("workflow complete forward",patch(x.baseWorkflow,x.built.workflowPatches,false)===x.built.workflow);ok("workflow complete inverse",patch(x.built.workflow,x.built.workflowPatches,true)===x.baseWorkflow);
 ok("hook entire bytes unchanged",x.baseHook===x.built.hook);
 const bs=spans(b,/^(?:def|class) (\w+)/gm),ns=spans(n,/^(?:def|class) (\w+)/gm);
 ok("same top-level declarations",JSON.stringify(Object.keys(bs))===JSON.stringify(Object.keys(ns)));
 for(const k in bs)if(k!=="Export")ok("unchanged top-level "+k,bs[k]===ns[k]);
 const bm=spans(bs.Export,/^    def (\w+)/gm),nm=spans(ns.Export,/^    def (\w+)/gm);
 ok("same export methods",JSON.stringify(Object.keys(bm))===JSON.stringify(Object.keys(nm)));
 for(const k in bm)if(k!=="publish_commit")ok("unchanged Export."+k,bm[k]===nm[k]);
 ok("publish_commit only descriptive run label",bm.publish_commit.replace("Archive unchanged original run 51812133932 evidence bytes; no proof execution","Archive unchanged original run 51816130362 evidence bytes; no proof execution")===nm.publish_commit);
 for(const line of ["MAX_ARCHIVE=64*1024**2","MAX_MEMBER=64*1024**2","MAX_TOTAL=256*1024**2","MAX_MEMBERS=240","MAX_FILES=280","MAX_API=16*1024**2","CHUNK=2*1024**2","BUDGET=1200"])ok("fixed cap "+line,b.includes(line)&&n.includes(line));
 const r=x.built.request,o=x.original,c=x.cfg;
 ok("unfrozen no root or parent",r.status==="UNFROZEN"&&r.root_control_review===null&&r.expected_activation_parent_sha===null);
 ok("first acquisition only",r.artifact_download_attempts===1&&r.proof_native_commands===0);
 ok("fixed scalar original identities",r.original.run_id===c.native_run&&r.original.job_id===c.native_job&&r.original.head_sha===c.native_head&&r.original.artifact_id===c.artifact_id&&r.original.artifact_bytes===c.artifact_bytes&&r.original.artifact_sha256===c.artifact_sha256);
 ok("failed whole native cohort retained",r.original.conclusion==="failure"&&o.overall_conclusion==="failure");
 ok("exact one accepted scalar",o.accepted_modules.length===1&&o.accepted_modules[0].module===c.source_module);
 const a=o.accepted_modules[0];ok("accepted scalar object",a.object.bytes===c.object_bytes&&a.object.sha256===c.object_sha256);
 ok("scalar original three PASS stages",a.stage_receipts.length===3&&a.stage_receipts.every(v=>v.status==="PASS")&&a.stage_receipts.map(v=>v.name).join(",")==="01-compile,01-replay,01-audit");
 ok("scalar genuine null trace and key",a.trace===null&&a.canonical_replay_key===null);
 ok("finite34 failed without object",o.failed_stage==="02-compile"&&o.failed_target_object===null&&o.failed_target_acceptance===false);
 ok("finite34 later stages unattempted",o.unattempted_actions.length===2&&o.unattempted_actions.every(v=>v.startsWith("finite34 ")));
 ok("142 uploader files observed",x.uploadExcerpt.includes("there will be 142 files uploaded")&&x.uploadExcerpt.includes("Artifact ID 17861010139"));
 ok("reported count fits unchanged cap",142<240);
 ok("archive fits unchanged cap",c.artifact_bytes<64*1024**2);
 ok("no duplicated live original-log acquisition",x.originalPin.git_blob==="19a4b6f549845cf47fc3f2b919f647e8dd334c55");
 ok("request controller/workflow/hook pins",r.controller_sha256===x.built.pins.source.sha256&&r.workflow_sha256===x.built.pins.workflow.sha256&&r.hook_sha256===x.built.pins.hook.sha256);
 return{schema:"p196-scalar-original-transport-author-checks-v1",status:"STATIC_PREPARATION_PASS_CUSTODY_PENDING",checks_passed:checks.length,checks_failed:0,checks,controller_changes:4,workflow_changes:4,hook_changes:0,top_level_spans:Object.keys(bs).length,unchanged_top_level_spans:Object.keys(bs).length-1,export_methods:Object.keys(bm).length,unchanged_export_methods:Object.keys(bm).length-1,native_calls:0,python_selftest_executed:false,original_payload_acquisitions:0,new_terminal_log_acquisitions:0,original_receipt_validation_invocations:0,actual_zip_directory_seen:false};
}
