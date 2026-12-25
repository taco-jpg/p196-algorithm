function checkFinite3Transport(x,U){
 const checks=[],ok=(name,v)=>{checks.push({name,passed:!!v});if(!v)throw Error(name);};
 function patch(s,ps,rev){for(const p of rev?[...ps].reverse():ps){const a=rev?p.new:p.old,b=rev?p.old:p.new;ok((rev?"inverse ":"forward ")+p.label,s.slice(p.sequential_offset,p.sequential_offset+a.length)===a);s=s.slice(0,p.sequential_offset)+b+s.slice(p.sequential_offset+a.length);}return s;}
 function spans(s,re){const m=[...s.matchAll(re)];return Object.fromEntries(m.map((v,i)=>[v[1],s.slice(v.index,i+1<m.length?m[i+1].index:s.length)]));}
 const b=x.base,n=x.built.source;
 ok("five exact case substitutions",x.built.patches.length===5);
 ok("controller complete forward",patch(b,x.built.patches,false)===n);
 ok("controller complete inverse",patch(n,x.built.patches,true)===b);
 ok("four workflow substitutions",x.built.workflowPatches.length===4);
 ok("workflow complete forward",patch(x.baseWorkflow,x.built.workflowPatches,false)===x.built.workflow);
 ok("workflow complete inverse",patch(x.built.workflow,x.built.workflowPatches,true)===x.baseWorkflow);
 ok("hook entire bytes unchanged",x.baseHook===x.built.hook);
 const bs=spans(b,/^(?:def|class) (\w+)/gm),ns=spans(n,/^(?:def|class) (\w+)/gm);
 ok("same top-level declarations",JSON.stringify(Object.keys(bs))===JSON.stringify(Object.keys(ns)));
 for(const k in bs)if(k!=="Export")ok("unchanged top-level "+k,bs[k]===ns[k]);
 const bm=spans(bs.Export,/^    def (\w+)/gm),nm=spans(ns.Export,/^    def (\w+)/gm);
 ok("same export methods",JSON.stringify(Object.keys(bm))===JSON.stringify(Object.keys(nm)));
 for(const k in bm)if(!["publish_commit","original_metadata"].includes(k))ok("unchanged Export."+k,bm[k]===nm[k]);
 ok("publish_commit only descriptive run label",bm.publish_commit.replace("Archive unchanged original run 51812133932 evidence bytes; no proof execution","Archive unchanged original run 51818970694 evidence bytes; no proof execution")===nm.publish_commit);
 ok("original_metadata only fixed success job literal",bm.original_metadata.replace('and job.get("conclusion")=="failure","ORIGINAL_JOB_STATUS")','and job.get("conclusion")=="success","ORIGINAL_JOB_STATUS")')===nm.original_metadata);
 for(const line of ["MAX_ARCHIVE=64*1024**2","MAX_MEMBER=64*1024**2","MAX_TOTAL=256*1024**2","MAX_MEMBERS=240","MAX_FILES=280","MAX_API=16*1024**2","CHUNK=2*1024**2","BUDGET=1200"])ok("fixed cap "+line,b.includes(line)&&n.includes(line));
 const r=x.built.request,o=x.original,c=x.cfg;
 ok("unfrozen no root or parent",r.status==="UNFROZEN"&&r.root_control_review===null&&r.expected_activation_parent_sha===null);
 ok("first acquisition only",r.artifact_download_attempts===1&&r.proof_native_commands===0);
 ok("fixed finite3 original identities",JSON.stringify(r.original)===JSON.stringify(c.original));
 ok("actual saved native run head job",o.run.id===c.original.run_id&&o.run.job_id===c.original.job_id&&o.run.head===c.original.head_sha);
 ok("whole original job completed successfully",o.run.jobs.jobs.length===1&&o.run.jobs.jobs[0].status==="completed"&&o.run.jobs.jobs[0].conclusion==="success"&&r.original.conclusion==="success");
 ok("exact three accepted modules",o.accepted_modules.length===3);
 const names=["OuterElevenNineFifthTupleSurvivor34","OuterElevenNineFifthTupleSurvivor26","OuterElevenNineFifthTupleSurvivor19"];
 const endpoints=["candidate111_filter34","candidate34_filter26","candidate26_filter19"];
 const objectPins=[
 [377648,"a85b5a462a8622148a5da163365a5b517d4b32e5685bea64096844e880f300e5"],
 [161792,"0f3e4b6c85e7b88660f334bddfbaff413383a10c42e4369878cd2856f4c2a694"],
 [128896,"7305edd171bee441bf8d180a146563903c2dabecfa3654ee3587010fdf6e55b7"]
 ];
 for(let i=0;i<3;i++){
  const a=o.accepted_modules[i],mod="P196.Actual196NongrowthAdjacency."+names[i],end=mod+"."+endpoints[i],idx=String(i+1).padStart(2,"0");
  ok("module "+idx+" exact original identity",a.status==="STANDALONE_ACCEPTED_MODULE"&&a.module===mod&&a.source_commit===c.original.head_sha&&a.original_source_packet_commit==="460c4ed205ca15b3289bafe5d76379f89a6e53b1");
  ok("module "+idx+" exact single endpoint",a.endpoints.length===1&&a.endpoints[0]===end&&a.explicit_imported_types===1);
  ok("module "+idx+" three original PASS stages",a.stage_receipts.length===3&&a.stage_receipts.every(v=>v.status==="PASS"&&/^[0-9a-f]{64}$/.test(v.sha256))&&a.stage_receipts.map(v=>v.name).join(",")===idx+"-compile,"+idx+"-replay,"+idx+"-audit");
  ok("module "+idx+" object observed pin",a.object.bytes===objectPins[i][0]&&a.object.sha256===objectPins[i][1]);
  ok("module "+idx+" genuine null trace key",a.trace===null&&a.canonical_replay_key===null);
  ok("module "+idx+" propext only",JSON.stringify(a.observed_axioms[end])===JSON.stringify(["propext"]));
  ok("module "+idx+" no old proof credit",a.old_module_builds===0&&a.old_module_replays===0&&a.old_mathematical_credit===0);
 }
 const artifact=o.artifacts.artifacts.find(a=>a.id===c.original.artifact_id);
 ok("exact observed selected artifact",artifact&&artifact.name===c.artifact_name&&artifact.size_in_bytes===c.original.artifact_bytes&&artifact.digest==="sha256:"+c.original.artifact_sha256&&artifact.workflow_run.head_sha===c.original.head_sha);
 ok("168 uploader files observed",x.uploadExcerpt.includes("there will be 168 files uploaded")&&x.uploadExcerpt.includes("Artifact ID 17861558464"));
 ok("observed uploader count fits unchanged cap",168<240);
 ok("archive fits unchanged cap",c.original.artifact_bytes<64*1024**2);
 ok("saved root record exact pin",x.originalPin.git_blob==="8e83e118453b01ef3ebed6fb4670c6cbcd2c8ca5"&&x.originalPin.sha256==="26f7e0e0585bafbd5a4bf3014d36f462e7f0471dbc618a8f261780b956197d9c");
 ok("actual metadata checkpoint nonnull",r.original.metadata_checkpoint==="9b6beb5de08147eef5ac530e535cfaea6b0dc5d4");
 ok("artifact custody explicitly unacquired",o.artifact_body_acquisitions===0&&o.followup_proof_builds===0&&o.followup_proof_replays===0);
 ok("request exact control pins",r.controller_sha256===x.built.pins.source.sha256&&r.workflow_sha256===x.built.pins.workflow.sha256&&r.hook_sha256===x.built.pins.hook.sha256);
 ok("retained fixed archival rail",r.branch==="research/serotine95-head74-partial-custody-20261224"&&r.workflow===".github/workflows/research-serotine95-head74-partial-archive.yml");
 return{schema:"p196-finite3-original-transport-author-checks-v1",status:"STATIC_PREPARATION_PASS_CUSTODY_PENDING",checks_passed:checks.length,checks_failed:0,checks,controller_changes:5,workflow_changes:4,hook_changes:0,top_level_spans:Object.keys(bs).length,unchanged_top_level_spans:Object.keys(bs).length-1,export_methods:Object.keys(bm).length,unchanged_export_methods:Object.keys(bm).length-2,native_calls:0,python_selftest_executed:false,original_payload_acquisitions:0,new_terminal_log_acquisitions:0,original_receipt_validation_invocations:0,actual_zip_directory_seen:false,all_original_acceptance_observations_from_saved_root_record:true};
}
