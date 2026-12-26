function verifyArchiveSuccessor(input,U){
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const bytes=U.utf8encode,sha=s=>U.sha256(bytes(s)),canon=v=>JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x);
 const leaves=new Map(input.directory.map(x=>[x.path,x]));
 const binding=(tag,file,pin,current)=>{ck(tag+"_bytes",bytes(file.content).length===pin.bytes);ck(tag+"_sha256",sha(file.content)===pin.sha256);ck(tag+"_git_blob",file.sha===pin.git_blob);if(current){const x=leaves.get(pin.path);ck(tag+"_actual_tree_leaf",x?.sha===pin.git_blob&&x?.size===pin.bytes);}};
 for(const t of input.delta.text_deltas){
  const old=input.baseline[t.role],cur=input.current[t.role];binding(t.role+"_baseline",old,t.baseline,false);binding(t.role+"_current",cur,t.current,true);
  let f=old.content;for(const [i,p] of t.ordered_replacements.entries()){ck(t.role+"_forward_occurrence_"+i,f.split(p.before).length-1===p.occurrences);f=f.split(p.before).join(p.after);}ck(t.role+"_full_forward_exact",f===cur.content);
  let r=cur.content;for(const [i,p] of [...t.ordered_replacements].reverse().entries()){ck(t.role+"_inverse_occurrence_"+i,r.split(p.after).length-1===p.occurrences);r=r.split(p.after).join(p.before);}ck(t.role+"_full_inverse_exact",r===old.content);
 }
 ck("exact_replacement_counts",canon(input.delta.text_deltas.map(x=>[x.role,x.ordered_replacements.length]))===canon([["controller",14],["hook",1],["workflow",5]]));
 for(const f of input.delta.metadata_frames){const role=f.name==="REQUEST.json"?"request":"storage";binding(role+"_baseline",input.baseline[role],f.baseline,false);binding(role+"_current",input.current[role],f.current,true);ck(role+"_exact_before_frame",input.baseline[role].content===f.before_text);ck(role+"_exact_after_frame",input.current[role].content===f.after_text);}
 const regions=text=>{
  const lines=text.split("\n"),starts=[];
  for(let i=0;i<lines.length;i++){const m=/^( *)(def|class) ([A-Za-z_]\w*)\b/.exec(lines[i]);if(!m)continue;let end=i+1;while(end<lines.length){const l=lines[end];if(l.trim()&&!/^\s*#/.test(l)&&/^ */.exec(l)[0].length<=m[1].length)break;end++;}starts.push({i,end,indent:m[1].length,kind:m[2],name:m[3]});}
  const out={};for(const s of starts.filter(x=>x.kind==="def")){const parents=starts.filter(p=>p.i<s.i&&p.end>s.i&&p.indent<s.indent);out[[...parents.map(p=>p.name),s.name].join(".")]=lines.slice(s.i,s.end).join("\n");}return out;
 };
 const before=regions(input.baseline.controller.content),after=regions(input.current.controller.content),changed=Object.keys(after).filter(k=>before[k]!==after[k]);
 ck("thirty_two_complete_callables",Object.keys(before).length===32&&Object.keys(after).length===32);
 ck("exact_literal_only_changed_regions",canon(changed)===canon(["validate_request","Export.__init__","Export.original_metadata","Export.preserve_archive","Export.preserve_controls","Export.publish_commit","self_test"]),changed);
 for(const n of Object.keys(after).filter(k=>!changed.includes(k)))ck("unchanged_"+n,after[n]===before[n]);
 const oldCaps=JSON.parse(input.baseline.storage.content).caps;
 ck("all_resource_caps_unchanged",canon(oldCaps)===canon(input.storage.caps));
 const caps=text=>[...text.matchAll(/^(MAX_[A-Z_]+|CHUNK|BUDGET)=([^\n]+)$/gm)].map(m=>[m[1],m[2]]);
 ck("executable_cap_literals_unchanged",canon(caps(input.baseline.controller.content))===canon(caps(input.current.controller.content)));
 const req=input.request,orig=req.original,ar=input.accepted,art=input.original_artifacts.find(x=>x.id===17895121699);
 ck("request_unfrozen",req.status==="UNFROZEN"&&req.root_control_review===null&&req.expected_activation_parent_sha===null&&req.root_control_review_evidence===null);
 ck("single_archive_branch",req.branch==="research/serotine95-outer-one-archive-20261224"&&input.current.hook.content.includes("REF = \"refs/heads/"+req.branch+"\"")&&input.current.workflow.content.includes("      - "+req.branch));
 ck("one_zip_no_proof_execution",req.proof_native_commands===0&&req.artifact_download_attempts===1&&canon(req.original_artifact_acquisitions)===canon({prior:0,current:1,total:1}));
 ck("original_run_job_head",orig.run_id===ar.identity.run_id&&orig.job_id===ar.identity.job_id&&orig.head_sha===ar.identity.head&&orig.run_attempt===1&&orig.conclusion==="success");
 ck("original_artifact_authentic_metadata",art&&orig.artifact_id===art.id&&orig.artifact_bytes===art.size_in_bytes&&"sha256:"+orig.artifact_sha256===art.digest);
 ck("original_controller_constant",canon(JSON.parse(/ORIGINAL = (\{[\s\S]*?\n\})\n/.exec(input.current.controller.content)[1]))===canon(orig));
 ck("whole_original_acceptance_pin",canon(input.bindings.acceptance_report)===canon(input.acceptance_pin));
 ck("original_two_full_six",input.bindings.accepted_modules.length===2&&ar.accepted_endpoint_count===6&&ar.full_cohort_native_acceptance===true);
 for(const [i,m] of input.bindings.accepted_modules.entries()){
  const a=ar.accepted[i];ck("module_"+i+"_whole_original_receipt",canon(m.original_accepted_receipt)===canon(a));ck("module_"+i+"_actual_object",canon(m.object)===canon(a.object));ck("module_"+i+"_actual_source",m.source.bytes===a.source_bytes&&m.source.sha256===a.source_sha256);
  ck("module_"+i+"_null_trace_and_key",m.trace===null&&m.canonical_replay_key===null&&a.trace===null&&a.canonical_replay_key===null);
  ck("module_"+i+"_exact_stage_receipts",canon(m.stage_receipt_members)===canon(a.stage_receipts.map(s=>({member:"stages/"+s.name+".json",sha256:s.sha256,status:s.status}))));
 }
 const ch=input.storage.expected_chunks;ck("complete_four_chunk_partition",ch.count===4&&ch.full_chunk_bytes===2097152&&ch.last_chunk_bytes===493742&&ch.last_offset===6291456&&ch.full_coverage_bytes===orig.artifact_bytes&&3*2097152+493742===orig.artifact_bytes);
 ck("archive_fits_unchanged_cap",orig.artifact_bytes<input.storage.caps.archive_bytes);
 ck("known_eighty_members_fit_cap",80<=input.storage.caps.zip_members);
 ck("payload_still_unread",input.bindings.original_artifact_payload_status==="UNREAD_PROVIDER_METADATA_ONLY"&&input.bindings.actual_artifact_requests===0&&input.bindings.actual_carrier===null);
 return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,changed_callable_regions:changed,original_requests:0,native_proof_actions:0};
}
