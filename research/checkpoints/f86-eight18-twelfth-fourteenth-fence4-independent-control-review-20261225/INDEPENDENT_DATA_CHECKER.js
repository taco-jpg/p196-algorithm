function verifyIndependentFence4(I,H) {
 const F=I.files,R=I.current_rows,B=I.baseline_rows,E=I.git,X=I.authorities,records=[],failed=[],ids=new Set(),pc={};
 const eq=(a,b)=>H.canon(a)===H.canon(b),ck=(id,p)=>{if(ids.has(id))throw Error("Duplicate independent check "+id);ids.add(id);const passed=!!p;records.push({id,passed});if(!passed)failed.push(id);};
 const J=p=>JSON.parse(F[p]),P=p=>pc[p]||(pc[p]=H.pins(F[p])),shape=r=>({bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1}),RM=Object.fromEntries(R.map(r=>[r.path,r])),BM=Object.fromEntries(B.map(r=>[r.path,r]));
 try {
  ck("known_SHA_empty",H.pins("").sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"&&H.pins("").git_blob_sha1==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
  ck("actual_candidate_raw",E.candidate_commit.sha==="d4e9f6e93a3b504acc4a2858faa5f21bd08464d2"&&E.candidate_commit.tree.sha==="0f3124107303c96ffa9a69cfcd3a9e48248ed65e"&&eq(E.candidate_commit.parents.map(r=>r.sha),["53ce2282c00d6ac17cab74bdce7447dfca661a0a"]));
  ck("genuine_prior_raw",E.parent_commit.tree.sha==="45b27ae34f418c50d1488625d798a8dd6ab9b45a"&&eq(E.parent_commit.parents.map(r=>r.sha),["fb21352e50e39bf6f7cd8080e47a1a863723455f"]));
  for(const s of E.spine)ck("outside_tree_exact_"+s.segment,s.outside_exact===true);
  ck("actual_packet_spine",E.actual_current_packet_shallow.sha==="7f69bdfabd556f06b669776da5606a681c66ec45"&&E.actual_prior_packet_shallow.sha==="0b403b8e36099f811c6b760cd6be06b269dbe058");
  ck("current_complete_tree_hash",R.length===2824&&H.treeFromFiles(R).sha===E.current_packet.sha&&E.current_packet.truncated===false);
  ck("prior_complete_tree_hash",B.length===2803&&H.treeFromFiles(B).sha===E.old_packet.sha&&E.old_packet.truncated===false);
  for(const [label,actual,map,count]of [["current",E.current_packet,RM,2824],["prior",E.old_packet,BM,2803]]){const leaves=actual.tree.filter(r=>r.type==="blob");ck(label+"_leaf_count",leaves.length===count);for(const r of leaves){const q=map[r.path];ck(label+"_actual_git_"+r.path,!!q&&q.mode===r.mode&&q.bytes===r.size&&q.git_blob_sha1===r.sha);}}
  for(const[p,s]of Object.entries(F))ck("whole_current_text_"+p,!!RM[p]&&eq(P(p),shape(RM[p])));
  const A=J("FENCE4_AUTHORITY_AMENDMENT.json"),pins=J("gate_pins.json"),oldpins=J("history/fence3_actual/gate_pins.json"),req=J("CONTROL_REVIEW_REQUIREMENTS.json"),claim=J("ACTUAL_NATIVE_CLAIM.json");
  const changed=B.filter(r=>!eq(r,RM[r.path])).map(r=>r.path).sort(),adds=R.filter(r=>!BM[r.path]).map(r=>r.path).sort();
  ck("exact_sixteen_modifications",changed.length===16&&eq(changed,A.historical_files.map(r=>r.path).sort()));
  const expectedAdds=[...A.historical_files.map(r=>"history/fence3_actual/"+r.path),"prior/fence3_full_control_review/INDEPENDENT_CONTROL_REVIEW.json","FENCE4_AUTHORITY_AMENDMENT.json","FENCE4_DATA_CHECKER.js","FENCE4_DATA_CHECKS.json","FENCE4_DATA_INPUT_RECIPE.json"].sort();
  ck("exact_twenty_one_additions",eq(adds,expectedAdds)&&adds.length===21);
  for(const r of B){if(changed.includes(r.path)){const p="history/fence3_actual/"+r.path;ck("whole_inverse_before_"+r.path,eq(P(p),shape(r))&&eq(RM[p],{...r,path:p}));}else ck("prior_body_preserved_"+r.path,eq(r,RM[r.path]));}
  const before=F["history/fence3_actual/run_gate.py"],after=F["run_gate.py"],a='claim["fence"] == pins.get("native_task_fence") == 3',b='claim["fence"] == pins.get("native_task_fence") == 4';
  ck("strict_single_controller_literal",before.split(a).length===2&&after.split(b).length===2&&before.replace(a,b)===after&&after.replace(b,a)===before);
  const native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
  ck("native_unit_unchanged",native(after)===native(before)&&H.pins(native(after)).bytes===3921&&H.pins(native(after)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  ck("exact_f4_actual_claim",eq(claim.task,{taskId:"p196-r64-eight18-twelfth-fourteenth-repair-native-48-4-4",agentNumber:64,owner:"bowen",fence:4,expiresAt:1798320123746,status:"active",resultEventId:null,updatedAt:1798319223746})&&pins.native_task_fence===4&&pins.enabled===false&&claim.snapshot_not_live_lease_assertion===true&&claim.activation_delegated===false);
  const non=x=>Object.fromEntries(Object.entries(x).filter(([k])=>!["files","native_task_fence"].includes(k)));ck("only_one_nonfile_pin_field",eq(non(pins),non(oldpins)));
  for(const [name,dp,target]of [["controller","CURRENT_CONTROLLER_DELTA.json","run_gate.py"],["workflow","CURRENT_WORKFLOW_DELTA.json","WORKFLOW.yml"]]){
   const d=J(dp);let f=F[d.baseline_file],g=F[target];ck(name+"_expected_groups",d.groups.length===(name==="controller"?15:9));
   for(let i=0;i<d.groups.length;i++){const v=d.groups[i];ck(name+"_forward_occurrence_"+i,f.split(v.before).length-1===v.count);f=f.split(v.before).join(v.after);}
   ck(name+"_whole_forward",f===F[target]);
   for(let i=d.groups.length-1;i>=0;i--){const v=d.groups[i];ck(name+"_inverse_occurrence_"+i,g.split(v.after).length-1===v.count);g=g.split(v.after).join(v.before);}
   ck(name+"_whole_inverse",g===F[d.baseline_file]);
   ck(name+"_whole_byte_bindings",eq(P(target),shape(d.after))&&eq(P(d.baseline_file),shape(d.before)));
  }
  const gd=J("CURRENT_CONFIG_DELTA.json"),cfg=JSON.parse(JSON.stringify(pins));delete cfg.files;
  for(const g of gd.groups.slice().reverse()){ck("config_after_"+g.field,g.after_present?eq(cfg[g.field],g.after):!Object.prototype.hasOwnProperty.call(cfg,g.field));if(g.before_present)cfg[g.field]=g.before;else delete cfg[g.field];}
  const prior=J("prior/five_actual/gate_pins.json");delete prior.files;ck("whole_sixteen_config_inverse",gd.groups.length===16&&eq(cfg,prior));
  ck("whole_workflow_unchanged",eq(BM["WORKFLOW.yml"],RM["WORKFLOW.yml"])&&eq(P("WORKFLOW.yml"),shape(BM["WORKFLOW.yml"])));
  ck("same_runtime_limits",eq(pins.runtime,oldpins.runtime)&&pins.runtime.actual_runtime_entry_count===5151&&eq(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
  ck("same_full_targets_types_sources",eq(pins.targets,oldpins.targets)&&eq(pins.source_authorities,oldpins.source_authorities)&&eq(pins.closure,oldpins.closure)&&eq(pins.new_scope,{accepted_inputs:48,new_modules:4,new_endpoints:4,native_stages:12}));
  const reviewPath="prior/fence3_full_control_review/INDEPENDENT_CONTROL_REVIEW.json",prev=JSON.parse(X.prior_review.text);
  ck("direct_genuine_prior_review",X.prior_review.text===F[reviewPath]&&H.pins(X.prior_review.text).sha256==="83601d28f47d81a4cccaec75d039f7ea42cdd564a162872f75c5cf082909aa60"&&prev.candidate.commit==="fb21352e50e39bf6f7cd8080e47a1a863723455f");
  ck("direct_prior_full_readback",H.pins(X.prior_readback.text).sha256==="c9e9ec95bf0f1c05bd214cdd36baa56146f9b417607a2a2e34c4db8b22274860");
  ck("prior_complete_approval_map",eq(prev.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldpins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
  ck("current_complete_approval_map",Object.keys(pins.files).length===2823&&Object.entries(pins.files).every(([p,h])=>RM[p]?.sha256===h)&&req.immutable_approval_count===2822);
  ck("all_eighteen_current_code_hashes",eq(req.approved_code_sha256,{...prev.approved_code_sha256,"run_gate.py":P("run_gate.py").sha256})&&Object.keys(req.approved_code_sha256).length===18);
  ck("current_review_exact_descriptor",eq(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===P("INDEPENDENT_CONTROL_REVIEW.json").sha256&&J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW");
  ck("current_strict_review_fields",req.required_approval_fields.every(k=>after.includes('review.get("'+k+'")'))&&after.includes('claim["fence"] == pins.get("native_task_fence") == 4'));
  ck("correct_root_only_finalization",J("FINALIZATION_CONTRACT.json").current_independent_amendment_review_required===true&&J("FINALIZATION_CONTRACT.json").allowed_root_finalization.active_workflow.includes("fence4"));
  ck("historical_counts_not_current_results",J("CURRENT_DATA_CHECKS.json").check_count===11330&&A.full_checker_execution===0&&req.historical_full_data.executed_again===false);
  ck("exact_author_97_records_reproduced",I.author_report.check_count===97&&I.author_report.failed===0&&eq(I.author_report,J("FENCE4_DATA_CHECKS.json")));
  ck("author_readback_bound",H.pins(X.author_readback.text).sha256==="9e711c6f5c04bd5678e6dd5a3f16efc729e055f51db3e1d47b3368bf9d454874");
  ck("no_current_native_or_ref_claim",Object.values(A.execution).every(v=>v===0)&&A.current_control_approval===null&&J("READINESS.json").new_native_attempts===0);
 }catch(e){ck("unexpected_independent_DATA_exception:"+String(e),false);}
 return {schema:1,status:failed.length?"FAIL_INDEPENDENT_FENCE4_DATA_CHECKS":"PASS_INDEPENDENT_FENCE4_DATA_CHECKS",check_count:records.length,failed,records,full_baseline_checker_rerun:false,actions:{controller:0,helper:0,Python_AST:0,Lean:0,replay:0,mathematical_model:0,original_provider:0,ref:0}};
}