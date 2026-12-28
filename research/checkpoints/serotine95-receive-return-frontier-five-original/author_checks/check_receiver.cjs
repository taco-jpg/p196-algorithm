"use strict";
function checkReceiver(input,H,N){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:pass===true});
 const eq=(a,b)=>{if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>eq(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&eq(a[k],b[k]));};
 const pair=x=>({bytes:x.bytes,sha256:x.sha256}),f=input.coreFiles,program=f["receive_originals.py"],plan=JSON.parse(f["RECEIVE_PLAN.json"]),con=JSON.parse(f["REVIEW_CONTRACT.json"]),delta=JSON.parse(f["CONTROL_DELTA.json"]),manifest=JSON.parse(f["CORE_MANIFEST.json"]),binding=JSON.parse(input.sourceBindingText),bound=JSON.parse(input.boundContractText);
 const parsed=N.parseNumberTokens(f["cases/run-52400079200/CASE.json"]),ca=parsed.value,result=JSON.parse(input.nativeResultText),types=JSON.parse(input.nativeTypesText),union=JSON.parse(input.nativeUnionText),closure=JSON.parse(input.nativeClosureText),correction=JSON.parse(f["DATA_CORRECTION.json"]);
 ok("schema",input.schema==="p196-five-original-receiver-author-input-v2");
 ok("actual_core_ancestry",input.coreMetadata.sha==="6079e3fa7e9c7534e58da0156bd164b194b19bda"&&input.coreMetadata.tree.sha==="e64bf3654afd99637053817874f82477b245a7db"&&input.coreMetadata.parents.length===1&&input.coreMetadata.parents[0].sha==="ce7c7ebccb874ff102f034a71cceae55eb83d91a");
 ok("exact27_core_manifest",Object.keys(f).length===27&&manifest.files.length===26&&eq(Object.keys(f).sort(),[...manifest.files.map(x=>x.path),"CORE_MANIFEST.json"].sort()));
 for(const p of manifest.files)ok("complete_core:"+p.path,eq(H(f[p.path]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 ok("all27_actual_source_bindings",binding.source_core===input.coreMetadata.sha&&binding.source_tree===input.coreMetadata.tree.sha&&binding.files.length===27&&binding.files.every(r=>eq(H(f[r.path.slice(input.prefix.length+1)]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob})));
 ok("current_bound_contract",bound.reviewed_source_commit===binding.source_core&&bound.author==="Root95 /root"&&bound.two_distinct_non_author_reviewers_required===true);
 let forward=input.baselineProgram;for(let i=0;i<delta.frames.length;i++){const x=delta.frames[i];ok("receiver_frame:"+i,forward.split(x.before).length-1===x.count);forward=forward.split(x.before).join(x.after);}ok("whole12_frame_forward",delta.frames.length===12&&forward===program);
 let inverse=program;for(const x of delta.frames.slice().reverse())inverse=inverse.split(x.after).join(x.before);ok("whole_receiver_inverse",inverse===input.baselineProgram);
 let wf=input.baselineWorkflow;for(const x of delta.workflow_frames)wf=wf.split(x.before).join(x.after);ok("whole_two_workflow_frames",delta.workflow_frames.length===2&&wf===f["workflow_candidate.yml.txt"]);
 const blocks=s=>{const m=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(m.map((r,i)=>[r[1],s.slice(r.index,i+1<m.length?m[i+1].index:s.length)]));},ob=blocks(input.baselineProgram),nb=blocks(program),literal=Object.keys(ob).filter(k=>ob[k]===nb[k]);
 ok("21_of25_callable_blocks_literal",Object.keys(ob).length===25&&eq(Object.keys(ob),Object.keys(nb))&&literal.length===21&&eq(literal,delta.literal_callable_blocks));
 ok("complete_critical_transfer_blocks_literal",["api","api_json","receive","publish_blob","publish_files","verify_original_metadata","copy_bounded","bounded_read","record_state"].every(k=>ob[k]===nb[k]));
 ok("literal_validator_and_stage",f["validate_originals.py"]===input.baselineValidator&&H(f["validate_originals.py"]).bytes===14690&&f["NativeGate.stage.py.txt"]===input.baselineStage&&H(f["NativeGate.stage.py.txt"]).bytes===5290);
 ok("complete_contract_program_plan_pins",eq(H(program),con.receiver_pin)&&eq(H(f["validate_originals.py"]),con.validator_pin)&&eq(H(f["workflow_candidate.yml.txt"]),con.workflow_pin)&&eq(H(f["RECEIVE_PLAN.json"]),con.prepared_plan_pin));
 ok("six_freeze_fields_only_and_pending",["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null)&&plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&program.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 ok("two_non_author_controls",program.includes('report["reviewer"] != "Root95 /root"')&&program.includes('require(len(reviewers) == 2,')&&plan.source_author==="Root95 /root"&&con.two_distinct_non_author_reviewers_required===true);
 ok("current_paths_schemas",plan.schema==="p196-one-bundle-return-frontier-five-receiver-plan-v1"&&con.report_schema==="p196-one-bundle-return-frontier-five-receiver-control-review-v1"&&program.includes('PREFIX = "'+input.prefix+'"'));
 for(const[p,pin]of Object.entries(plan.input_pins))ok("input_pin:"+p,eq(H(f[p]),pin));
 ok("18_input_roles",Object.keys(plan.input_pins).length===18);
 ok("exact1_5_13_38_scope",plan.group_count===1&&plan.selected_module_count===5&&plan.full_endpoint_count===13&&plan.selected_member_count===38&&plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false);
 ok("exact_case_pin",plan.cases.length===1&&plan.cases[0].case_id===ca.case_id&&eq(plan.cases[0].pin,H(f[plan.cases[0].path])));
 ok("exact_original_identity",program.includes("ORIGINAL_IDS = ((52400079200, 18091964947),)")&&ca.original.run_id===52400079200&&ca.original.job_id===162085988298&&ca.original.artifact_id===18091964947&&ca.original.run_attempt===1&&ca.original.head==="f9246e60846872df3198093ab526af687c0419f3");
 const art=JSON.parse(f["ARTIFACT_METADATA.json"]);ok("actual_zip_and_inner_pins",art.id===ca.original.artifact_id&&art.name===ca.original.artifact_name&&art.size_in_bytes===12390494&&ca.original.zip_bytes===12390494&&art.digest==="sha256:"+ca.original.zip_sha256&&art.workflow_run.head_sha===ca.original.head&&eq(result.original_inner_bundle,{member:ca.original.tar_member,bytes:ca.original.tar_bytes,sha256:ca.original.tar_sha256,mode:"standalone"}));
 ok("actual601_result_pin",eq(H(input.nativeResultText),{bytes:503550,sha256:"f6d936ff8ed3ad7403e5a793a3646a64c65dbc97208ec3a21f2f8324f0c4ceff",git_blob:"1817a601ed4335fb337f58edf2e82c997cb65a2e"})&&result.transcript_valid===true&&result.checks_passed===601&&result.checks_failed===0);
 ok("whole_partial_native_outcome",result.accepted_module_count===5&&result.accepted_endpoint_count===13&&result.native_stage_count===16&&eq(ca.original_partition,result.partition)&&ca.original_conclusion==="failure"&&ca.full_cohort_acceptance_present===false&&eq(ca.original_accepted_records,result.accepted));
 ok("all_seven_original_targets_retained",ca.original_scope.targets.length===7&&ca.original_scope.new_endpoint_count===16&&ca.original_scope.old_module_count===133&&eq(ca.original_scope,JSON.parse(f["cases/run-52400079200/ORIGINAL_SCOPE.json"]))&&eq(ca.original_scope_pin,H(f["cases/run-52400079200/ORIGINAL_SCOPE.json"])));
 ok("exact133_context",ca.original_old_module_count===133&&Object.keys(ca.expected_old_objects).length===133&&eq(ca.expected_old_objects,result.complete_expected_old_objects)&&union.providers.length===133&&union.providers.every(p=>eq(ca.expected_old_objects[p.module],pair(p.object))));
 ok("exact_selected_order",ca.providers.length===5&&eq(ca.providers.map(p=>p.module),result.verified_accepted_modules)&&eq(plan.module_order,result.verified_accepted_modules));
 const available=Object.fromEntries(union.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}])),paths=Object.values(ca.shared_member_paths),receiptPins=[];let known=0,numericTokens=0,edges=0;
 for(let i=0;i<5;i++){
  const p=ca.providers[i],a=result.accepted[i],t=ca.original_scope.targets[i],ap=result.accepted_authority[i],short=p.module.split(".").at(-1)+".lean.txt";
  ok("accepted_identity:"+i,eq(p.accepted_record,a)&&p.module===a.module&&p.original_target_index===i+1&&p.accepted_key===null);
  ok("four_full_type_maps:"+i,eq(p.full_type,types.modules.find(m=>m.module===p.module))&&eq(p.endpoints,a.endpoints));
  ok("full_original_source_audit:"+i,eq(H(f["cases/"+ca.case_id+"/sources/"+short]),p.source)&&eq(H(f["cases/"+ca.case_id+"/audits/"+short]),p.audit)&&p.source.sha256===a.source_sha256&&p.source.bytes===a.source_bytes);
  ok("exact_source_audit_origins:"+i,p.source_authority.commit===t.source_origin_commit&&p.source_authority.path===t.source_origin_path&&p.audit_authority.commit===t.audit_origin_commit&&p.audit_authority.path===t.audit_origin_path);
  ok("object_and_import_order:"+i,eq(p.object,a.object)&&eq(p.imports,t.imports)&&eq(Object.keys(p.direct_dependency_pins).sort(),p.imports.slice().sort()));
  for(const dep of p.imports){edges++;ok("full_provider_pair:"+i+":"+dep,eq(p.direct_dependency_pins[dep],available[dep]));}
  ok("seven_member_roles:"+i,Object.keys(p.member_paths).length===7&&p.member_paths.source==="actual-target-files/"+p.module.replace(/\./g,"/")+".lean"&&p.member_paths.object==="actual-target-files/"+p.module.replace(/\./g,"/")+".olean"&&p.member_paths.audit==="original-target-inputs/"+p.module+"/audit.lean.txt");
  paths.push(...Object.values(p.member_paths));known+=p.source.bytes+p.audit.bytes+p.object.bytes+H(N.pythonJson(a)+"\n").bytes;
  for(let j=0;j<3;j++){
   const s=p.saved_stage_records[j],{name,...original}=ap.original_stage_records[j],pre="/providers/"+i+"/saved_stage_records/"+j,nums=Object.fromEntries(Object.entries(parsed.numbers).filter(([k])=>k.startsWith(pre+"/")).map(([k,v])=>[k.slice(pre.length),v]));
   numericTokens+=Object.keys(nums).length;const pin=H(N.pythonJson(s,nums)+"\n"),receipt=a.stage_receipts[j];known+=pin.bytes;receiptPins.push({name,...pin});
   ok("whole_original_stage:"+i+":"+j,eq(s,original)&&s.status==="PASS"&&receipt.name===name&&p.member_paths[s.kind+"_receipt"]==="stages/"+name+".json");
   ok("stage_object_projection:"+i+":"+j,eq(s.direct_dependency_bindings,Object.fromEntries(p.imports.map(dep=>[dep,available[dep].object]))));
   ok("complete_original_receipt_hash:"+i+":"+j,pin.sha256===receipt.sha256&&receipt.status==="PASS");
  }
  available[p.module]={source:pair(p.source),object:pair(p.object)};
 }
 ok("38_unique_members",paths.length===38&&new Set(paths).size===38&&ca.selected_member_count===38);
 ok("all14_dependency_edges_corrected",edges===14&&correction.changed_provider_fields.length===5&&correction.validator_unchanged===true&&correction.rejected_core==="3f04c9c6966540fb297e9d3cd1e5953f3ac6bcaa");
 ok("202_original_numeric_tokens",numericTokens===202);
 ok("all15_serialized_receipt_pins",eq(receiptPins,JSON.parse(f["STAGE_RECORD_BINDINGS.json"]).serialized_record_pins));
 ok("exact_selected_size_caps",known===10020628&&ca.limits.max_selected_total_bytes===13166356&&ca.limits.max_selected_total_bytes===known+3*1048576&&ca.limits.max_object_bytes===2474408&&ca.limits.max_tar_gzip_bytes===12441428&&ca.limits.max_total_uncompressed_bytes===134217728);
 ok("literal_receipt_counts",(program.match(/3 \* len\(verified\)/g)||[]).length===2&&program.includes('"original_stage_receipts": 15,'));
 ok("current_runtime_closure",H(input.nativeClosureText).bytes===4268&&H(input.nativeClosureText).sha256==="08e2f3d77a4fb47d1d8921d49a6177fa533dd9903f5176ab27db196c4187552a"&&closure.toolchain.lean.sha256===ca.runtime.lean_sha256&&closure.toolchain.checker.sha256===ca.runtime.checker_sha256);
 ok("strict_native_context_preserved",ca.runtime.flags.includes("-DwarningAsError=true")&&ca.runtime.address_space_limit_bytes===8589934592);
 ok("closed_original_parser_unspent_archive",ca.original_terminal_latch===ca.saved_parser_latch&&ca.original_terminal_latch==="CLOSED_SPENT1"&&ca.archive_latch.state==="UNREQUESTED0"&&ca.archive_latch.requests===0&&ca.archive_latch.maximum_requests===1);
 return{schema:"p196-five-original-receiver-author-result-v2",status:checks.every(x=>x.pass)?"AUTHOR_SOURCE_COMPLETE_CURRENT_CONTROLS_PENDING":"AUTHOR_CHECK_FAILED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,archive_requests:0,native_processes:0,original_parser_invocations:0,old_proof_replays:0,ref_mutations:0,original196_status:"UNDECIDED"};
}
module.exports={checkReceiver};
