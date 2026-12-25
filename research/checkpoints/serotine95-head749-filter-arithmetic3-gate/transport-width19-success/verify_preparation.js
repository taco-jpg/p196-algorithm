function verifyWidth19CustodyPreparation(input,U,D){
  const checks=[];
  const C=(id,ok,details={})=>checks.push({id,passed:!!ok,...details});
  const canon=v=>JSON.stringify(v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canon(v[k]))])):Array.isArray(v)?v.map(x=>JSON.parse(canon(x))):v);
  const eq=(a,b)=>canon(a)===canon(b);
  const H=s=>{const b=U.utf8encode(s),g=D.gitCreate(b.length);D.update(g,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:D.finish(g)};};
  const {baseController,controller,baseWorkflow,workflow,baseHook,hook,delta,request,original,bindings,expected,contract,acceptance,acceptanceText,source,audit}=input;
  const frame=(base,result,record,label)=>{
    C(label+".baseline_pin",eq(H(base),record.baseline));
    C(label+".result_pin",eq(H(result),record.result));
    C(label+".patch_count",record.patch_count===record.patches.length);
    let s=base;
    for(const p of record.patches){
      const pos=s.indexOf(p.before);
      C(label+".forward."+p.sequence,pos>=0&&pos===p.offset_utf16&&s.indexOf(p.before,pos+1)<0&&U.utf8encode(s.slice(0,pos)).length===p.offset_utf8,{label:p.label});
      if(pos>=0)s=s.slice(0,pos)+p.after+s.slice(pos+p.before.length);
    }
    C(label+".complete_forward",s===result);
    for(const p of [...record.patches].reverse()){
      const pos=s.indexOf(p.after);
      C(label+".inverse."+p.sequence,pos>=0&&pos===p.offset_utf16&&s.indexOf(p.after,pos+1)<0,{label:p.label});
      if(pos>=0)s=s.slice(0,pos)+p.before+s.slice(pos+p.after.length);
    }
    C(label+".complete_inverse",s===base);
  };
  frame(baseController,controller,delta.controller,"controller");
  frame(baseWorkflow,workflow,delta.workflow,"workflow");
  C("delta.fixed_counts",delta.controller.patch_count===5&&delta.workflow.patch_count===5&&delta.hook.patch_count===0);
  C("hook.complete_identity",baseHook===hook&&eq(H(hook),delta.hook.result)&&eq(H(baseHook),delta.hook.baseline));
  function functions(text){
    const lines=text.split("\n"),starts=[];let offset=0;
    for(let i=0;i<lines.length;i++){
      const m=/^( {0,4})def ([A-Za-z_][A-Za-z_0-9]*)\(/.exec(lines[i]);
      if(m){let j=i+1;for(;j<lines.length;j++){if(!lines[j].trim())continue;const ind=lines[j].match(/^ */)[0].length;if(ind<=m[1].length)break;}starts.push({name:m[2],indent:m[1].length,body:lines.slice(i,j).join("\n")+"\n"});}
      offset+=lines[i].length+1;
    }return starts;
  }
  const bs=functions(baseController),ns=functions(controller);
  C("function_names",eq(bs.map(x=>[x.name,x.indent]),ns.map(x=>[x.name,x.indent])));
  const altered=new Set(["original_metadata","publish_commit"]);
  const functionBindings=[];
  for(let i=0;i<bs.length;i++){
    const b=bs[i],n=ns[i];let normalized=n.body;
    if(altered.has(b.name)){
      for(const p of [...delta.controller.patches].reverse())if(normalized.includes(p.after))normalized=normalized.replace(p.after,p.before);
    }
    C("function."+b.name,normalized===b.body,{exact_byte_identity:!altered.has(b.name)});
    functionBindings.push({name:b.name,indent:b.indent,baseline:H(b.body),current:H(n.body),byte_identical:n.body===b.body,exact_case_inverse:normalized===b.body});
  }
  const capLines=["MAX_ARCHIVE=64*1024**2","MAX_MEMBER=64*1024**2","MAX_TOTAL=256*1024**2","MAX_MEMBERS=240","MAX_FILES=280","MAX_API=16*1024**2","CHUNK=2*1024**2","BUDGET=1200"];
  for(const line of capLines)C("cap."+line.split("=")[0],controller.includes(line+"\n")&&baseController.includes(line+"\n"));
  C("archive_below_unchanged_cap",original.artifact_bytes===7974468&&original.artifact_bytes<64*1024**2);
  C("fixed_original_dictionary",eq(JSON.parse(controller.match(/ORIGINAL = (\{[\s\S]*?\n\})/)[1]),original));
  C("request_original",eq(request.original,original));
  C("request_inactive",request.status==="UNFROZEN"&&request.root_control_review===null&&request.expected_activation_parent_sha===null);
  C("request_publication_mode",request.publish_mode==="expected-head-nonforce-single-ref");
  C("request_one_acquisition",request.proof_native_commands===0&&request.artifact_download_attempts===1);
  C("request_controller_pin",request.controller_sha256===H(controller).sha256);
  C("request_hook_pin",request.hook_sha256===H(hook).sha256);
  C("request_workflow_pin",request.workflow_sha256===H(workflow).sha256);
  C("request_rail",request.repository==="taco-jpg/p196-algorithm"&&request.branch==="research/serotine95-head74-partial-custody-20261224"&&request.workflow===".github/workflows/research-serotine95-head74-partial-archive.yml");
  C("root_acquisition_only",contract.invocation_boundary.original_body_acquisitions_by_preparation===0&&contract.invocation_boundary.planned_root_first_acquisition===1&&contract.invocation_boundary.original_intake_core_invocations===0&&contract.invocation_boundary.native_calls===0);
  C("fixed_dedicated_native_branch",controller.includes('run.get("head_branch")=="research/serotine95-width19-sixteen-terminal-20261224"'));
  C("fixed_original_endpoint_single_callsite",(controller.match(/API\+"\/actions\/artifacts\/"\+str\(ORIGINAL\["artifact_id"\]\)\+"\/zip"/g)||[]).length===1);
  C("failure_zip_retention",workflow.includes("/r95-head74-partial-original-carrier/original.zip")&&controller.includes('self.out/"original.zip"'));
  C("workflow_protected_commands",workflow.match(/^\s+run: .+$/gm).length===2&&workflow.match(/^\s+run: .+$/gm).every(s=>/archive_original\.py --(?:self-test|run)$/.test(s)));
  C("workflow_failure_only_zip_addition",delta.workflow.patches[4].after===delta.workflow.patches[4].before+'            \${{ runner.temp }}/r95-head74-partial-original-carrier/original.zip\n');
  C("workflow_no_active_mutation",request.workflow!==request.carrier_prefix&&request.workflow.startsWith(".github/workflows/")&&workflow.includes("paths:\n      - "+input.prefix+"/REQUEST.json"));
  C("native_acceptance_record_pin",eq(H(acceptanceText),{bytes:bindings.original_record.bytes,sha256:bindings.original_record.sha256,git_blob:bindings.original_record.git_blob}));
  C("native_acceptance_record_schema",acceptance.schema==="p196-r95-width19-original-native-acceptance-v1"&&acceptance.status==="ORIGINAL_NATIVE_ACCEPTED");
  C("native_identity",acceptance.run_id===original.run_id&&acceptance.run_attempt===1&&acceptance.job_id===original.job_id&&acceptance.head===original.head_sha);
  C("original_source_origin",acceptance.source_pair===bindings.original_source_pair&&acceptance.source_snapshot===expected.original_source_packet_commit&&acceptance.source_snapshot===bindings.original_source_snapshot);
  const artifacts=acceptance.artifacts.artifacts,art=artifacts.find(x=>x.id===original.artifact_id);
  C("actual_saved_artifact_identity",!!art&&art.size_in_bytes===original.artifact_bytes&&art.digest==="sha256:"+original.artifact_sha256&&art.expired===false&&art.workflow_run.id===original.run_id&&art.workflow_run.head_sha===original.head_sha&&art.workflow_run.head_branch==="research/serotine95-width19-sixteen-terminal-20261224");
  C("artifact_observation_exact",eq(art,bindings.artifact_metadata_observation));
  C("other_artifact_bodies_excluded",artifacts.length===3&&artifacts.filter(x=>x.id!==original.artifact_id).every(x=>!controller.includes(String(x.id))));
  C("observed_uploader_count",acceptance.original_terminal_log.includes("there will be 133 files uploaded")&&bindings.observed_uploader_file_count===133&&contract.member_count_observation.uploader_file_count===133);
  C("actual_directory_unobserved",bindings.actual_zip_directory_count===null&&contract.member_count_observation.actual_directory_count===null&&contract.storage.member_directory===null);
  C("observed_count_under_unchanged_cap",133<=240&&contract.bounds.member_count_max===240);
  C("source_pin",eq(H(source),expected.source));
  C("audit_pin",eq(H(audit),expected.audit));
  C("source_imports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),expected.source_imports)&&eq(expected.imports,["P196.Foundations.LychrelDigitSums"]));
  C("actual_source_pair_pins",eq(bindings.expected,expected)&&eq(contract.expected,expected));
  C("accepted_module_count",acceptance.accepted_modules.length===1&&acceptance.stages.length===3);
  const accepted=acceptance.accepted_modules[0];
  C("accepted_module_observation_exact",eq(accepted,bindings.accepted_module_observation));
  C("accepted_module_status",accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.module===expected.module&&accepted.source_commit===expected.source_commit&&accepted.original_source_packet_commit===expected.original_source_packet_commit);
  C("accepted_source",accepted.source_bytes===expected.source.bytes&&accepted.source_sha256===expected.source.sha256);
  C("accepted_object",eq(accepted.object,contract.object_expected)&&accepted.object.bytes===311424&&accepted.object.sha256==="84a030cc275826d69ad74537ea699570b345089fdde3a405d32a8d8270e585e6");
  C("accepted_endpoints",eq(accepted.endpoints,expected.endpoints)&&accepted.explicit_imported_types===2);
  C("null_standalone_trace_key",accepted.trace===null&&accepted.canonical_replay_key===null&&bindings.original_trace===null&&bindings.canonical_replay_key===null);
  C("no_old_native",accepted.old_module_builds===0&&accepted.old_module_replays===0&&accepted.canonical_verifier_invoked===false&&accepted.ledger_written===false&&acceptance.old_proof_builds===0&&acceptance.old_proof_replays===0);
  C("original_observation_not_receipt_custody",bindings.stage_observations_are_original_file_bytes===false&&bindings.original_receipt_file_bindings===null&&bindings.actual_member_manifest===null&&bindings.actual_carrier===null);
  C("stage_observation_exact",eq(acceptance.stages,bindings.original_stage_observations));
  const examples=[...audit.matchAll(/^example\b([\s\S]*?)\s*:=/gm)].map(x=>x[1].trim());
  C("two_complete_audit_examples",examples.length===2);
  C("two_exact_audit_axiom_queries",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),expected.endpoints));
  for(let i=0;i<expected.endpoints.length;i++){
    const fqn=expected.endpoints[i],name=fqn.split(".").pop(),p=source.indexOf("theorem "+name),start=p+("theorem "+name).length,end=source.indexOf(":=",start),type=source.slice(start,end).trim();
    C("full_type."+name,p>=0&&end>start&&type===contract.full_public_types[fqn]&&examples[i]===type&&contract.full_expanded_types[fqn]===type);
    C("axioms."+name,eq(accepted.observed_axioms[fqn],["Quot.sound","propext"])&&eq(contract.observed_axioms[fqn],accepted.observed_axioms[fqn]));
  }
  for(let i=0;i<3;i++){
    const stage=acceptance.stages[i],kind=["compile","replay","audit"][i],name="01-"+kind,pin=accepted.stage_receipts[i];
    C("stage."+kind+".identity",stage.name===name&&stage.kind===kind&&stage.module===expected.module);
    C("stage."+kind+".pass",stage.status==="PASS"&&stage.returncode===0&&stage.timed_out===false&&stage.interrupted===false&&stage.failure===null&&stage.warning_seen===false);
    C("stage."+kind+".same_source",eq(stage.source_hashes_before,stage.source_hashes_after)&&stage.source_hashes_after[expected.module]===expected.source.sha256);
    C("stage."+kind+".object",eq(stage.object_hashes_after[expected.module],contract.object_expected)&&(i===0?stage.object_hashes_before[expected.module]===null:eq(stage.object_hashes_before,stage.object_hashes_after)));
    C("stage."+kind+".direct_foundation",eq(stage.direct_dependency_bindings,contract.original_context.direct_dependency_objects));
    C("stage."+kind+".context",stage.dependency_context_sha256===accepted.dependency_context_sha256);
    C("stage."+kind+".original_resources",stage.address_space_limit_bytes===8589934592&&eq(stage.cpu_affinity,[0])&&stage.environment.LEAN_NUM_THREADS==="1"&&stage.environment.KERNEL_REPLAY_JOBS==="1"&&stage.environment.KERNEL_REPLAY_BATCH_SIZE==="1");
    C("stage."+kind+".receipt_pin",pin.name===name&&pin.status==="PASS"&&/^[0-9a-f]{64}$/.test(pin.sha256)&&eq(pin,contract.stage_receipt_sha256[i]));
    C("stage."+kind+".log_pin",stage.log_sha256===contract.stage_log_sha256[i].sha256&&contract.stage_log_sha256[i].name===name);
  }
  C("planned_four_chunks",contract.storage.expected_chunk_count===4&&contract.storage.chunk_bytes===2097152&&contract.storage.expected_last_chunk_bytes===1683012&&3*2097152+1683012===original.artifact_bytes);
  C("pending_storage",contract.storage.whole_zip_git_blob===null&&contract.storage.carrier_commit===null&&contract.storage.chunks_manifest===null);
  C("pending_all_actual_bindings",Object.values(contract.pending_bindings).every(x=>x===null));
  C("planned_generic_schema",contract.planned_descriptor_schema==="p196-r95-original-standalone-module-intake-v1"&&contract.planned_descriptor_status==="ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED");
  C("truthful_raw_payload_pending",contract.planned_original_artifact_metadata.raw_payload_status===null&&contract.original_artifact_metadata_completion_rule.value_after_genuine_validation==="VERIFIED_ORIGINAL_BYTES");
  C("exact_metadata_contract",eq(Object.keys(contract.planned_original_artifact_metadata).sort(),["artifact_id","bytes","sha256","run_id","job_id","source_commit","raw_payload_status"].sort()));
  C("generic_project_import_compatibility",contract.consumer.imports_are_project_only===true&&contract.consumer.requires_std_reader_extension===false&&contract.consumer.reader_changes_requested===0);
  C("planned_local_filenames",eq(contract.planned_local_files,{archive:"original-width19-artifact.zip",intake_review:"original-width19-intake-review.json",descriptor:"original_intake_descriptors/WIDTH19_INTAKE_BOUND.json"}));
  return {schema:"p196-width19-custody-author-static-checks-v1",status:checks.every(x=>x.passed)?"STATIC_PASS_ACQUISITION_AND_INTAKE_PENDING":"STATIC_FAILED",checks_total:checks.length,checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks,function_bindings:functionBindings,execution:{engine:"JavaScript static inspection only",python_controller_invocations:0,original_payload_calls:0,original_log_endpoint_calls:0,native_calls:0,original_intake_core_invocations:0,production_self_test_status:"NOT_RUN_IN_PREPARATION_UNCHANGED_FIXTURES_RUN_ON_ROOT_ACTIVATION"}};
}
