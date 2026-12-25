function checkFinal2CustodyBinding(input, utilities) {
  const checks=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const eq=(label,a,b)=>{const ok=same(a,b);checks.push({check:label,pass:ok});if(!ok)throw Error(label);};
  const yes=(label,value)=>eq(label,!!value,true);
  const hash=s=>utilities.sha256(utilities.utf8encode(s));
  const safe=p=>typeof p==="string" && p.length>0 && !p.startsWith("/") && !p.includes("\\") && p.split("/").every(v=>v!==".."&&v!==".") && !p.includes("\0");
  const pin=p=>p && typeof p==="object" && Number.isInteger(p.bytes) && p.bytes>0 && /^[a-f0-9]{64}$/.test(p.sha256) && /^[a-f0-9]{40}$/.test(p.git_blob);
  const old=input.old, now=input.now, authentic=input.authentic;
  const os=JSON.parse(old["scope.json"]), ns=JSON.parse(now["scope.json"]);
  const oa=JSON.parse(old["ADDITIONAL_INTAKES.json"]), na=JSON.parse(now["ADDITIONAL_INTAKES.json"]);
  eq("Original own-branch packet has no difference from immutable 3aa packet",input.before_top_differences,[]);
  eq("Two-module count unchanged",[ns.new_module_count,ns.new_endpoint_count,ns.new_native_stage_count,ns.old_module_count],[2,2,6,7]);
  eq("Scope remains inactive",[ns.status,ns.activation_base,ns.root_control_review],["UNFROZEN",null,null]);
  eq("No new native acceptance or objects",[ns.native_acceptance,ns.produced_objects],[null,null]);
  eq("Exact existing target tuples unchanged",ns.targets,os.targets);
  eq("Exact seven old modules unchanged",ns.selected_old_modules,os.selected_old_modules);
  eq("Original source snapshot unchanged",[ns.source_commit,ns.source_snapshot_commit],["8f70e56493f7bc6705bdbfbf07b3a74cb2dc33e7","8f70e56493f7bc6705bdbfbf07b3a74cb2dc33e7"]);
  eq("Existing finite route unchanged",ns.activation_branch,os.activation_branch);
  eq("All original disabled native side effects unchanged",[ns.old_builds,ns.old_replays,ns.new_tool_builds,ns.new_trace_files,ns.new_ledger_entries,ns.original_dependency_native_calls,ns.canonical_verifier_invoked],[0,0,0,0,0,0,false]);
  eq("Aggregate schema accepted by unchanged parser",na.schema,"p196-r95-four-additional-original-standalone-inputs-v1");
  eq("Aggregate retains exact four modules in original order",na.modules.map(v=>v.expected.module),oa.modules.map(v=>v.expected.module));
  eq("First two accepted input records unchanged",na.modules.slice(0,2),oa.modules.slice(0,2));
  eq("Actual aggregate hash bound",ns.additional_intakes_sha256,hash(now["ADDITIONAL_INTAKES.json"]));
  eq("Custody ready flag true only after authentic records",ns.raw_additional_acceptance_ready,true);
  eq("Existing source, closure and first-input pins unchanged",[ns.alignment_intake_sha256,ns.original_two_intake_sha256,ns.full_closure_sha256],[os.alignment_intake_sha256,os.original_two_intake_sha256,os.full_closure_sha256]);
  for(let i=0;i<2;i++){
    const name=i===0?"FINAL2_FOUR_EIGHT_INTAKE.json":"FINAL2_SMALL45_INTAKE.json";
    const local="original_intake_descriptors/"+name;
    const spec=JSON.parse(authentic[name].content);
    eq(name+" copied byte-for-byte",now[local],authentic[name].content);
    eq(name+" exact remote blob retained",authentic[name].sha,input.descriptor_pins[i].git_blob);
    eq(name+" byte count",utilities.utf8encode(now[local]).length,input.descriptor_pins[i].bytes);
    eq(name+" SHA256",hash(now[local]),input.descriptor_pins[i].sha256);
    eq(name+" authentic aggregate record",na.modules[i+2],spec);
    eq(name+" old expected dictionary unchanged",spec.expected,oa.modules[i+2].expected);
    eq(name+" verified original status",spec.status,"ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED");
    eq(name+" actual run and source",[spec.expected.run_id,spec.expected.run_attempt,spec.expected.source_commit,spec.expected.target_index],[51770517340,1,"a5318c218163263a379b21da64dd0a6bc6636363",i+1]);
    eq(name+" original source origin",spec.expected.original_source_packet_commit,["e872d092e02ddfcfebab15ca4ff31c3333712fc0","3b133b46af02b558e6586b465f87a711bb3162f7"][i]);
    eq(name+" source and audit exact",["source","audit"].map(k=>({bytes:spec[k+"_member"].bytes,sha256:spec[k+"_member"].sha256,git_blob:spec[k+"_member"].git_blob})),[spec.expected.source,spec.expected.audit]);
    eq(name+" direct old imports",spec.expected.source_imports,["P196.Foundations.LychrelDigitSums"]);
    eq(name+" direct graph matches fixed closure",input.closure.edges[spec.expected.module],spec.expected.source_imports);
    eq(name+" no synthetic trace/key or old native",[spec.trace,spec.canonical_replay_key,spec.old_builds,spec.old_replays,spec.unused_historical_modules_not_restored],[null,null,0,0,true]);
    eq(name+" genuine archive shape",[spec.archive.format,spec.archive.bytes,spec.archive.sha256,spec.archive.git_blob,spec.archive.local_file],["zip",8170912,"4e31d1fb035cdfd9eaf9036f9745e2738443b149661500da989adac1b67e1d27","a52b1f16a0761b4d2616193a3011304ffa96a255","original-final2-artifact.zip"]);
    eq(name+" archive metadata identity",[spec.original_artifact_metadata.artifact_id,spec.original_artifact_metadata.run_id,spec.original_artifact_metadata.job_id,spec.original_artifact_metadata.source_commit,spec.original_artifact_metadata.raw_payload_status],[17841604510,51770517340,160046535415,spec.expected.source_commit,"VERIFIED_ORIGINAL_BYTES"]);
    eq(name+" archive metadata byte pins",[spec.original_artifact_metadata.bytes,spec.original_artifact_metadata.sha256],[spec.archive.bytes,spec.archive.sha256]);
    eq(name+" authentic shared independent review",[spec.intake_review.commit,spec.intake_review.git_blob,spec.intake_review.bytes,spec.intake_review.sha256,spec.intake_review.local_file],["9aa9ae7db363bbe58293d048e37626bb64a6d8db","cc8b76d326e7e9a698a3230d27d65421284b39b6",124001,"ae75480eed7b411653679e4cbdc23252300b5cc0d5a4e4024a528fd91647ad5d","original-final2-intake-review.json"]);
    for(const role of ["archive","intake_review"]){yes(name+" safe "+role+" origin",safe(spec[role].path)&&safe(spec[role].local_file)&&/^[a-f0-9]{40}$/.test(spec[role].commit)&&pin(spec[role]));}
    for(const role of ["manifest","accepted_module","source_member","audit_member","object","dependency_context","run_identity","native_result","cohort_receipt"]){yes(name+" genuine "+role+" member descriptor",pin(spec[role])&&safe(spec[role].member)&&safe(spec[role].carrier_path)&&spec[role].carrier_commit===spec.archive.commit);}
    const modulePath=spec.expected.module.replaceAll(".","/");
    eq(name+" exact source/object member paths",[spec.source_member.member,spec.object.member],["actual-target-files/"+modulePath+".lean","actual-target-files/"+modulePath+".olean"]);
    eq(name+" exact accepted/audit member paths",[spec.accepted_module.member,spec.audit_member.member],["accepted-modules/"+spec.expected.module+".json","actual-imported-audits/ImportedAudit"+(i+1)+".lean.txt"]);
    eq(name+" whole original successful cohort",spec.original_cohort_status,"STANDALONE_ACCEPTED_ALL_TARGETS");
    eq(name+" exact shared context/identity/outcome member names",[spec.dependency_context.member,spec.run_identity.member,spec.native_result.member,spec.cohort_receipt.member],["dependency-context.json","actual-run-identity.json","native-attempt-result.json","accepted-targets.json"]);
    for(const [kind,folder,suffix] of [["stage_receipts","stages",".json"],["stage_logs","logs",".log"],["stage_started","stages",".started.json"]]){
      eq(name+" three "+kind,spec[kind].length,3);
      for(let j=0;j<3;j++){const p=spec[kind][j];yes(name+" "+kind+" pin "+j,pin(p)&&safe(p.carrier_path)&&p.carrier_commit===spec.archive.commit);eq(name+" "+kind+" member "+j,p.member,folder+"/"+String(i+1).padStart(2,"0")+"-"+["compile","replay","audit"][j]+suffix);}
    }
  }
  eq("Authentic descriptors share one exact original archive",na.modules[2].archive,na.modules[3].archive);
  eq("Authentic descriptors share one exact intake review",na.modules[2].intake_review,na.modules[3].intake_review);
  eq("Original archive directory metadata matches placement",[input.archive_entry.sha,input.archive_entry.size,input.archive_entry.type],["a52b1f16a0761b4d2616193a3011304ffa96a255",8170912,"file"]);
  eq("Original review directory metadata matches placement",[input.review_entry.sha,input.review_entry.size,input.review_entry.type],["cc8b76d326e7e9a698a3230d27d65421284b39b6",124001,"file"]);
  eq("Only two original blob placements",input.placements.map(v=>[v.path,v.sha]),[["original-final2-artifact.zip","a52b1f16a0761b4d2616193a3011304ffa96a255"],["original-final2-intake-review.json","cc8b76d326e7e9a698a3230d27d65421284b39b6"]]);
  const oi=JSON.parse(old["ORIGINAL_INPUTS.json"]), ni=JSON.parse(now["ORIGINAL_INPUTS.json"]);
  eq("Original input bindings retain entire old prefix",ni.original_file_bindings.slice(0,oi.original_file_bindings.length),oi.original_file_bindings);
  eq("Only four genuine original input bindings added",ni.original_file_bindings.length-oi.original_file_bindings.length,4);
  eq("Original materialization provenance unchanged",ni.actual_materialization,oi.actual_materialization);
  eq("Original native observation unchanged",ni.final2_native_observation,oi.final2_native_observation);
  eq("Original custody expectation dictionary unchanged",ni.final2_custody_expectations,oi.final2_custody_expectations);
  eq("Source manifest target tuples unchanged",JSON.parse(input.source_manifest).targets,ns.targets);
  eq("Closure exact order unchanged",input.closure.project_order,ns.selected_old_modules.concat(ns.targets.map(t=>t.module)));
  eq("Current readiness keeps root authority and new native null",((r)=>[r.activation_base,r.root_control_review,r.new_native_acceptance,r.new_objects])(JSON.parse(now["READINESS.json"])),[null,null,null,null]);
  eq("Current readiness no old byte gaps",((r)=>[r.existing_original_inputs_bound,r.pending_original_byte_inputs,r.existing_archives_materialized,r.all_required_archives_materialized])(JSON.parse(now["READINESS.json"])),[7,0,5,true]);
  eq("Pending list contains no fabricated receipt",JSON.parse(now["PENDING_INPUTS.json"]).pending_modules,[]);
  const allowed=new Set(["ADDITIONAL_INTAKES.json","scope.json","ORIGINAL_INPUTS.json","PENDING_INPUTS.json","READINESS.json","CHECKPOINT.md","original_intake_descriptors/FINAL2_FOUR_EIGHT_INTAKE.json","original_intake_descriptors/FINAL2_SMALL45_INTAKE.json"]);
  eq("Exactly eight existing metadata paths changed",Object.keys(now).sort(),[...allowed].sort());
  yes("No executable/source/audit/manifest/closure or old archive changed",input.original_tree.filter(v=>v.type==="blob"&&!allowed.has(v.path)).every(v=>!Object.hasOwn(now,v.path)));
  eq("No new original-byte or native activity",input.performed,{artifact_endpoint_calls:0,payload_downloads:0,archive_reconstructions:0,original_validator_invocations:0,lean_processes:0,checker_processes:0,root_owned_ref_writes:0,active_workflow_writes:0});
  return {status:"PASS_METADATA_BINDING_ONLY_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks};
}
