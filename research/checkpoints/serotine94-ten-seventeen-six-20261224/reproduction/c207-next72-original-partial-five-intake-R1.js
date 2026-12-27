function validateOriginal72(input,u,endpointRecords){
 const {bodies:B,manifest:M,ready:D,inventory:I,publication:P,parts,delta,logObjects,logText,sourceTexts,auditTexts,run,job,evidence,closure}=input;
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const ck=[],check=(name,test,evidence)=>{ck.push({name,passed:!!test,evidence});if(!test)throw Error(name);};
 const sums=B["SHA256SUMS.json"].body;
 const pinEq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const modulePath=m=>m.replaceAll(".","/");
 check("original_log_closed_once",closure.state==="CLOSED1"&&closure.endpoint_acquisitions===1&&closure.job===161198280289);
 check("native_source_run_job_attempt",run.id===52131212711&&run.run_attempt===1&&run.head_sha==="fb5f30810c10dafb6cb737ffce98d2580a8dbb58"&&job.id===161198280289&&run.status==="completed"&&job.status==="completed");
 check("actual_evidence_parent",evidence.sha==="732fe37540a6933e4cdaa01c93cb65ddce66cbc4"&&evidence.parents.length===1&&evidence.parents[0].sha===run.head_sha);
 check("whole_publication_original_status",P.source_commit===run.head_sha&&P.run_id===run.id&&P.attempt===1&&P.mathematical_acceptance===null&&P.mathematical_status==="incomplete_or_failed"&&P.status==="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH");
 check("exact73_ordinary_integrities",Object.keys(B).length===73&&Object.values(B).every(r=>u.bytes(r.raw)===r.pin.bytes&&u.sha256(r.raw)===r.pin.sha256&&u.git(r.raw)===r.pin.blob));
 const tree=new Map(delta.diffs.map(d=>[d.path,d]));
 check("actual85_add_only",delta.diffs.length===85&&delta.diffs.every(d=>d.change==="ADD"&&d.before===null));
 check("ordinary73_tree_and_publication_bindings",Object.entries(B).every(([name,r])=>{const p=P.readable_files[name],d=tree.get(r.pin.path);return p&&p.blob_sha===r.pin.blob&&pinEq(p,r.pin)&&d?.after.sha===r.pin.blob&&d.after.size===r.pin.bytes;}));
 const direct=Object.keys(B).filter(n=>sums[n]);
 check("all_direct_checksum_joins",direct.length===64&&direct.every(n=>pinEq(B[n].pin,sums[n])),direct.length);
 check("ten_part_metadata_joins",P.archive.parts.length===10&&same(parts.parts,P.archive.parts)&&parts.bytes===P.archive.bytes&&parts.sha256===P.archive.sha256&&parts.parts.every((p,i)=>p.index===i&&p.offset===parts.parts.slice(0,i).reduce((a,r)=>a+r.bytes,0)&&tree.get(p.path)?.after.sha===p.blob_sha&&tree.get(p.path).after.size===p.bytes)&&parts.parts.reduce((a,p)=>a+p.bytes,0)===P.archive.bytes);
 check("manifest_exact_original_control",same(M,B["controls/gate_manifest.json"].body));
 check("ready_exact_original_control",same(D,B["controls/dependency-carriers.json"].body));
 check("original_scope72_116_786",M.targets.length===72&&M.targets.reduce((a,t)=>a+t.endpoints.length,0)===116&&I.complete_public_interfaces.reduce((a,t)=>a+t.explicit_inputs,0)===786);
 check("all72_target_source_and_audit_member_bindings",M.targets.every(t=>pinEq(sums["target-work/sources/"+modulePath(t.module)+".lean"],t.source)&&pinEq(sums["actual-controls/"+t.audit.path],t.audit)&&pinEq(sums["actual-controls/"+t.source.path],t.source)));
 const binding=B["selected-dependency-intake.json"].body,originals=binding.module_bindings;
 check("200_original_bindings_and_no_reproof",Object.keys(originals).length===200&&binding.accepted_dependency_rebuilds===0&&binding.accepted_dependency_replays===0&&binding.replay_ledger_written===false&&D.modules.every(r=>{const b=originals[r.module];return b&&same(r.direct_imports,b.direct_imports)&&pinEq(r.source,b.source)&&pinEq(r.object,b.object)&&b.source_recompiled===false&&b.object_replayed===false;}));
 check("all400_original_source_object_members",D.modules.every(r=>pinEq(sums["target-work/sources/"+modulePath(r.module)+".lean"],r.source)&&pinEq(sums["target-work/objects/"+modulePath(r.module)+".olean"],r.object)));
 const pre=B["import-intake.json"].body,post=B["import-postcheck.json"].body;
 check("original_import_pre_post_checks",pre.status==="passed"&&post.status==="passed"&&pre.accepted_dependency_rebuilds===0&&pre.accepted_dependency_replays===0&&pre.lake_companions_created===false&&pre.replay_ledger_written===false&&post.canonical_active_tree_changed===false&&same(pre.selected_modules,post.selected_modules)&&same(pre.selected_modules,[...D.modules.map(r=>r.module)].sort())&&pre.selected_bindings_sha256===B["selected-dependency-intake.json"].pin.sha256);
 check("runtime_exact",B["runtime-identity.json"].body.files["bin/lean"]==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&B["runtime-identity.json"].body.files["lib/lean/libleanshared.so"]==="2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d");
 check("checker_exact",B["official-checker-identity.json"].body.executable_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&B["official-checker-identity.json"].body.source_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
 const accepted=M.targets.slice(0,5),names=accepted.map(t=>"acceptance-"+t.name+".json");
 check("only_five_individual_acceptances",same(Object.keys(B).filter(n=>n.startsWith("acceptance-")).sort(),[...names].sort())&&!B["acceptance.json"]);
 const auditInterfaces=[],stages=[];
 for(let i=0;i<accepted.length;i++){
  const t=accepted[i],a=B[names[i]].body;
  check(t.name+"_selected_source_audit_integrity",u.git(sourceTexts[i])===t.source.blob&&u.sha256(sourceTexts[i])===t.source.sha256&&u.bytes(sourceTexts[i])===t.source.bytes&&u.git(auditTexts[i])===t.audit.blob&&u.sha256(auditTexts[i])===t.audit.sha256&&u.bytes(auditTexts[i])===t.audit.bytes);
  check(t.name+"_individual_scope",a.status==="passed"&&a.module===t.module&&a.source_commit===run.head_sha&&String(a.run_id)===String(run.id)&&String(a.attempt)==="1"&&a.same_object_preserved===true&&a.accepted_dependency_rebuilds===0&&a.accepted_dependency_replays===0&&a.canonical_accepted_module_key===null&&a.target_lake_trace===null&&a.verification_scope==="TARGET_ONLY");
  check(t.name+"_individual_bindings",same(a.source,t.source)&&same(a.imported_audit_source,t.audit)&&same(a.endpoints,t.endpoints)&&a.original_dependency_intake_sha256===B["selected-dependency-intake.json"].pin.sha256&&same(a.official_checker,B["official-checker-identity.json"].body));
  check(t.name+"_object_audit_object_members",pinEq(a.object,sums["target-work/objects/"+modulePath(t.module)+".olean"])&&pinEq(a.audit_object,sums["target-work/audits/Audit_"+t.name+".olean"]));
  const ei=endpointRecords(t.module,sourceTexts[i],auditTexts[i]);auditInterfaces.push(...ei);
  check(t.name+"_complete_all_public_interfaces",ei.length===t.endpoints.length&&same(ei.map(x=>x.name),t.endpoints)&&ei.every(e=>I.complete_public_interfaces.some(x=>x.name===e.name&&same(x.ordered_inputs,e.ordered_inputs)&&x.complete_type===e.complete_type&&x.explicit_inputs===e.explicit_inputs)));
  check(t.name+"_standard_axioms",same(Object.keys(a.observed_axioms).sort(),[...t.endpoints].sort())&&Object.values(a.observed_axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  for(const prefix of ["compile-","official-replay-","imported-type-audit-"]){
   const name=prefix+t.name,rec=B[name+".json"].body,log=B[name+".log"],lo=logObjects.find(x=>x.stage===name),joined=lo?{...lo}:null;if(joined)delete joined.stage;
   check(name+"_original_stage",rec.status==="passed"&&rec.returncode===0&&rec.address_space_bytes===8589934592&&rec.wall_seconds_limit===1200&&rec.stack_bytes===67108864&&same(rec.cpu_affinity,[0])&&rec.elapsed_seconds<1200&&rec.log_bytes===log.pin.bytes&&rec.log_sha256===log.pin.sha256&&same(rec,joined));
   check(name+"_strict_command",prefix==="official-replay-"?rec.command.at(-1)===t.module:["-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"].every(x=>rec.command.includes(x)));
   stages.push({module:t.module,stage:prefix.slice(0,-1),receipt:B[name+".json"].pin,log:log.pin,record:rec});
  }
  check(t.name+"_six_saved_receipts_bound",Object.keys(a.actual_stage_receipts).length===6&&Object.entries(a.actual_stage_receipts).every(([name,p])=>pinEq(p,B[name]?.pin)));
 }
 const fail=M.targets[5],failure=B["compile-"+fail.name+".json"].body;
 check("sixth_only_measured_compile_failure",fail.name==="FiveSixTwoOneEightActualHistory"&&failure.status==="failed"&&failure.returncode===1&&failure.log_bytes===553&&failure.log_sha256==="4ee4f726bbb797b69d84b0ceb0da12e18c1a12717fff81d5c76add66b12040a9"&&B["compile-"+fail.name+".log"].raw.includes(":57:38: error: (deterministic) timeout at "+String.fromCharCode(96)+"whnf"+String.fromCharCode(96))&&B["compile-"+fail.name+".log"].raw.includes("maximum number of heartbeats (200000) has been reached"));
 check("no_failed_module_replay_or_audit",!B["official-replay-"+fail.name+".json"]&&!B["imported-type-audit-"+fail.name+".json"]);
 const unattempted=M.targets.slice(6);
 check("all66_unattempted",unattempted.length===66&&unattempted.every(t=>!B["compile-"+t.name+".json"]&&!B["acceptance-"+t.name+".json"]));
 const outcome=B["job-outcomes.json"].body;
 check("native_job_partial_outcome",outcome.source_commit===run.head_sha&&outcome.mathematical_acceptance_present===false&&same([...outcome.module_acceptances].sort(),[...names].sort())&&outcome.outcomes.GATE_OUTCOME==="failure"&&["BINDING_OUTCOME","PREFLIGHT_OUTCOME","INTAKE_OUTCOME","TOOLCHAIN_OUTCOME","CHECKER_OUTCOME","COLLECT_OUTCOME"].every(k=>outcome.outcomes[k]==="success"));
 check("fourteen_endpoints_105_inputs",auditInterfaces.length===14&&auditInterfaces.reduce((a,x)=>a+x.explicit_inputs,0)===105);
 return {status:"ORIGINAL_PARTIAL_FIVE_ROOT_VALIDATED",checks:ck,check_count:ck.length,all_checks_pass:true,accepted,interfaces:auditInterfaces,stages,failed:fail,unattempted,completed_modules:5,completed_endpoints:14,completed_inputs:105,global_acceptance:null,ordinary_records:73,actual_added_paths:85,opaque_payload_reads:0,accepted_dependency_rebuilds:0,accepted_dependency_replays:0,p196:"UNDECIDED"};
}
