function verifyU26OneNine27Bounds29(files,H){
 const rows=[],check=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b),j=p=>JSON.parse(files[p]);
 const module="SeventeenOneU26OneNine27Bounds29",s=files[module+".lean"],a=files[module+"Audit.lean"],r=j("LEAN_VERIFICATION.json"),scope=j("SOURCE_SCOPE.json"),types=j("PUBLIC_TYPES.json"),acct=j("ATTEMPT_ACCOUNTING.json");
 check("source",eq(H.fingerprint(s),r.source)&&eq(r.source,scope.source));
 check("literal_audit",eq(H.fingerprint(a),r.audit)&&eq(r.audit,scope.audit));
 check("three_passed_stages",r.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&eq(r.stages.map(x=>x.stage),["compile","official_replay","imported_audit"]));
 check("strict_limits",eq(r.limits,{memory_bytes:8589934592,cpu_seconds:60,wall_seconds:60,cpus:1,stack_bytes:67108864}));
 check("pinned_foundation",r.foundation.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
 check("pinned_compiler_checker",r.runtime.compiler.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&r.runtime.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 for(const x of r.stages){check(x.stage+"_pass",x.returncode===0&&!x.timed_out&&x.seconds<60);check(x.stage+"_log",H.fingerprint(files[x.log]).sha256===x.log_sha256);check(x.stage+"_same_object",eq(x.object,r.object));check(x.stage+"_imports_unchanged",x.dependency_objects_unchanged&&x.foundation_sha256_after===r.foundation.sha256);const m=j(x.stage+".resource.json");check(x.stage+"_measured",eq(m,x.resource_evidence)&&eq(m.memory,[8589934592,8589934592])&&eq(m.cpu,[60,60])&&eq(m.stack,[67108864,67108864])&&m.affinity.length===1&&eq(H.fingerprint(files[x.stage+".resource.json"]),x.resource_evidence_binding));}
 check("replay_empty",files["official_replay.log"]==="");
 const axioms=[...files["compile.log"].matchAll(/depends on axioms: \[([^\]]*)\]/g)].map(x=>x[1].split(",").map(x=>x.trim()).filter(Boolean));
 check("two_axiom_reports",axioms.length===2&&axioms.every(x=>x.every(y=>["propext","Classical.choice","Quot.sound"].includes(y))));
 check("literal_same_axioms",files["compile.log"]===files["imported_audit.log"]);
 check("two_publics",types.public_declarations.length===2&&eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),types.public_declarations.map(x=>x.name)));
 for(const t of types.public_declarations){const start=s.indexOf("theorem "+t.name)+("theorem "+t.name).length;check("full_type_"+t.name,s.slice(start,s.indexOf(" := by",start))===t.complete_literal_type&&a.includes("example"+t.complete_literal_type+" :=")&&H.fingerprint(t.complete_literal_type).sha256===t.type_sha256);}
 check("no_holes",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(s+"\n"+a));
 check("three_processes_no_repeats",acct.actual_process_count===3&&acct.actual_compile_count===1&&acct.actual_official_replay_count===1&&acct.actual_imported_audit_count===1&&acct.failed_attempts.length===0&&acct.passed_stage_reruns===0);
 check("exact_cost",acct.total_process_seconds===r.stages.reduce((n,x)=>n+x.seconds,0));
 check("no_native_original_calls",acct.original_provider_requests===0&&acct.compact_decoder_invocations===0&&acct.native_controller_invocations===0);
 check("eleven_pinned_imports",Object.keys(j("DEPENDENCY_BINDINGS.json")).length===11);
 const enc=j("OBJECT_ENCODING.json");check("object_encoding",eq(enc.raw,r.object)&&eq(enc.raw,scope.object)&&enc.round_trip_byte_exact&&enc.gzip_mtime===0&&enc.raw_binary_not_duplicated_in_Git_packet);
 check("bounded_conditional_scope",scope.conditional_only&&scope.no_branch_exclusion&&scope.no_realizability_claim&&scope.no_uniform_induction_claim&&scope.accepted_global_pool_change===0&&scope.P196==="UNDECIDED");
 check("frozen_original_consumer",scope.full_original196_consumer_unchanged==="7c1a23a693efdad11ccfd6cdf89511c6a726f5b9"&&r.full_project_endpoint_compiled===false);
 const p=j("PROVIDER_BINDINGS.json"),rb=j("reference/PARENT_SOURCE_READBACK.json");
 check("exact_parent_candidate",p.candidate==="9baf4ec45c7bb45904951685e3fff764090b900b"&&p.readback==="097f33f409679cc5718b59850ac71574ac18a6fa"&&rb.candidate.commit===p.candidate&&rb.status==="PASS_WHOLE_CHECKED_COMPONENT_PUBLICATION_READBACK");
 for(const[n,pin]of Object.entries(p.local_copies))check("parent_whole_"+n,eq(H.fingerprint(files["reference/"+n]),pin));
 check("parent_object_exact",j("DEPENDENCY_BINDINGS.json")["/workspace/scratch/audit-seventeen-one-nine-nine-u26-one-0001/SeventeenOneU26OneForward27.olean"]===p.parent_object.sha256);
 check("no_parent_suite_rerun",p.old_72_data_checks_rerun===false&&p.old_successful_Lean_stages_rerun===false);
 return {schema:1,status:rows.every(x=>x.pass)?"PASS_CURRENT_COMPONENT_DATA":"FAIL_CURRENT_COMPONENT_DATA",checks:rows.length,failures:rows.filter(x=>!x.pass).length,rows,qualification:"Only saved outputs and exact current bytes are checked. No Lean/native/old-proof execution occurs in this DATA function."};
}
