function(input,pin){
const {texts,intake,raw,receipt,review,plan,master,target}=input,checks=[];
const ck=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
ck("all19 raw records exact",raw.pass&&raw.record_count===19&&raw.records.every(x=>x.pass));
ck("single new object only",raw.new_object_decode_count===1&&raw.accepted_dependency_object_decodes===0);
ck("original exact run",intake.run_id===51943899069&&intake.attempt===1&&receipt.run_id==="51943899069"&&receipt.run_attempt==="1");
ck("original exact source commit",receipt.source_commit===intake.source_commit&&intake.source_commit==="8352a3b32d3896c8d18762e63f964973e6988124");
ck("capture no errors",receipt.capture_errors.length===0&&receipt.validation_errors.length===0);
ck("independent564 evidence review",review.checks.passed===564&&review.checks.total===564);
ck("plan exact reviewed original",pin(texts["context/runtime-plan.json"]).blob===intake.frozen_input_authority.plan.blob&&pin(texts["context/runtime-plan.json"]).sha256===intake.frozen_input_authority.plan.sha256);
ck("source exact reviewed source",pin(texts[intake.candidate.source.path]).blob===intake.candidate.source.blob);
ck("target complete",target.status==="passed"&&target.stage==="complete"&&target.module===intake.candidate.module);
ck("target source/object original",target.source_sha256===intake.candidate.source.sha256&&target.object_sha256===intake.candidate.object.sha256);
ck("object unchanged across all original stages",target.source_unchanged&&target.object_unchanged&&target.object_unchanged_after_replay&&target.strict_object_and_replayed_object_identical);
ck("no preceding new modules for candidate",target.completed_predecessors.length===0&&Object.keys(target.predecessor_objects).length===0);
const stages=[["strict-build-0","build"],["official-same-object-replay-0","replay"],["audit-imported-endpoints-0","endpoint_audit"]];
for(const [name,key] of stages){const s=JSON.parse(texts["gate/"+name+".json"]);
ck(name+" matches target",eq(s,target[key]));
ck(name+" successful",s.exit_code===0&&s.status==="passed"&&s.wall_timeout===false);
ck(name+" exact log",pin(texts["gate/"+name+".log"]).sha256===s.log_sha256);
ck(name+" single thread",s.LEAN_NUM_THREADS==="1"&&eq(s.cpu_affinity,[0]));
ck(name+" original limits",s.cpu_limit_seconds===1200&&s.wall_limit_seconds===1210&&s.address_space_limit_bytes===8589934592);
ck(name+" same payload",s.LEAN_PATH===target.build.LEAN_PATH&&s.cwd===target.build.cwd);
}
ck("strict build warningAsError",target.build.command.includes("-DwarningAsError=true")&&target.build.command.includes("-j1"));
ck("original official checker target",target.replay.command.length===2&&target.replay.command[1]===intake.candidate.module&&target.replay.command[0].endsWith("/lean4checker/.lake/build/bin/lean4checker"));
ck("original replay empty successful log",texts["gate/official-same-object-replay-0.log"]==="");
const log=texts["gate/audit-imported-endpoints-0.log"],entries=[...log.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)];
ck("four exact printed endpoints",eq(entries.map(x=>x[1]),intake.candidate.endpoints));
for(const [name,axioms] of entries.map(x=>[x[1],x[2].split(",").map(x=>x.trim())])){ck(name+" only three standard axioms",eq(axioms,["propext","Classical.choice","Quot.sound"]));ck(name+" target axiom records exact",eq(target.axioms[name],axioms)&&eq(target.build_axioms[name],axioms));}
ck("import-only endpoint audit exact",texts["gate/AuditTarget0.lean"]==="import "+intake.candidate.module+"\n"+intake.candidate.endpoints.map(x=>"#print axioms "+x+"\n").join(""));
ck("source no proof escapes",!/\b(?:sorry|admit|axiom|unsafe)\b|native_decide/.test(texts[intake.candidate.source.path].replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
ck("original input139 retained",master.accepted_input_count===139&&master.all139_inputs_bound_to_root_registry===true&&master.all278_readonly_inputs_verified===true);
ck("original old modules not rebuilt or replayed",master.existing_modules_recompiled===false&&master.existing_modules_replayed===false&&master.census_or_solver_invocations===0);
ck("collector no proof execution",receipt.proof_tool_invocations===0&&receipt.project_helper_invocations===0&&receipt.query_invocations===0);
ck("collector no accepted binary copies",receipt.accepted_dependency_binary_copies_in_report===0);
ck("failed whole group preserved",master.status==="failed"&&eq(master.completed_targets,[intake.candidate.module])&&master.blocked_targets.length===5);
ck("whole original terminal qualification",intake.whole_original_outcome.completed_pairs===1&&intake.whole_original_outcome.printed_endpoints===4&&intake.whole_original_outcome.failed_targets.length===2&&intake.whole_original_outcome.blocked_targets===6);
return {schema:"p196-history03-root-predecessor-admission-data-v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,pass:checks.every(x=>x.pass)};
}
