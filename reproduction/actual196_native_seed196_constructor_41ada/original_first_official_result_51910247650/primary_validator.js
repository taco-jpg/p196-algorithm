function validateSeed196ConstructorOfficial(i,H){
 const checks=[];const ck=(name,ok)=>checks.push({name,ok:!!ok});
 const canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const p=i.plan,r=i.receipt,v=i.invocation,q=i.report,o=i.original_compile,files=Object.fromEntries(i.records.filter(x=>x.status==="EXACT_RAW_BYTES").map(x=>[x.role,x]));
 const module="P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor",endpoints=["constructor196_facts_sound","constructor196_rules_checked","constructor196_relabel","constructor196_same_assignment"].map(x=>"Agent104.DFASafety.NativeCNF.Seed196Constructor."+x);
 ck("exact activation",i.binding.source_commit==="2351b1339e22cf19df7e11a14a06552db68531da"&&q.source_commit===i.binding.source_commit);
 ck("exact new original job",i.binding.run_id===51910247650&&i.binding.job_id===160493630714&&i.binding.attempt===1&&q.run_id===i.binding.run_id&&q.run_attempt===1);
 ck("module",r.module===module&&v.module===module&&q.module===module);
 ck("official stage and wrapper pass",r.status==="PASS"&&v.status==="PASS");
 ck("two exact stages",r.steps.length===2&&r.steps[0].stage==="official_kernel_replay"&&r.steps[1].stage==="imported_axiom_audit");
 ck("both actual exits zero",r.steps.every(x=>x.returncode===0));
 ck("checker binary",r.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 ck("compiler binary",r.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 ck("strict process bounds",r.address_space_limit_bytes===8589934592&&r.timeout_per_step===1200);
 ck("kernel exact command",r.steps[0].command.length===3&&r.steps[0].command[1]==="--verbose"&&r.steps[0].command[2]===module);
 ck("imported audit strict options",r.steps[1].command.includes("-j1")&&r.steps[1].command.includes("-DwarningAsError=true")&&r.steps[1].command.at(-1).endsWith("/Seed196Constructor/attempt_0001/AxiomAudit.lean"));
 ck("kernel raw log",H(i.kernel_log)===r.steps[0].log_sha256&&H(i.kernel_log)===files.official_kernel_log.sha256);
 ck("audit raw log",H(i.axiom_log)===r.steps[1].log_sha256&&H(i.axiom_log)===files.imported_axiom_log.sha256);
 ck("exact generated audit source",i.axiom_source==="import "+module+"\n"+endpoints.map(e=>"#print axioms "+e+"\n").join(""));
 ck("exact ordered endpoints",eq(r.endpoints,endpoints)&&Object.keys(v.ordered_axiom_audit).length===4);
 const audits=[...i.axiom_log.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)];
 const axioms={};
 ck("four exact observed endpoints",audits.length===4&&eq(audits.map(x=>x[1]),endpoints));
 for(let k=0;k<audits.length;k++){const list=audits[k][2].split(",").map(x=>x.trim()).filter(Boolean);axioms[audits[k][1]]=list;ck("standard allowed axioms "+k,list.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))&&new Set(list).size===list.length);ck("same imported ordered audit "+k,eq(v.ordered_axiom_audit[audits[k][1]],list));}
 ck("no sorryAx or errors",!i.axiom_log.includes("sorryAx")&&!i.axiom_log.includes("error:"));
 ck("31 before/after closure",Object.keys(r.before).length===31&&Object.keys(r.after).length===31);
 for(const [name,pair]of Object.entries(r.before))ck("unchanged closure:"+name,eq(r.after[name],pair));
 ck("30 accepted imports",Object.keys(p.accepted_module_pins).length===30&&q.accepted_dependencies===30&&q.target_closure===31);
 for(const [name,pair]of Object.entries(p.accepted_module_pins))ck("accepted import:"+name,eq(r.before[name],pair)&&eq(r.after[name],pair));
 ck("same original source",q.source_sha256===o.source_sha256&&q.source_sha256==="557f1c62e12dbb2dc7413dd61cdc141b9b6fcc34d63812436bb2447731b1a2e2");
 ck("same original object",q.object_sha256===o.object_sha256&&q.object_bytes===o.object_bytes&&q.object_sha256==="b60dd4eed29c794064a5e8d1e9a32a08c3db8dfff4cd80b81c4ee570a704b994"&&q.object_bytes===1417416);
 ck("target closure pair",eq(r.before[module],{source:q.source_sha256,object:q.object_sha256}));
 ck("exact frozen plan",H(i.actual_plan_raw)===v.plan_sha256&&v.plan_sha256==="c4f86569d610a2027d23cb9d46875178bed0663df4f389be0a4d90f357c70290"&&eq(JSON.parse(i.actual_plan_raw),p));
 ck("actual report receipt bindings",q.official_receipt_sha256===files.official_stage_receipt.sha256&&q.invocation_sha256===files.official_invocation.sha256&&v.official_receipt_sha256===files.official_stage_receipt.sha256);
 const root="/workspace/scratch/41adaf5a294f/",norm=k=>k.startsWith(root)?k.slice(root.length):k;
 const before={},after={};let aliases=0;
 for(const [k,sha]of Object.entries(v.protected_before)){const n=norm(k);if(n in before){aliases++;ck("alias agrees:"+k,before[n]===sha);}before[n]=sha;ck("raw protection unchanged:"+k,v.protected_after[k]===sha);}
 for(const[k,sha]of Object.entries(v.protected_after)){const n=norm(k);if(n in after)ck("after alias agrees:"+k,after[n]===sha);after[n]=sha;}
 ck("412 raw protections",Object.keys(v.protected_before).length===412&&Object.keys(v.protected_after).length===412);
 ck("352 normalized protections",Object.keys(before).length===352&&Object.keys(after).length===352&&Object.keys(p.files).length===352&&aliases===60);
 for(const[k,val]of Object.entries(p.files))ck("reviewed plan file:"+k,before[norm(k)]===val.sha256&&after[norm(k)]===val.sha256);
 ck("72 original protections",Object.keys(o.protected_inputs_before).length===72&&Object.keys(o.protected_inputs_after).length===72);
 for(const[k,sha]of Object.entries(o.protected_inputs_before))ck("original compile protection preserved:"+k,o.protected_inputs_after[k]===sha&&before[norm(k)]===sha&&after[norm(k)]===sha);
 ck("no source recompile",r.source_recompile===false&&v.source_recompile===false&&q.source_recompiles===0);
 ck("no old import compiles or replays",q.old_import_compiles===0&&q.old_proof_replays===0&&v.accepted_import_replays===0);
 ck("one same-object replay and four audits",v.official_replays===1&&v.fresh_endpoint_audits===4&&q.same_object_replays===1);
 ck("exact once-only original intake",i.binding.original_log_requests===1&&i.binding.original_artifact_reads===0&&i.binding.old_original_compile_intake_closed===true);
 return{schema:"p196-seed196-constructor-primary-official-validation-v1",all_checks_pass:checks.every(x=>x.ok),check_count:checks.length,checks,raw_protections:412,normalized_protections:352,aliases,original_protections:72,accepted_imports:30,closure:31,axioms,kernel_exit:r.steps[0].returncode,audit_exit:r.steps[1].returncode,subject_calls:0,compiler_calls:0,checker_calls:0,original_intake_calls:0,independent_FULL_acceptance:false,P196:"UNRESOLVED"};
}
