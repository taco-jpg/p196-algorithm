function reviewNative233(input){
 const {H,U}=new Function(input.engine+input.parser+"return{H,U};")(),inflate=new Function(input.gzip+"return gunzipExact;")();
 const checks=[],groups=[],ck=(id,ok)=>{if(!ok)throw Error(id);checks.push({id,pass:true});},same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const eqpin=(id,a,b)=>{for(const k of ["bytes","sha256","git_blob"])ck(id+"."+k,a[k]===b[k]);};
 const c=input.capsule,files={},pins={};
 ck("capsule.count54",c.members.length===54&&c.member_count===54);ck("capsule.unique54",new Set(c.members.map(m=>m.path)).size===54);
 for(const m of c.members){
  let pin;
  if(m.encoding==="utf8"){pin=H.textPin(m.body);files[m.path]=m.body;}
  else{ck(m.path+".encoding",m.encoding==="gzip_base64");const z=H.b64decode(m.body);eqpin(m.path+".compressed",{bytes:z.length,sha256:H.sha256(z),git_blob:H.gitBlob(z)},m.compressed_identity);const a=inflate(z,m.identity.bytes);pin={bytes:a.length,sha256:H.sha256(a),git_blob:H.gitBlob(a)};}
  eqpin(m.path,pin,m.identity);pins[m.path]=pin;
 }
 const get=p=>JSON.parse(files[p]),r=get("NATIVE_RESULT.json"),plan=get("NATIVE_PLAN.json"),inp=get("INPUT.json"),act=get("ACTIVATION.json");
 const srcPath="sources/P196/Direct196Nongrowth/GrowingEighteenTwelveAdjacentGuards.lean",auditPath="audit/ImportedAudit.lean",s=files[srcPath],a=files[auditPath],module="P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards";
 const ns=["nongrowing_lower_one_zero_backs_guarded_small","growing_eighteen_twelve_two_guards_impossible"],arities=[12,16],endpoints=ns.map(n=>module+"."+n);
 ck("source.exact",pins[srcPath].git_blob==="ea571c6b5974f00d620153a11fca907e62efaf7d");ck("audit.exact",pins[auditPath].git_blob==="fad55bfb415bb3bdee89bd3b9471c80c92caac8a");
 eqpin("capsule.actual",H.textPin(files["NATIVE_RESULT.json"]),c.actual);eqpin("result.source",pins[srcPath],r.source);eqpin("result.audit",pins[auditPath],r.audit);
 ck("source.literal_input",s===inp.source);ck("audit.literal_input",a===inp.audit);ck("source.Foundation_only",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");ck("source.no_holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
 const signatures=ns.map((n,i)=>{const z=U.signature(s,n);ck(n+".fullarity",z.names.length===arities[i]);ck(n+".literal_audit_type",a.includes(z.header.replace("theorem "+n,"example")));ck(n+".full_application",a.includes("exact @"+module+"."+n+" "+z.names.join(" ")));ck(n+".query",a.includes("#print axioms "+module+"."+n));return{name:n,arity:z.names.length,arguments:z.names,header:z.header};});
 ck("audit.only2examples",(a.match(/^example\b/gm)||[]).length===2);ck("source.prints0",(s.match(/^#print axioms/gm)||[]).length===0);ck("audit.prints2",(a.match(/^#print axioms/gm)||[]).length===2);
 ck("full16.False",U.signature(s,ns[1]).returnType.trim()==="False");ck("full16.strict_room",signatures[1].header.includes("(hRoom : i+1<L)"));ck("full16.both_guards",signatures[1].header.includes("s (i+1)%5=0"));ck("full12.guard",signatures[0].header.includes("(hGuard :"));
 ck("graph.2nodes1edge",plan.source_nodes===2&&plan.source_edges===1);ck("plan.expected_literal",files["NATIVE_PLAN.json"]===files["EXPECTED_NATIVE_PLAN.json"]);ck("endpoints.full",same(plan.public_endpoints,endpoints)&&same(inp.expected,endpoints)&&same(inp.compile_expected,[]));ck("arities.full",same(plan.primary_arities,arities)&&same(inp.arities,arities)&&same(c.full_arities,arities));
 eqpin("plan.source",pins[srcPath],plan.source);eqpin("plan.audit",pins[auditPath],plan.audit);eqpin("result.plan",pins["NATIVE_PLAN.json"],r.plan);eqpin("result.runner",pins["RUN_NATIVE.py"],r.runner);eqpin("result.activation",pins["ACTIVATION.json"],r.activation);
 ck("activation.exactpins",act.input_git_blob===pins["INPUT.json"].git_blob&&act.plan_git_blob===pins["NATIVE_PLAN.json"].git_blob&&act.runner_git_blob===pins["RUN_NATIVE.py"].git_blob&&act.source===pins[srcPath].git_blob&&act.audit===pins[auditPath].git_blob);
 ck("activation.authorized",act.authorized===true);ck("activation.original233request",same(inp.source_owner_request_events,[12057]));ck("independent_source229_reused",inp.peer_review_blob==="ffa9d2d22a4b7101ff9363abcde67a9ef634974c");ck("source_peer.whole",pins["references/SOURCE_PEER_REPORT.json"].git_blob==="ffa9d2d22a4b7101ff9363abcde67a9ef634974c");
 groups.push("whole54members","exactsource_audit_full12_16","originalactivation_and_plan");
 ck("native.three",r.status==="PASS"&&r.native_calls===3&&r.results.length===3);
 ck("native.kind_order",same(r.results.map(x=>x.kind),["compile","official_default_replay","full_imported_audit"]));
 ck("caps.unchanged",plan.bounds.module_active_seconds===180&&plan.bounds.module_cleanup_seconds===5&&plan.bounds.replay_seconds===30&&plan.bounds.sampled_group_rss_bytes===3221225472);
 ck("debits.zero_only_this_scope",r.charged_active_before===0&&r.charged_cleanup_before===0&&inp.global_prior_zero_not_claimed===true);
 const runtime=plan.runtime,authority=input.foundationAuthority;
 eqpin("accepted.Foundation.source",plan.support.find(x=>x.extension==="lean").destination,authority.source);
 eqpin("accepted.Foundation.object",plan.support.find(x=>x.extension==="olean").destination,authority.object);
 ck("runtime.compiler_bound",runtime.find(x=>x.role==="compiler").sha256===authority.runtime.lean_sha256);
 ck("runtime.checker_bound",runtime.find(x=>x.role==="checker").sha256===authority.runtime.checker_sha256);
 ck("runtime.three",runtime.length===3);ck("Foundation.copy3",plan.support.length===3);
 const baseline=[...plan.support.flatMap(x=>[x.origin,x.destination]),...runtime,plan.source,plan.audit];
 for(const sup of plan.support)eqpin("support_copy."+sup.extension,sup.origin,sup.destination);
 let active=r.charged_active_before,cleanup=r.charged_cleanup_before;
 const stages=[];
 for(let i=0;i<3;i++){
  const st=r.results[i],id=String(i+1).padStart(2,"0"),pre=get("attempts/"+id+"/PRELAUNCH.json"),aft=get("attempts/"+id+"/CONTEXT_AFTER.json"),process=get("attempts/"+id+"/PROCESS_OUTCOME.json"),started=get("attempts/"+id+"/STARTED.json");
  ck(id+".full_result_literal",same(st,get("attempts/"+id+"/RESULT.json")));
  ck(id+".exit_PASS",st.status==="PASS"&&st.exit_code===0&&st.limit_reason===null&&st.exception===null&&st.cleanup_error===null&&!st.kill_sent);
  ck(id+".vacant",st.group_vacancy_checked===true&&st.remaining_live_group_members.length===0&&st.remaining_group_members.length===0);
  ck(id+".resources",st.sampled_peak_group_rss_bytes<=plan.bounds.sampled_group_rss_bytes&&st.sampled_peak_group_virtual_bytes<=plan.bounds.address_space_bytes&&st.rss_sample_count>0);
  ck(id+".plan_argv",same(st.argv,plan.jobs[i].argv)&&same(pre.job,plan.jobs[i])&&st.cwd===plan.cwd&&same(st.environment,plan.environment));
  ck(id+".serial_debit",pre.spent_before===active&&pre.cleanup_before===cleanup);
  active+=st.active_seconds;cleanup+=st.cleanup_seconds;
  ck(id+".cumulative",active===st.cumulative_active_seconds&&cleanup===st.cumulative_cleanup_seconds);
  ck(id+".caps",active<=180&&cleanup<=5&&(i!==1||st.active_seconds<=30));
  for(const k of Object.keys(process))ck(id+".process."+k,same(process[k],st[k]));
  eqpin(id+".stdout",H.textPin(files["attempts/"+id+"/stdout"]),st.stdout_identity);eqpin(id+".stderr",H.textPin(files["attempts/"+id+"/stderr"]),st.stderr_identity);
  ck(id+".streams",st.stdout===files["attempts/"+id+"/stdout"]&&st.stderr===files["attempts/"+id+"/stderr"]);
  eqpin(id+".plan",pins["NATIVE_PLAN.json"],pre.plan);eqpin(id+".activation",pins["ACTIVATION.json"],pre.activation);
  ck(id+".same_task",pre.task.taskId===act.task.taskId&&pre.task.fence===act.task.fence);
  ck(id+".started",started.pid===started.pgid&&started.pid>0&&typeof started.wall_start_utc==="string");
  for(const [label,ctx]of[["before",pre.context],["after",aft.records]]){
   ck(id+"."+label+".unique",new Set(ctx.map(x=>x.identity.path)).size===ctx.length);
   for(const x of baseline){const got=ctx.find(z=>z.identity.path===x.path);ck(id+"."+label+".present."+x.path,!!got);eqpin(id+"."+label+"."+x.path,got.identity,x);}
  }
  ck(id+".context_no_error",aft.error===null);
  const relative=st.input.slice(plan.cwd.length+1);eqpin(id+".input_body",pins[relative],st.input_identity);
  for(const product of st.output_products){const rel=product.path.slice(plan.cwd.length+1);eqpin(id+".output."+rel,pins[rel],product);}
  stages.push({id,kind:st.kind,active:st.active_seconds,cleanup:st.cleanup_seconds,input:st.input_identity,products:st.output_products});
 }
 ck("totals.exact",active===r.active_seconds&&active===r.cumulative_scope_active_seconds&&cleanup===r.cleanup_seconds&&cleanup===r.cumulative_scope_cleanup_seconds);
 ck("native.no_extra_support",r.support_native_calls===0&&r.old_witness_native_calls===0&&r.source_and_audit_edits===0);
 const obj=r.results[0].output_products[0];eqpin("same_object.replay_input",obj,r.results[1].input_identity);
 for(const stage of [1,2]){const pre=get("attempts/"+String(stage+1).padStart(2,"0")+"/PRELAUNCH.json"),got=pre.context.find(x=>x.identity.path===obj.path);ck("same_object.context_present"+stage,!!got);eqpin("same_object.context"+stage,obj,got.identity);}
 ck("replay.default_only",r.results[1].argv.length===2&&r.results[1].argv[1]===module&&!r.results[1].argv.some(x=>/trust|skip|unsafe/.test(x)));
 for(const stage of [0,2])ck("strict_flags."+stage,["-j1","-DautoImplicit=false","-DwarningAsError=true","-DElab.async=false"].every(x=>r.results[stage].argv.includes(x)));
 ck("print_scope.compile0",same(r.results[0].expected_endpoints,[])&&same(r.results[0].axiom_reports,[]));
 ck("print_scope.audit2",same(r.results[2].expected_endpoints,endpoints)&&same(r.results[2].axiom_reports.map(x=>x[0]),endpoints));
 const allowed=["Classical.choice","Quot.sound","propext"];
 for(const st of r.results)ck(st.id+".axioms_standard_only",st.observed_axioms.every(x=>allowed.includes(x)));
 ck("audit.complete_axioms",same([...r.results[2].observed_axioms].sort(),allowed));
 ck("binary_four_products",r.retained_products.length===4&&c.new_binary_body_count===4);
 for(const x of r.retained_products)eqpin("retained."+x.path,pins[x.path.slice(plan.cwd.length+1)],x);
 const failed=get("MEASURED_GATE_EXECUTION.json"),gate=get("MEASURED_GATE_SUCCESSOR_EXECUTION.json"),corr=get("MEASURED_GATE_CHECKER_CORRECTION.json"),meta=get("ROOT_REGISTRY_METADATA_CORRECTION.json"),peer=get("CHECKER_INDEPENDENT_RECEIPT.json");
 eqpin("failed_gate.retained",pins["MEASURED_GATE_EXECUTION.json"],c.original_failed_data_gate);ck("failed_gate.data_only",failed.returncode===1&&failed.native_calls===0&&failed.stderr.text.includes("expected_endpoints"));
 eqpin("new_gate.retained",pins["MEASURED_GATE_SUCCESSOR_EXECUTION.json"],c.measured_gate);ck("new_gate.data_only",gate.returncode===0&&gate.native_calls===0&&gate.old_gate_reruns===0);
 eqpin("gate.same_native",gate.native_result,c.actual);eqpin("failed.same_native",failed.result,c.actual);
 ck("gate.standard_successor",gate.checker.git_blob==="dea77359fe1c8073ef6e12ec8b42fbb688eb4011"&&peer.successor===gate.checker.git_blob&&peer.checks===36&&peer.native_calls===0);
 ck("gate.literal_correction",corr.old_body===files["CHECK_ACTUAL_MEASURED_GATE.py"]&&corr.new_body===files["CHECK_ACTUAL_MEASURED_GATE_STAGE_ENDPOINTS.py"]);
 ck("gate.no_native_rerun",corr.native_calls===0&&corr.native_reexecution===false&&corr.original_gate_reexecution===false);
 ck("registry.only_wrong_event",meta.source_changed===false&&meta.audit_changed===false&&meta.input_changed===false&&meta.plan_changed===false&&meta.activation_changed===false&&meta.native_calls===0&&meta.corrected_record.owner_request_event===12057&&!Object.hasOwn(meta.corrected_record,"owner_repeat_request_event"));
 eqpin("registry.original_preserved",pins["references/OWN_REGISTRY_LOOKUP.json"],meta.original_record);
 ck("global.scope_open",r.P196==="UNDECIDED"&&r.whole_branch_closures===0&&c.whole_branch_closures===0);
 groups.push("exact_runtime_and_Foundation_copy_context","three_native_stages_and_full_logs","unreset_time_and_resource_debits","same_object_official_default_replay","literal_full_imported_audit","standard_axiom_closure","four_lossless_new_products","original_C7_failure_and_reviewed_successor","metadata_only_request_correction","conditional_scope_not_actual24");
 return{schema:"p196-root370-independent-native233-review-v1",status:"PASS_INDEPENDENT_NATIVE_ACTUAL_REVIEW",reviewer:370,source_author:388,native_executor:365,check_count:checks.length,groups,checks,signatures,source:r.source,audit:r.audit,actual:c.actual,capsule:input.capsulePin,source_peer_reused:"ffa9d2d22a4b7101ff9363abcde67a9ef634974c",native_stages:stages,active_seconds:active,cleanup_seconds:cleanup,retained_products:r.retained_products,standard_axioms:allowed,source_corrections:0,native_failures:0,original_data_gate_failures:1,source_math_reruns:0,native_calls_by_reviewer:0,accepted_binary_payload_reacquisitions:0,whole_branch_closures:0,P196:"UNDECIDED"};
}
