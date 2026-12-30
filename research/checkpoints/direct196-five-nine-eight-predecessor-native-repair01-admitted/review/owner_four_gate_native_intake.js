function intake4(d,H){
 const {prefix:p,module:mod,receipt:r,activation:a,run,evidence:e,manifest:m,source,audit,imported,source_peer,control_peer,expected}=d;
 const checks=[],queries=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(p+": "+name);},eq=(x,y)=>H.canon(x)===H.canon(y),fp=s=>H.fingerprint(s);
 const same=(x,y)=>!!x&&!!y&&x.bytes===y.bytes&&x.sha256===y.sha256;
 const ct=d.claim.contract;
 const fullpin=(p,g)=>({bytes:p[0],sha256:p[1],git_blob_sha1:g,mode:"100644"});
 const apin={source:fullpin(ct.source_pin,ct.source_git_sha1),audit:fullpin(ct.audit_pin,ct.audit_git_sha1),imported:fullpin(ct.imported_axiom_pin,ct.imported_axiom_git_sha1),source_peer:fullpin(a.current_source_review_pin,ct.source_review_blob)};
 const sourcePath=mod.replaceAll(".","/")+".lean",fullPath="audits/Earlier000FiveNineEightFlatPredecessorFullAudit.lean",importedPath="audits/Earlier000FiveNineEightFlatPredecessorImportedAxioms.lean";
 const leaf=r.stages.filter(x=>["compile","default_replay","imported_axiom_audit","full_literal_audit"].includes(x.kind)),obj=e.files.find(f=>f.role==="admitted_leaf_object");
 C("Complete original transport independently reconstructed",e.status==="PASS_COMPLETE_TRANSPORT_ONLY"&&e.checks.every(x=>x.pass));
 C("Actual successful original run and first attempt",run.conclusion==="success"&&run.status==="completed"&&run.run_attempt===1&&run.id===expected.run&&run.head_sha===expected.head);
 C("Authenticated repository actor",run.actor.login==="sodium-qed"&&String(run.actor.id)==="128518157");
 C("Receipt binds exact original run",r.github.GITHUB_SHA===expected.head&&r.github.GITHUB_RUN_ID===String(expected.run)&&r.github.GITHUB_RUN_ATTEMPT==="1"&&r.github.GITHUB_REF_NAME==="main");
 C("Exact original owner activation and claim",a.enabled===true&&r.activation_id===a.activation_id&&eq(r.owner_authorization,a.owner_authorization)&&!("task"in r)&&d.claim.activation_id===a.activation_id&&d.claim.preparation_commit===a.approved_preparation_commit&&d.claim.bootstrap_failure_refunds_attempt===false);
 C("Permanent claim pins complete ACT",same(d.claim.activation,fp(d.activation_text))&&d.claim.activation.git_blob_sha1===fp(d.activation_text).git_blob_sha1);
 C("Complete executing workflow identity",run.event==="push"&&run.path===a.workflow_path&&r.github.GITHUB_WORKFLOW_SHA===expected.head&&r.github.GITHUB_ACTOR_ID==="128518157"&&r.github.GITHUB_TRIGGERING_ACTOR==="sodium-qed");
 C("Original owner window covers native execution",BigInt(r.runner_started_unix_ns)/1000000n>=BigInt(a.owner_authorization.issued_at_ms)&&BigInt(r.terminal_observed_unix_ns)/1000000n<BigInt(a.owner_authorization.expires_at_ms));
 C("Exactly one accepted target",eq(r.accepted_modules,[mod])&&eq(r.target_order,[mod])&&r.modules.length===1&&r.modules[0].accepted===true&&r.modules[0].status==="PASS_COMPILE_DEFAULT_REPLAY_IMPORTED_AXIOMS_FULL_LITERAL_AUDIT"&&r.status==="PASS_DIRECT196_ORIGINAL598_ALL_FOUR_GATES");
 C("Exact source, imported axiom audit and full literal audit pins",eq(fp(source),apin.source)&&eq(fp(audit),apin.audit)&&eq(fp(imported),apin.imported));
 C("Complete four-gate claim and exact manifest",ct.module===mod&&ct.maximum_new_targets===1&&eq(ct.target_order,[mod])&&eq(ct.required_leaf_actions,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&eq(ct.required_leaf_actions,a.required_leaf_actions)&&eq(ct.closed_manifest_pin,a.closed_manifest_pin)&&eq(ct.closed_manifest_pin,r.closed_manifest_pin)&&fp(d.manifest_text).bytes===ct.closed_manifest_pin[0]&&fp(d.manifest_text).sha256===ct.closed_manifest_pin[1]);
 C("Genuine source and control review pins",eq(fp(source_peer),apin.source_peer)&&fp(control_peer).bytes===a.current_control_review_pin[0]&&fp(control_peer).sha256===a.current_control_review_pin[1]);
 C("No proof placeholders or custom axioms",[source,audit,imported].every(s=>!/\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s/m.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,""))));
 C("Closed selected 125-provider manifest",m.provider_count===125&&m.rows.length===125&&r.restored_accepted_objects.length===125&&new Set(m.rows.map(x=>x.module)).size===125&&new Set(r.restored_accepted_objects.map(x=>x.module)).size===125);
 C("Exact original provider byte totals",m.rows.reduce((n,x)=>n+x.raw_source.bytes,0)===1558299&&m.rows.reduce((n,x)=>n+x.raw_object.bytes,0)===102281952);
 C("All exact accepted provider source, object and authority bindings",r.restored_accepted_objects.every(x=>{const y=m.rows.find(z=>z.module===x.module);return y&&same(x,y.raw_object)&&same(x.source_identity,y.raw_source)&&x.object_git_blob===y.raw_object.git_blob&&x.source_git_blob===y.raw_source.git_blob&&eq(x.selected_record,y.selected_record)&&eq(x.original_authority,y.original_authority)&&x.source_transport_kind===y.source_transport.kind&&x.object_transport_kind===y.object_transport.kind&&x.restored_bytes_verified===true&&x.provider_executed===false;}));
 C("No accepted-provider compilation or replay",r.accepted_provider_replays_started===0&&r.accepted_provider_stage_reruns_started===0&&r.accepted_source_recompilations_started===0&&r.provider_verification_is_repeated===false&&r.provider_reconstruction_attempts===0&&r.provider_mathematical_credit===0);
 C("Runtime and all protected inputs unchanged",r.runtime_inputs===1476&&r.runtime_inputs_unchanged===true&&r.final_input_integrity_errors.length===0&&r.stages.every(s=>s.protected_unchanged&&eq(s.protected_before,s.protected_after)));
 C("Fixed resource envelope",r.limits.cpu_count===1&&r.limits.cpu_seconds===600&&r.limits.wall_seconds===600&&r.limits.memory_bytes===8589934592&&r.limits.stack_bytes===67108864&&r.limits.output_file_bytes===67108864&&r.runner_budget_seconds===750);
 C("Every controlled subprocess passed",r.stages.every(s=>s.started&&s.status==="PASS"&&s.returncode===0&&!s.timed_out&&!s.measured_cpu_overrun&&!s.measured_wall_overrun&&!s.output_limit_exceeded));
 C("Exactly four native gates in order",eq(leaf.map(x=>x.kind),["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&r.stages.length===6&&eq(r.stages.slice(0,2).map(x=>x.kind),["unpack","build_checker"]));
 C("Strict compilation flags", [leaf[0],leaf[2],leaf[3]].every(s=>s.command[0].endsWith("/toolchain/bin/lean")&&["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"].every(x=>s.command.includes(x)))&&leaf[0].command.at(-1)===sourcePath&&leaf[2].command.at(-1)===importedPath&&leaf[3].command.at(-1)===fullPath);
 C("Default same-module kernel replay",leaf[1].command.length===2&&leaf[1].command[0].endsWith("/checker/.lake/build/bin/lean4checker")&&leaf[1].command[1]===mod);
 C("Identical isolated one-thread environments",leaf.every(s=>eq(s.environment,leaf[0].environment)&&s.environment.LEAN_NUM_THREADS==="1"&&s.environment.LEAN_PATH.split(":").length===2));
 C("Compiled object matches complete exported object",same(obj,r.modules[0].compiled_object)&&obj.bytes===expected.object_bytes&&obj.git_blob_sha1===expected.object_git);
 for(const s of leaf){
   const get=suffix=>Object.entries(s.protected_before).find(([k])=>k.endsWith(suffix))?.[1];
   C(s.kind+" reviewed source and audit protected",same(get("/source/"+sourcePath),apin.source)&&same(get("/source/"+fullPath),apin.audit)&&same(get("/source/"+importedPath),apin.imported));
   if(s.kind!=="compile")C(s.kind+" same generated object protected",same(get("/objects/"+mod.replaceAll(".","/")+".olean"),obj));
   const log=e.files.find(f=>f.path===s.log.path);C(s.kind+" original complete log binding",!!log&&same(log,s.log)&&same(fp(log.content),s.log));
 }
 C("Pinned Lean 4.19.0 and official checker archives",r.downloads.some(x=>x.bytes===343842845&&x.sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe")&&r.downloads.some(x=>x.bytes===13846&&x.sha256==="232175865b9e207480425051373d50d68328aa21eeaf2c1b438f2bd686a1aa85"));
 for(const [kind,src,stage] of [["source",source,leaf[0]],["imported",imported,leaf[2]],["audit",audit,leaf[3]]]){
   const ns=[...src.matchAll(/^namespace ([A-Za-z0-9_.]+)$/gm)].at(-1)?.[1];
   const qs=[...src.matchAll(/^#(check|print axioms) ([A-Za-z0-9_.]+)$/gm)].map(x=>({kind:x[1]==="check"?"check":"axioms",name:x[2].startsWith("P196.")?x[2]:ns+"."+x[2]}));
   const log=e.files.find(f=>f.path===stage.log.path).content,events=[];
   C(kind+" exact reviewed query inventory",qs.length===(kind==="source"?expected.source_queries:expected.audit_queries)&&stage.query_outputs===qs.length&&stage.query_status==="PASS_ALL_ORDERED_QUERIES");
   C(kind+" no compiler errors or warnings",!/(^|\n).*:\d+:\d+: (error|warning):|\bPANIC\b|\bsorryAx\b/.test(log));
   let pos=-1;for(const q of qs){const marker=q.kind==="check"?q.name:"'"+q.name+"' depends on axioms: [";const at=log.indexOf(marker,pos+1);C(kind+" ordered "+q.kind+" "+q.name,at>pos);pos=at;if(q.kind==="axioms"){const tail=log.slice(at+marker.length),end=tail.indexOf("]"),axioms=tail.slice(0,end).split(",").map(x=>x.trim());C(kind+" only standard axioms "+q.name,new Set(axioms).size===axioms.length&&axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));events.push({...q,axioms});}else events.push(q);}
   C(kind+" no extra axiom query outputs",[...log.matchAll(/depends on axioms:/g)].length===qs.filter(q=>q.kind==="axioms").length);
   queries.push({kind,events,whole_log:fp(log),pretty_print_qualification:"Lean may abbreviate printed types; the entire reviewed literal statement source was compiled."});
 }
 C("Empty successful default replay output",e.files.find(f=>f.role==="default_replay_log").content==="");
 C("Full literal declaration count",r.modules[0].full_literal_declarations===expected.literal_count&&r.modules[0].source_query_count===expected.source_queries&&r.modules[0].full_audit_query_count===expected.audit_queries&&r.modules[0].imported_axiom_query_count===3&&[...audit.matchAll(/^example\b/gm)].length===13);
 C("Original whole-run charge and incomplete historical accounting",r.current_runner_charge_seconds===expected.charge&&String(r.current_runner_charge_ns)==="72048035321"&&r.prior_accounting.selected_known_lower_bound_seconds==="36.839523121"&&r.selected_known_lower_bound_seconds==="108.887558442"&&r.all_research_seconds===null&&r.prior_consumed_seconds===null&&r.unknown_historical_remainder==="UNQUANTIFIED"&&r.historical_engine_original6697_status==="FAILED_PRESERVED_EMPTYLOG_TIMEOUT"&&r.historical_engine_original30107_status==="UNKNOWN_NOT_REPEATED");
 return{schema:"p196-owner-current-four-gate-native-intake-v1",status:"PASS_ROOT_INDEPENDENT_ACTUAL_RECEIPT_AND_OUTPUT_BINDINGS",checks,counts:{checks:checks.length,failed:0,source_queries:expected.source_queries,audit_queries:expected.audit_queries,leaf_stages:4,imported_axiom_queries:3,full_literal_declarations:13,accepted_providers:expected.providers,transport_checks:e.checks.length},queries,object:Object.fromEntries(Object.entries(obj).filter(([k])=>k!=="parts")),stage_seconds:leaf.map(s=>({kind:s.kind,seconds:s.stage_elapsed_seconds})),current_charge_seconds:r.current_runner_charge_seconds,full_conjecture:"UNRESOLVED"};
}
