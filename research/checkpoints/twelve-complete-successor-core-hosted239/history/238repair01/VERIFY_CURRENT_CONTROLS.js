function verifyStructuralDelta238(F,B,H){
const c=[],ok=(name,pass)=>c.push({name,pass:!!pass}),same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),copy=x=>JSON.parse(JSON.stringify(x));
const d=JSON.parse(F["EXACT_CONTROLLER_DELTA.json"]),m=JSON.parse(F["EXACT_METADATA_DELTA.json"]);
for(const [name,old,now,gs]of [["runner",B.runner,F["HOSTED_RUNNER.py"],d.runner_groups],["workflow",B.workflow,F["HOSTED_WORKFLOW.yml.txt"],d.workflow_groups]]){
let s=old;for(const g of gs){ok(name+" forward occurrence:"+g.label,s.split(g.before).length-1===(g.count||1));s=s.split(g.before).join(g.after);}ok(name+" whole forward",s===now);s=now;
for(const g of [...gs].reverse()){ok(name+" inverse occurrence:"+g.label,s.split(g.after).length-1===(g.count||1));s=s.split(g.after).join(g.before);}ok(name+" whole inverse",s===old);}
ok("Six runner/eight workflow groups",d.runner_groups.length===6&&d.workflow_groups.length===8);
const at=(v,p)=>p.reduce((a,k)=>a[k],v);
function apply(v,ops,orders,inverse){v=copy(v);for(const o of inverse?[...ops].reverse():ops){const k=inverse?({add:"remove",remove:"add",replace:"replace"}[o.op]):o.op,p=o.path,x=inverse?o.before:o.after;if(!p.length){v=copy(x);continue;}const a=at(v,p.slice(0,-1)),key=p[p.length-1];if(k==="remove"){if(Array.isArray(a))a.splice(key,1);else delete a[key];}else if(k==="add"&&Array.isArray(a))a.splice(key,0,copy(x));else a[key]=copy(x);}
for(const o of orders){const x=at(v,o.path),y={};for(const k of inverse?o.before:o.after)y[k]=x[k];if(o.path.length)at(v,o.path.slice(0,-1))[o.path[o.path.length-1]]=y;else v=y;}return JSON.stringify(v,null,2)+"\n";}
const old={"CURRENT_SOURCE_AUTHORITY.json":B.old_source_authority,"BASELINE_ACTUAL_CONTROL_BINDINGS.json":B.old_baseline,"CURRENT_PREPARATION_ACCOUNTING.json":B.old_accounting,"SOURCE_IMPORT_CLOSURE.json":B.graph,"QUERY_INVENTORY.json":B.query,"PREPARATION_SCOPE.json":B.old_scope,"CURRENT_CONTROL_REVIEW.REQUIRED.json":B.old_review_req,"ACTIVATION.TEMPLATE.json":B.template,"INPUT_BINDINGS.json":B.inputs};
for(const g of m.groups){ok("Metadata old pin:"+g.path,same(H.fingerprint(old[g.path]),g.before));ok("Metadata new pin:"+g.path,same(H.fingerprint(F[g.path]),g.after));ok("Metadata whole forward:"+g.path,apply(JSON.parse(old[g.path]),g.operations,g.object_key_orders,false)===F[g.path]);ok("Metadata whole inverse:"+g.path,apply(JSON.parse(F[g.path]),g.operations,g.object_key_orders,true)===old[g.path]);}
ok("Nine metadata groups437 operations",m.groups.length===9&&m.operation_count===437);
function functions(s){const a=[...s.matchAll(/^( {0,4})def ([A-Za-z_]\w*)\(/gm)];return a.map((v,n)=>({name:v[1]+v[2],body:s.slice(v.index,a[n+1]?.index??s.length)}));}
const a=functions(B.runner),b=functions(F["HOSTED_RUNNER.py"]),norm=s=>s.replaceAll("p196-twelve-middle-successor-native238repair01-result-v1","p196-twelve-middle-successor-native238-result-v1").replaceAll("PASS_TWELVE_MIDDLE_SUCCESSOR_REPAIR01_CORE","PASS_TWELVE_MIDDLE_SUCCESSOR_CORE").replaceAll("ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY","ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY");
ok("All45 executable function chunks retained",a.length===45&&b.length===45);for(let n=0;n<a.length;n++)ok("Whole function apart from exact declared scope literals:"+a[n].name,a[n].name===b[n]?.name&&norm(b[n].body)===a[n].body);
return c;
}

function verifyBindings238(F,B,rows,H){
const c=[],ok=(name,pass)=>c.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),P=H.fingerprint,J=JSON.parse;
const i=J(F["INPUT_BINDINGS.json"]),t=J(F["ACTIVATION.TEMPLATE.json"]),g=J(F["SOURCE_IMPORT_CLOSURE.json"]),q=J(F["QUERY_INVENTORY.json"]),a=J(F["CURRENT_SOURCE_AUTHORITY.json"]),h=J(F["CLOSED_ORIGINAL238_AND_DIAGNOSTIC.json"]),cost=J(F["CURRENT_PREPARATION_ACCOUNTING.json"]),base=J(F["BASELINE_ACTUAL_CONTROL_BINDINGS.json"]),req=J(F["CURRENT_CONTROL_REVIEW.REQUIRED.json"]);
const r=F["HOSTED_RUNNER.py"],w=F["HOSTED_WORKFLOW.yml.txt"],old=J(B.inputs),ot=J(B.template),peer=J(B.peer),fi=J(B.failure_intake),di=J(B.diagnostic_intake),fc=J(B.failure_cost),dc=J(B.diagnostic_cost),targets=J(r.split("\n").find(s=>s.startsWith("TARGETS = ")).slice(10));
ok("Actual baseline exact runner/workflow",P(B.runner).git_blob_sha1==="92705c5f1f53c3faeeac2c3659faecee5c98d944"&&P(B.workflow).git_blob_sha1==="0238c016e0e81682bf8fad6719579600cd88e651");
ok("Exact pre-reset reconstructed executables",P(r).git_blob_sha1==="6a0604e6ac0427733eb2ccc94df7ef5fb431d8a3"&&P(w).git_blob_sha1==="2c41bc184db12063343ba1e17ec8a6d25fe17064");
ok("Single identical target across all current copies",targets.length===1&&eq(targets,i.ordered_targets)&&eq(t.target_order,targets.map(x=>x.module)));
ok("Exact repaired27508 source",eq(P(B.source),i.pins.source)&&targets[0].source_git_sha1==="378a74577970ac8eb16f228b08a0dbbebcf67178"&&eq(targets[0].source_pin,[27508,P(B.source).sha256]));
ok("Exact unchanged19772 full audit",eq(P(B.audit),i.pins.full_literal_audit)&&targets[0].audit_git_sha1==="f4330bd39de8c0438734f7f7e5ebaada1c809dab");
for(const kind of["source","audit"]){const s=B[kind],commands=s.split(/\r?\n/).filter(x=>x.trimStart().startsWith("#")),imports=[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);ok("Exact4 ordered "+kind+" commands",commands.length===4&&eq(commands,targets[0][kind+"_commands"]));ok("Exact "+kind+" imports",eq(imports,targets[0][kind+"_imports"]));ok("Unchanged "+kind+" query expectations",eq(targets[0][kind+"_queries"],old.ordered_targets[0][kind+"_queries"]));}
ok("Both full18/17 literals and8 total outputs",eq(q.public_arities,[18,17])&&eq(q.full_literal_arities,[18,17])&&q.ordered_outputs===8&&[...B.audit.matchAll(/^(?:theorem|example)\s+literal_/gm)].length===2);
ok("Full audit description is current",q.full_literal_gate==="Complete unchanged19772-byte audit: four ordered outputs, both full18/17 literal contracts");
ok("Exact36 provider selection/count joins",eq(i.provider_selection,old.provider_selection)&&eq(i.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
ok("Exact provider graph and sole228 import",eq(g.accepted_imports,J(B.graph).accepted_imports)&&eq(g.topological_order,J(B.graph).topological_order)&&eq(g.direct_imports,["OneEightLow111SmallSurvivorSuccessor"]));
ok("Whole manifest/identity pins unchanged",eq(i.pins.closed36,P(B.manifest))&&eq(i.pins.identity52,P(B.identity))&&eq(i.pins.closed36,old.pins.closed36)&&eq(i.pins.identity52,old.pins.identity52));
ok("36 objects52 history72 parts81937768 bytes",J(B.manifest).objects.length===36&&J(B.identity).objects.length===52&&g.encoded_parts===72&&g.total_object_bytes===81937768);
ok("All resource and restore structures unchanged",eq(i.resources,old.resources)&&eq(t.limits,ot.limits)&&eq(t.provider_restoration,ot.provider_restoration));
ok("CPU600 wall600 memory8GiB CPU1",i.resources.cpu_seconds===600&&i.resources.wall_seconds===600&&i.resources.memory_bytes===8589934592&&i.resources.cpu_count===1);
ok("Wrapper750 reserve30 outer14/13",i.runner_budget_seconds===750&&i.final_reserve_seconds===30&&i.job_minutes===14&&i.step_minutes===13);
ok("Fresh owned output and repair paths",i.proposed_root.endsWith("hosted238-repair01")&&i.proposed_workflow.includes("repair01-core.yml")&&w.includes('"p196-twelve-middle-successor-repair01-core-hosted"')&&w.includes("root.mkdir(exist_ok=False)"));
ok("Root current review alias preserved",w.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&!w.includes('"independent_review/CURRENT_CONTROL_REVIEW.json"'));
ok("Current exact executable template hashes",t.approved_runner_sha256===P(r).sha256&&t.approved_workflow_sha256===P(w).sha256);
ok("GenuineRoot120/15 exact current source receipt",a.current.main.git_blob_sha1===P(B.peer).git_blob_sha1&&peer.current_checks===120&&peer.manual_assessments===15&&peer.native_verified===false);
ok("Prior254/22 and current source-only qualifications",a.prior.comparisons===254&&a.prior.assessments===22&&a.prior.rerun===false&&a.native_admission===false&&a.performance_verified===false);
ok("Current control approval still unresolved",req.current_independent_control_peer===null&&i.authority.current_control_review===null&&t.current_control_review_pin===null&&req.source_peer_is_not_controls_review===true);
ok("Fresh actual authority remains null/disabled",t.enabled===false&&t.task===null&&t.activation_id===null&&t.approved_task_id===null&&t.approved_preparation_commit===null&&i.authority.task===null&&i.authority.grant===null&&i.authority.activation_id===null);
ok("Exact797 actor with fresh fence and expiry",eq(t.required_actual_actor,{owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null})&&r.includes('task["agentNumber"] == 797')&&r.includes('task["fence"] >= 1')&&r.includes('int(time.time() * 1000) < task["expiresAt"]'));
ok("Deduplication fresh and unchanged",eq(t.deduplication,ot.deduplication)&&t.deduplication.no_other_selected_target_launch_active===false&&t.deduplication.no_observed_selected_target_acceptance===false);
ok("Exact totals null permanent70705 unknown",cost.exact_total_seconds===null&&cost.old70705==="INTERRUPTED_UNKNOWN"&&cost.unknown_remainder==="UNQUANTIFIED"&&t.prior_accounting.prior_consumed_seconds===null&&t.prior_accounting.all_column50_seconds===null&&t.prior_accounting.all_column50_known_lower_bound_seconds===null&&i.authority.operative_ledger===null);
ok("Root8998 observation remains non-operative",cost.known_lower_bound_seconds==="8998.3083945649926"&&cost.known_lower_bound_seconds===dc.known_lower_after&&cost.current_operative_ledger===null);
for(const[name,raw,intake,p]of[["original",B.failure_receipt,fi,fi.complete_public_receipt],["diagnostic",B.diagnostic_receipt,di,di.public_receipt]])ok("Whole opaque "+name+" receipt binding",P(raw).bytes===p.bytes&&P(raw).sha256===p.sha256&&P(raw).git_blob_sha1===p.git_blob_sha1);
ok("Both complete receipts joined to exact cost events",fc.public_receipt_git===P(B.failure_receipt).git_blob_sha1&&dc.public_receipt_git===P(B.diagnostic_receipt).git_blob_sha1);
ok("625.091372214 and150.655858570 distinct already-counted charges",fc.whole_original_charge_seconds==="625.091372214"&&dc.whole_original_charge_seconds==="150.655858570"&&h.original238.counted_once&&h.diagnostic238.counted_once&&!h.original238.added_again&&!h.diagnostic238.added_again);
ok("600.030204201 and120.036284126 leaves not added",h.original238.leaf_seconds_included_not_added==="600.030204201"&&h.diagnostic238.leaf_seconds_included_not_added==="120.036284126");
ok("Exact empty original log no newline",fi.raw_original_log.bytes===0&&fi.raw_original_log.git_blob_sha1===P("").git_blob_sha1&&h.original238.replay==="UNRUN"&&h.original238.full_audit==="UNRUN");
ok("Diagnostic zero admission/no reusable object",h.diagnostic238.admission===false&&h.diagnostic238.marked_object_reuse===false&&h.diagnostic238.marker_count===36&&h.diagnostic238.expected_marker_count===41);
ok("No causal timeout localization claim",h.qualification.includes("not proof acceptance")&&h.qualification.includes("localization"));
ok("Actual baseline and521/14 old authority retained",base.head==="40980fb1f58c92ae4422e10ea3858eb9fb7751ef"&&base.run_id===52574378738&&base.comparisons===521&&base.assessments===14&&base.activation_reused===false&&base.old_suites_repeated===0);
ok("No DATA helper substituted",eq(i.approved_public_evidence_helper,old.approved_public_evidence_helper)&&i.pins.public_evidence_helper.git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df");
const map=new Map(rows.map(x=>[x.path,x]));for(const[k,p]of Object.entries(i.pins)){const x=map.get(i.pin_paths[k]);ok("Exact input origin join:"+k,!!x&&x.bytes===p.bytes&&x.sha256===p.sha256&&x.git_blob_sha1===p.git_blob_sha1);}
ok("Every362 old body identity retained via exact origin",J(B.base_index).members.every(x=>rows.some(y=>y.retained_original_path===x.path&&y.git_blob_sha1===x.git_blob_sha1&&y.sha256===x.sha256&&y.bytes===x.bytes)));
return c;
}

function verifyCurrentControls238Repair01(F,B,rows,H){
 const checks=[...verifyStructuralDelta238(F,B,H),...verifyBindings238(F,B,rows,H)];
 return {schema:"p196-sole238repair01-current-author-comparisons-v1",status:checks.every(x=>x.pass)?"PASS":"FAILED",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,old_521_suite_rerun:0,old_source_suites_rerun:0,native:0,controller:0,helper:0,provider_compile:0,provider_replay:0,raw_native_receipts_JSON_parsed:0};
}
