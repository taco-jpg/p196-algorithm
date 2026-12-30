return function verifySibling(H,B,F,C,O,E,AB,D,old48,joins) {
const R=[],eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),ck=(name,pass)=>R.push({name,pass:!!pass}),pin=x=>H.fingerprint(x),j=p=>JSON.parse(F[p]),bj=p=>JSON.parse(B[p]),n=O.counts.selected,h=O.counts.historical;
const run=F["HOSTED_RUNNER.py"],wf=F["HOSTED_WORKFLOW.yml.txt"],d=j("EXACT_CONTROLLER_DELTA.json"),md=j("EXACT_METADATA_DELTA.json"),t=j("TARGET_SPECIFICATION.json"),I=j("INPUT_BINDINGS.json"),A=j("ACTIVATION.TEMPLATE.json"),M=j("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),HIST=j("ACCEPTED_OBJECT_IDENTITIES_"+h+".json"),G=j("SOURCE_IMPORT_CLOSURE.json"),Q=j("QUERY_INVENTORY.json"),S=j("CURRENT_SOURCE_AUTHORITY.json"),P=j("SOURCE_PEER_PUBLICATION_BINDING.json"),AC=j("CURRENT_PREPARATION_ACCOUNTING.json"),SUP=j("ACTUAL_SUPPLIER_JOINS.json");
function apply(raw,groups,reverse){for(const g of reverse?[...groups].reverse():groups){const a=reverse?g.after:g.before,b=reverse?g.before:g.after;ck((reverse?"inverse ":"forward ")+g.label,raw.split(a).length-1===g.occurrences);raw=raw.split(a).join(b);}return raw;}
ck("fifteen runner groups",d.runner_group_count===15);ck("ten workflow groups",d.workflow_group_count===10);
ck("whole runner forward",apply(B["HOSTED_RUNNER.py"],d.runner_groups,false)===run);ck("whole runner inverse",apply(run,d.runner_groups,true)===B["HOSTED_RUNNER.py"]);
ck("whole workflow forward",apply(B["HOSTED_WORKFLOW.yml.txt"],d.workflow_groups,false)===wf);ck("whole workflow inverse",apply(wf,d.workflow_groups,true)===B["HOSTED_WORKFLOW.yml.txt"]);
ck("actual baseline runner",eq(pin(B["HOSTED_RUNNER.py"]),AB.runner.pin)&&AB.runner.pin.git_blob_sha1==="cd5dc8ce3aff089082f9a3e672a65baa7c1183ce");
ck("actual baseline workflow",eq(pin(B["HOSTED_WORKFLOW.yml.txt"]),AB.workflow.pin)&&AB.workflow.pin.git_blob_sha1==="93873fc7c9128f266f414b3a9190773b04478f86");
ck("retained genuine459 control authority",AB.current_control_review.pin.git_blob_sha1==="224e95338e3df89403d164948a101b3a395d1998");
ck("runner exact target with Python None",run.includes("TARGETS = "+E.python_target_literal+"\n"));ck("input exact target",eq(I.ordered_targets,[t]));
for(const [k,path] of [["source","source/"+C.module+".lean.txt"],["audit","source/"+C.module+"Audit.lean.txt"],["peer","source_peer/CURRENT_SOURCE_REVIEW.json"]])ck("unchanged whole "+k,F[path]===C[k].raw&&eq(pin(F[path]),C[k].pin));
const cmds=x=>x.split("\n").filter(z=>/^#(?:check|print axioms) /.test(z)),imps=x=>x.split("\n").filter(z=>z.startsWith("import ")).map(z=>z.slice(7)),ns=x=>x.match(/^namespace ([^\r\n]+)$/m)[1],queries=x=>cmds(x).map(z=>[z.startsWith("#check ")?"check":"axioms",ns(x)+"."+z.replace(/^#check |^#print axioms /,"")]);
ck("source exact imports",eq(imps(C.source.raw),t.source_imports)&&eq(t.source_imports,G.direct_imports));ck("audit exact import",eq(imps(C.audit.raw),[C.module])&&eq(t.audit_imports,[C.module]));
for(const k of ["source","audit"]){ck(k+" exact commands",eq(cmds(C[k].raw),t[k+"_commands"])&&eq(Q[k+"_commands"],t[k+"_commands"]));ck(k+" exact query namespace",eq(queries(C[k].raw),t[k+"_queries"])&&eq(Q[k+"_queries"],t[k+"_queries"]));}
ck("ordered outputs",t.source_queries.length===C.arities.length*2&&t.audit_queries.length===C.arities.length*2&&Q.total_ordered_outputs===C.arities.length*4);
ck("full literal arities retained",eq(Q.public_arities,C.arities)&&eq(Q.full_literal_arities,C.arities)&&t.literal_declarations===C.arities.length);
const peer=JSON.parse(C.peer.raw),pc=peer.current_comparisons,pa=peer.proof_type_assessments||peer.manual_assessments||peer.independent_mathematical_type_assessments;
ck("genuine source comparisons reused",(typeof pc==="number"?pc:pc.passed)===C.peer_comparisons);
ck("genuine source assessments reused",(typeof pa==="number"?pa:pa.count)===C.peer_assessments);
ck("genuine peer source and full audit",eq(peer.source,C.source.pin)&&eq(peer.full_audit||peer.full_literal_audit,C.audit.pin));
ck("actual source publication bound",t.source_review_publication===C.peer_publication&&S.peer_publication===C.peer_publication&&P.commit===C.peer_publication);
ck("unavailable publication path null",t.source_review_path===null&&P.peer_path===null&&P.no_inferred_unavailable_path===true);
ck("no target admission or source rerun",S.no_current_target_native_success_claim===true&&S.source_or_scalar_suite_repeated===false&&S.original_peer_dependency_pending_observations_are_historical===true);

ck("exact engine manifest schema",M.schema==="p196-closed-accepted-object-carriers-v1");ck("complete closed manifest disabled",M.complete===true&&M.objects.length===n&&M.unresolved.length===0&&M.activation_enabled===false);
ck("complete historical count",HIST.complete===true&&HIST.objects.length===h&&HIST.unresolved.length===0);
for(let z=0;z<53;z++)ck("original historical row "+z,eq(HIST.objects[z],bj("ACCEPTED_OBJECT_IDENTITIES_53.json").objects[z]));
for(let z=0;z<37;z++)ck("original provider row "+z,eq(M.objects[z],bj("CLOSED_ACCEPTED_OBJECT_MANIFEST.json").objects[z]));
for(const [m,deps] of Object.entries(bj("SOURCE_IMPORT_CLOSURE.json").accepted_imports))ck("original import "+m,eq(M.accepted_imports[m],deps));
const selected=G.topological_order;
ck("selected count unique",selected.length===n&&new Set(selected).size===n);ck("carrier order selected",eq(M.objects.map(x=>x.module),selected));ck("target excluded",!selected.includes(C.module));
ck("graph and manifest imports",eq(M.accepted_imports,G.accepted_imports));
const seen=new Set();function visit(m){if(m==="Std"||seen.has(m))return;if(!G.accepted_imports[m])throw Error("Missing import "+m);seen.add(m);G.accepted_imports[m].forEach(visit);}G.direct_imports.forEach(visit);
ck("only reachable providers",seen.size===n&&selected.every(m=>seen.has(m)));
ck("gap-free topological order",selected.every((m,z)=>G.accepted_imports[m].every(x=>x==="Std"||selected.indexOf(x)>=0&&selected.indexOf(x)<z)));
ck("exact part sum",M.objects.reduce((s,x)=>s+x.parts.length,0)===O.parts&&G.encoded_parts===O.parts);
ck("exact raw byte sum",M.objects.reduce((s,x)=>s+x.expected_object.bytes,0)===O.bytes&&G.total_object_bytes===O.bytes);
for(const o of M.objects){const id=HIST.objects.find(x=>x.module===o.module),v=o.expected_object;ck("physical object joins "+o.module,id&&id.bytes===v.bytes&&id.sha256===v.sha256&&id.git_blob_sha1===v.git_blob_sha1);}
for(const m of G.additional_original48_modules)ck("additional original48 carrier "+m,eq(M.objects.find(x=>x.module===m),old48.objects.find(x=>x.module===m)));
for(const o of O.added_suppliers){const m=o.module,v=D[m];ck("new donor identity "+m,!!v&&eq(HIST.objects.find(x=>x.module===m),v.identity));ck("new donor carrier "+m,!!v&&eq(M.objects.find(x=>x.module===m),v.carrier));ck("new donor imports "+m,!!v&&eq(G.accepted_imports[m],v.imports));}
ck("all direct supplier authorities",eq(SUP.direct_imports,t.source_imports)&&eq(SUP.suppliers,t.source_imports.map(m=>joins[m]))&&SUP.complete===true);
ck("template and source donor joins",eq(A.current_accepted_suppliers,SUP.suppliers)&&eq(S.current_direct_suppliers,SUP.suppliers));
for(const [key,path]of Object.entries(I.pin_paths))ck("current input "+key,typeof F[path]==="string"&&eq(pin(F[path]),I.pins[key]));
ck("nineteen input bindings",Object.keys(I.pins).length===19&&Object.keys(I.pin_paths).length===19);
const ip=pin(F["ACCEPTED_OBJECT_IDENTITIES_"+h+".json"]),mp=pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
ck("runner physical byte hash",run.includes('PHYSICAL_CUSTODY = ('+ip.bytes+', "'+ip.sha256+'")'));
ck("runner physical Git",run.includes('PHYSICAL_CUSTODY_GIT = "'+ip.git_blob_sha1+'"'));
ck("workflow physical byte hash",wf.includes('assert len(custody)=='+ip.bytes+' and hashlib.sha256(custody).hexdigest()=="'+ip.sha256+'"'));
ck("two runner workflow hashes",wf.split(pin(run).sha256).length-1===2);
ck("template runner workflow hashes",A.approved_runner_sha256===pin(run).sha256&&A.approved_workflow_sha256===pin(wf).sha256);
ck("manifest historical hash",M.physical_custody_sha256===ip.sha256);
ck("template closed manifest",eq(A.closed_manifest_pin,[mp.bytes,mp.sha256]));
ck("all six count joins",eq(I.count_joins,O.counts));
for(const s of ['require(len(recorded) == '+h+' and len({row["module"] for row in recorded}) == '+h+',','require(len(SELECTED_PROVIDERS) == '+n+' and len(set(SELECTED_PROVIDERS)) == '+n+' and','require(len(carriers) == '+n+' and len({row["module"] for row in carriers}) == '+n+' and','require(len(self.provider_paths) == '+n+',','len(self.report["restored_accepted_objects"]) == '+n+')','"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": '+n+','])ck("live count "+s,run.includes(s));

ck("per-stage resource bounds unchanged",eq(A.limits,bj("ACTIVATION.TEMPLATE.json").limits)&&eq(I.resources,bj("INPUT_BINDINGS.json").resources));
ck("wrapper750 reserve30 unchanged",I.runner_budget_seconds===750&&I.final_reserve_seconds===30&&A.runner_budget_seconds===750);
ck("workflow14 step13 unchanged",I.job_minutes===14&&I.step_minutes===13&&wf.includes("timeout-minutes: 14")&&wf.includes("timeout-minutes: 13"));
ck("exact bowen797 guard",run.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&I.required_actual_actor.owner==="bowen"&&I.required_actual_actor.agentNumber===797);
ck("single-target activation exact",run.includes('activation["maximum_new_targets"] == 1')&&A.maximum_new_targets===1);
ck("single-target finalization exact",run.includes("len(admitted) == 1")&&run.split("len(admitted) == 1").length===B["HOSTED_RUNNER.py"].split("len(admitted) == 1").length);
ck("only one configured target",I.ordered_targets.length===1&&eq(A.target_order,[C.module]));
ck("disabled template",A.enabled===false&&A.no_actual_activation_created===true);
for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","required_current_control_review"])ck("null template "+k,A[k]===null);
for(const k of ["current_control_peer","approved_task_id","task","fence","expiresAt","activation_id","reviewed_preparation_commit","operative_ledger"])ck("null input "+k,I.authority[k]===null);
ck("current root review alias",I.authority.required_peer_alias===C.root+"/CURRENT_CONTROL_REVIEW.json"&&j("ROOT_ACTIVATION_REQUIREMENTS.json").current_control_review_alias===I.authority.required_peer_alias&&wf.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")'));
ck("no donor task inherited",A.required_actual_actor.task===null&&A.required_actual_actor.fence===null&&A.required_actual_actor.expiresAt===null);
ck("operative ledger null",A.prior_accounting.prior_consumed_seconds===null&&A.prior_accounting.all_column50_seconds===null&&A.prior_accounting.all_column50_known_lower_bound_seconds===null&&AC.fresh_operative_ledger===null);
ck("current frozen accounting observation",AC.known_lower_bound_seconds==="10565.3262631589926"&&AC.no_new_execution_or_cost_addition===true);
ck("already counted donor cost retained",AC.latest_actual_event.whole_wrapper_seconds==="71.892851339"&&AC.latest_actual_event.already_counted_once_by_Root===true&&AC.latest_actual_event.leaf_seconds_not_added_separately===true);
ck("already counted failed242 cost retained",AC.original242_failure_observation.whole_wrapper_seconds==="62.753494684"&&AC.original242_failure_observation.not_added_again===true);
ck("unknown70705 retained",AC.exact_total_seconds===null&&AC.old70705_status==="INTERRUPTED_UNKNOWN"&&AC.unknown_historical_remainder==="UNQUANTIFIED");
ck("zero executions",Object.values(I.execution).every(x=>x===0));
ck("actual failed baseline honesty",j("BASELINE_ACTUAL_BINDINGS.json").baseline_source_was_failed_not_admitted===true);
function block(raw,name,indent){const a=raw.split("\n"),mark=" ".repeat(indent)+"def "+name+"(",start=a.findIndex(z=>z.startsWith(mark));if(start<0)return null;let end=start+1;while(end<a.length&&!a[end].startsWith(" ".repeat(indent)+"def ")&&!(indent===0&&/^class /.test(a[end])))end++;return a.slice(start,end).join("\n");}
for(const [name,indent]of [["stage",4],["parse_queries",0],["native_environment",4],["stop_group",4],["fetch_source",4],["download",4],["check_lease",4],["emit_leaf_failure_excerpt",0],["emit_public_admitted_evidence",0]])ck("unchanged engine function "+name,block(run,name,indent)!==null&&block(run,name,indent)===block(B["HOSTED_RUNNER.py"],name,indent));
for(const key of ["shared_failure_hook","approved_public_evidence_helper","runner_http429_transport","bootstrap_retry_qualification"])ck("unchanged "+key,eq(I[key],bj("INPUT_BINDINGS.json")[key]));
ck("twelve metadata inverses",md.document_count===12&&md.all_whole_forward===true&&md.all_whole_inverse===true);
for(const x of md.documents){ck("metadata exact before "+x.path,eq(x.before,pin(B[x.before_path])));ck("metadata exact after "+x.path,eq(x.after,pin(F[x.path])));}
ck("two explicit new metadata bodies",eq(md.new_documents.map(x=>x.path),["SOURCE_PEER_PUBLICATION_BINDING.json","PREFREEZE_OBSERVATIONS.json"]));
return {schema:"p196-native"+C.id+"-author-current-data-v1",status:R.every(x=>x.pass)?"PASS_CURRENT_AUTHOR_DATA_NOT_INDEPENDENT_APPROVAL":"CURRENT_AUTHOR_FINDING",comparisons:R.length,passed:R.filter(x=>x.pass).length,failed:R.filter(x=>!x.pass),observations:R,source_or_old_suites_executed:0,native_controller_helper_provider_execution:0,ref_mutations:0};
};