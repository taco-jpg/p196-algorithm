
const checks=[];
function check(name,ok,detail=null){checks.push({name,passed:!!ok,detail});}
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const parse=s=>JSON.parse(s),pin=H.pin;
const C=I.candidate,D=I.donor,manifest=parse(C["MANIFEST.json"]),config=parse(C["CONFIG.unactivated.json"]),closed=parse(C["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),plan=parse(C["SELECTED26_DEPENDENCY_PLAN.json"]),target=parse(C["TARGETS.json"])[0],delta=parse(C["EXACT_CONTROL_DELTA.json"]),join=parse(C["JOIN_ACCEPTED1038.json"]);
const runner=C["HOSTED_RUNNER.py"],tests=C["test_receiver_context.py"],prepare=C["prepare_receiver.py"];
check("manifest disabled status",manifest.status==="UNACTIVATED_SOURCE_ONLY_PYTHON_TESTS_REQUIRED");
check("manifest exact26 one target27 nodes42 edges",manifest.provider_count===26&&manifest.target_count===1&&manifest.node_count===27&&manifest.project_edges===42);
check("manifest unique file paths",new Set(manifest.files.map(r=>r.name)).size===manifest.files.length);
for(const r of manifest.files){check("complete manifest body:"+r.name,typeof C[r.name]==="string");if(typeof C[r.name]==="string")check("exact file identity:"+r.name,equal(pin(C[r.name]),r.pin));check("safe file path:"+r.name,!r.name.startsWith("/")&&!r.name.split("/").some(x=>["",".",".."].includes(x))&&r.mode==="100644");}
check("all execution files bound",Object.keys(C).every(n=>n==="MANIFEST.json"||manifest.files.some(r=>r.name===n)));
check("no lease/owner/activation invented",config.enabled===false&&config.task===null&&config.activation_id===null&&config.approved_task_id===null&&config.required_actor.owner===null&&config.required_actor.agentNumber===null&&config.approved_preparation_commit===null&&config.approved_workflow_sha256===null&&config.current_control_review_pin===null);
check("selected runner hash",config.approved_runner_sha256===pin(runner).sha256);
check("unchanged exact resource envelope",equal(config.limits,parse(D.config).limits)&&config.runner_budget_seconds===750);
check("600s eightGiB oneCPU",config.limits.cpu_seconds===600&&config.limits.wall_seconds===600&&config.limits.memory_bytes===8589934592&&config.limits.cpu_count===1);
check("four required gates",equal(config.required_leaf_actions,["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
check("provider zero execution",equal(config.provider_restoration,{mode:"EXACT_ACCEPTED_SOURCE_AND_OBJECT_BYTES_ONLY",accepted_modules:26,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
check("unknown accounting remains null",config.prior_accounting.prior_consumed_seconds===null&&config.prior_accounting.all_research_seconds===null&&config.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
check("fresh dedup claims remain false",Object.entries(config.deduplication).every(([k,v])=>k==="frozen_native59_cohort_unchanged"?v===true:v===false));
check("literal core plan",C["SELECTED26_DEPENDENCY_PLAN.json"]===I.core_plan);
check("literal source/full/imported",C[target.source_archive_path]===I.core_source&&C[target.audit_archive_path]===I.core_full&&C[target.imported_axiom_archive_path]===I.core_imported);
check("exact original source pin",target.source_git_sha1==="bef9e986b1492d774274e3febf196b1e97e9e4a7");
check("one theorem no predicate",target.public_theorem_declarations===1&&target.predicate_declarations===0&&target.literal_declarations===1);
check("one target only",parse(C["TARGETS.json"]).length===1&&equal(config.target_order,[target.module]));
check("single theorem exact public endpoint",equal(target.source_queries,[["axioms","Direct196Overflow.BThreeThreeThreeLateExclusion.actual_three_three_three_late_impossible"]]));
for(const kind of ["source","audit","imported_axiom"]){const b=C[target[kind+"_archive_path"]],p=pin(b),commands=b.split("\n").filter(l=>l.trimStart().startsWith("#")),imports=[...b.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);check(kind+" exact identity",equal(target[kind+"_pin"],[p.bytes,p.sha256])&&target[kind+"_git_sha1"]===p.git_blob);check(kind+" exact imports/queries",equal(imports,target[kind+"_imports"])&&equal(commands,target[kind+"_commands"])&&target[kind+"_queries"].length===1);check(kind+" archival lean.txt",target[kind+"_archive_path"].endsWith(".lean.txt"));}
const T=parse(/^TARGETS = json.loads\((.*)\)$/m.exec(runner)[1]);
check("embedded target literal",equal(parse(T),[target]));
const embeddedProviders=parse(/^SELECTED_PROVIDERS = (.*)$/m.exec(runner)[1]);
check("embedded exact26 graph order",equal(embeddedProviders,closed.topological_order));
const oldClosed=parse(D.closed),coreTransport=parse(I.core_transport),oldPlan=parse(D.plan);
check("zero pending source providers",Object.keys(plan.pending_providers).length===0&&plan.pending_provider_count===0&&plan.inherited_provider_count===26);
check("exact27-node graph",Object.keys(plan.graph).length===27&&plan.node_count===27&&plan.project_import_edges===42);
check("original core transport rows literal",equal(closed.rows,coreTransport.rows));
for(const row of closed.rows){const old=oldClosed.rows.find(x=>x.module===row.module);check("whole donor route row:"+row.module,equal(old,row));check("whole original accepted record:"+row.module,equal(row.selected_record,plan.providers[row.module])&&equal(row.selected_record,oldPlan.providers[row.module]));check("original authority retained:"+row.module,equal(row.original_authority,old.original_authority)&&Object.keys(row.original_authority).length>0);check("actual custody not claimed:"+row.module,row.current_receiver_bytes_verified===false);for(const kind of ["source","object"]){const route=row[kind+"_transport"],p=row["raw_"+kind];check("selected Actions only:"+row.module+":"+kind,route.kind==="actions_artifact_member"&&route.archive==="original334_actions");check("exact raw source/object:"+row.module+":"+kind,p.bytes===plan.providers[row.module][kind].bytes&&p.sha256===plan.providers[row.module][kind].sha256&&p.git_blob===plan.providers[row.module][kind].git_blob);check("exact Actions member:"+row.module+":"+kind,route.member.length>0&&!route.member.startsWith("/")&&!route.member.split("/").some(x=>x==="..")&&equal(route.raw_pin,p));}}
check("selected26 pair count",closed.rows.length===26&&new Set(closed.rows.map(r=>r.module)).size===26);
check("selected totals461166/26342944",closed.rows.reduce((n,r)=>n+r.raw_source.bytes,0)===461166&&closed.rows.reduce((n,r)=>n+r.raw_object.bytes,0)===26342944);
check("selected category partition",equal(closed.categories,{original334_actions:26,historical_physical_carriers:0,individual_accepted_archives:0,m203_ordinary_git_files:0}));
check("retained archive metadata literal",equal(closed.archives,oldClosed.archives));
check("retained90 ancillary descriptors literal",equal(closed.physical_git_inputs,oldClosed.physical_git_inputs)&&closed.unused_transport_metadata.status==="REFERENCES_ONLY_NOT_EXECUTED");
check("actions-only guard prevents unused fetch",runner.includes('require(row[kind + "_transport"]["kind"] == "actions_artifact_member" and')&&runner.includes('"The selected26 cannot fetch an ancillary carrier or archive"'));
const archive=closed.archives.original334_actions;
check("exact original artifact17973092001",archive.artifact_id===17973092001&&archive.run_id===52100455722&&archive.bytes===472674181&&archive.sha256==="37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc");
const graph=plan.graph,order=plan.topological_order,pos=new Map(order.map((m,i)=>[m,i])),seen=new Set();
function visit(m){if(["Lean","Std"].includes(m)||seen.has(m))return;seen.add(m);for(const d of graph[m]||[])visit(d);}
visit(target.module);
check("exact target reachable closure",seen.size===27&&Object.keys(graph).every(m=>seen.has(m)));
check("exact topological set",order.length===27&&new Set(order).size===27&&order.every(m=>Object.hasOwn(graph,m)));
for(const [m,deps]of Object.entries(graph)){check("exact source import edges:"+m,equal(deps,m===target.module?target.source_imports:plan.providers[m].imports));check("topological edges:"+m,deps.every(d=>["Lean","Std"].includes(d)||pos.get(d)<pos.get(m)));}
check("topological provider subset",equal(closed.topological_order,order.filter(m=>m!==target.module)));
function applyEdits(body,edits,inverse=false){let value=body;const es=inverse?[...edits].reverse():edits;for(const e of es){const from=inverse?e.after:e.before,to=inverse?e.before:e.after;if(value.split(from).length-1!==e.occurrences)throw Error("edit occurrence:"+e.label);value=value.split(from).join(to);}return value;}
for(const row of delta.code_edits){const original=D[row.donor_key],selected=C[row.selected_path];check("exact forward:"+row.selected_path,applyEdits(original,row.edits)===selected);check("exact inverse:"+row.selected_path,applyEdits(selected,row.edits,true)===original);check("code delta pins:"+row.selected_path,equal(pin(original),row.original)&&equal(pin(selected),row.selected));}
for(const row of delta.data_changes){const original=D[row.donor_key],selected=C[row.selected_path];check("data full before/after:"+row.selected_path,row.before===original&&row.after===selected);check("data forward/inverse pins:"+row.selected_path,equal(pin(row.before),row.original)&&equal(pin(row.after),row.selected));}
function functionBody(src,name,indent){const lines=src.split("\n"),start=lines.findIndex(l=>l.startsWith(" ".repeat(indent)+"def "+name+"("));if(start<0)throw Error("function "+name);let end=start+1;for(;end<lines.length;end++){const l=lines[end];if(l.trim()&&l.search(/\S/)<=indent&&!l.trimStart().startsWith("#"))break;}return lines.slice(start,end).join("\n");}
for(const name of ["require","sha_bytes","fingerprint","bind_raw","bind_file","atomic_json","exact_write","unique_json","seconds","safe_member","git_blob_sha1","module_path","bind_identity","core_pin","parse_queries","emit_leaf_failure_excerpt","emit_public_admitted_evidence"]){check("unchanged top-level control:"+name,functionBody(D.runner,name,0)===functionBody(runner,name,0));}
for(const name of ["save","remaining","check_lease","download","native_environment","stop_group","stage","fetch_source","physical_carrier","zip_member","accepted_zip","decode_historical","restore_one","execute"]){check("unchanged executor/decoder/gates:"+name,functionBody(D.runner,name,4)===functionBody(runner,name,4));}
check("single archive token-name-only delta",functionBody(D.runner,"original_actions_archive",4).replace('"A0_ACTIONS_TOKEN"','"LATE333_ACTIONS_TOKEN"')===functionBody(runner,"original_actions_archive",4));
check("no new network/process APIs",((runner.match(/subprocess\./g)||[]).length===(D.runner.match(/subprocess\./g)||[]).length)&&((runner.match(/urllib\.request\./g)||[]).length===(D.runner.match(/urllib\.request\./g)||[]).length));
const limitsSource=/^LIMITS = \{[\s\S]*?\}/m.exec(runner)?.[0],limitsDonor=/^LIMITS = \{[\s\S]*?\}/m.exec(D.runner)?.[0];check("resource literals unchanged",typeof limitsSource==="string"&&limitsSource===limitsDonor);
const registry=parse(C["ACCEPTED1038.json"]),ledger=parse(C["CONSUMED710.json"]);
check("literal1038/710",C["ACCEPTED1038.json"]===D.registry&&C["CONSUMED710.json"]===D.ledger&&registry.length===1038&&ledger.count===710);
check("all26 external by module/source/object",closed.rows.every(r=>registry.every(q=>q.module!==r.module&&q.source?.git_blob!==r.raw_source.git_blob&&!(q.source?.sha256===r.raw_source.sha256&&q.source?.bytes===r.raw_source.bytes)&&!(q.object?.sha256===r.raw_object.sha256&&q.object?.bytes===r.raw_object.bytes))));
check("selected source absent from710",!ledger.consumed_source_ids.includes(target.source_git_sha1));
check("join exactly26 zero overlap",join.provider_count===26&&join.rows.length===26&&join.module_intersection===0&&join.source_collision_count===0&&join.object_collision_count===0&&join.selected_target_consumed===false&&join.reservation===null&&join.fresh_owner_check_required===true);
check("nine pure tests retained",(tests.match(/^    def test_/gm)||[]).length===9);
check("one-query negative fixtures correct",tests.includes('receiver.parse_queries(b"",queries)')&&tests.includes('receiver.parse_queries(raw+raw,queries)')&&!tests.includes("raw.splitlines(keepends=True)[0]"));
check("forbidden-axiom negative fixture retained",tests.includes('raw.replace(b"Quot.sound",b"sorryAx",1)'));
check("mandatory actual tests before staging",prepare.indexOf("result=subprocess.run")<prepare.indexOf('need(result.returncode==0')&&prepare.indexOf('need(result.returncode==0')<prepare.indexOf('bindings={'));
check("test failure receipt preserved",prepare.includes('"FAILED_PURE_TESTS"')&&prepare.includes('PREPARATION_TESTS.log')&&prepare.includes('PREPARATION.json'));
check("preparation/native clocks distinct",prepare.includes("PREPARATION_BOOTSTRAP.json")&&!prepare.includes('control/BOOTSTRAP.json'));
check("preparation cannot enable entry",prepare.includes('config["enabled"] is False')&&prepare.includes('config["task"] is None')&&prepare.includes('config["current_control_review_pin"] is None'));
const activationBody=functionBody(runner,"validate_activation",0);check("disabled guard precedes environment",activationBody.indexOf('activation["enabled"] is True')<activationBody.indexOf('os.environ.get("GITHUB_REPOSITORY")'));
check("source peer actual file binding",equal(config.current_source_review_pin,[pin(C["CURRENT_SOURCE_REVIEW.json"]).bytes,pin(C["CURRENT_SOURCE_REVIEW.json"]).sha256])&&target.source_review_blob===pin(C["CURRENT_SOURCE_REVIEW.json"]).git_blob&&target.source_review_packet===pin(C["source_peer/PACKET.json"]).git_blob);
const sp=parse(C["CURRENT_SOURCE_REVIEW.json"]);check("actual source peer status/selected/zero findings",sp.status===I.source_peer_expected.status&&I.source_peer_expected.failed===0&&I.source_peer_expected.source===target.source_git_sha1&&I.source_peer_expected.full===target.audit_git_sha1&&I.source_peer_expected.imported===target.imported_axiom_git_sha1);
check("whole actual core source peer pins",equal(sp.selected.core.source,pin(I.core_source))&&equal(sp.selected.core.full_audit,pin(I.core_full))&&equal(sp.selected.core.imported_audit,pin(I.core_imported))&&equal(sp.selected.core.plan,pin(I.core_plan))&&sp.actual.failed===0&&sp.findings.length===0&&sp.selected.core.providers===26&&sp.selected.core.pending===0);
check("source peer clause actual exact schema",runner.includes(I.source_peer_clause));
check("closed/config plan hash joins",config.physical_custody_sha256===pin(I.core_plan).sha256&&equal(closed.selected_plan,pin(I.core_plan))&&equal(config.closed_manifest_pin,[pin(C["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,pin(C["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
check("new control peer required",runner.includes('PASS_LATE333_CORE26_RECEIVER_CONTROL_REVIEW')&&config.current_control_review_pin===null);
check("donor peer remains qualified",parse(D.control_peer_report).status==="PASS_A0_CORE124_RECEIVER_CONTROL_REVIEW"&&parse(D.control_peer_report).failed===0);
check("no Python/native claim",manifest.tests.status==="NOT_RUN"&&manifest.tests.mandatory_before_native===true&&manifest.activation===false&&manifest.native_actions===0);
const failed=checks.filter(c=>!c.passed);
return {schema:"p196.late333.receiver.author-source-metadata-checks.v1",status:failed.length?"FAILED_SOURCE_METADATA_CHECKS":"PASS_SOURCE_METADATA_PYTHON_NATIVE_NOT_RUN",passed:checks.length-failed.length,failed:failed.length,checks,Python_tests:"NOT_RUN",native_actions:0,object_acquisitions:0,provider_replays:0,ref_actions:0};
