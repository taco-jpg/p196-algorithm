module.exports=function(I,H){
 const out=[],check=(name,value)=>out.push({name,passed:!!value}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const F=I.files,J=n=>JSON.parse(F[n]),r=F["HOSTED_RUNNER.py"],m=F["DATA_MATERIALIZER.py"],w=F["workflow/PROPOSED_WORKFLOW.yml.txt"],old=F["references/ORIGINAL_SOURCE_SEVEN_RUNNER.py"],om=F["references/ORIGINAL_DATA_MATERIALIZER.py"],ow=F["references/ORIGINAL_SOURCE_SEVEN_WORKFLOW.yml.txt"],d=J("CONTROLLER_DELTA.json");
 for(const f of I.file_pins)check("whole immutable "+f.path,typeof F[f.path]==="string"&&eq(H(F[f.path]),pin(f)));
 check("original runner authority",H(old).git_blob==="ea9b6d26a1dbc7e763289d91a26911f0757e9da3");
 check("original codec authority",H(om).git_blob==="78de1e0667b380f44bad99de1d8c727d6add5cad");
 check("ec5 remains literal",H(F["references/ORIGINAL_EC5.py"]).git_blob==="ec5b696b9d9e0b2dff76a0baf938012e611d30d9");
 function replay(s,frames){for(const f of frames){if(s.split(f.before).length-1!==(f.count??1))throw Error("forward frame "+f.label);s=s.split(f.before).join(f.after);}return s;}
 check("complete documented runner delta",replay(old,d.runner_frames)===r);
 check("complete documented codec delta",replay(om,d.materializer_frames)===m);
 check("complete documented workflow delta",replay(ow,d.workflow_frames)===w);
 function body(s,name,indent=""){const ls=s.split("\n"),i=ls.findIndex(x=>x.startsWith(indent+"def "+name+"("));if(i<0)throw Error("function absent "+name);let j=i+1;while(j<ls.length){const x=ls[j];if(x.trim()&&x.match(/^\s*/)[0].length<=indent.length&&!x.startsWith("#"))break;j++;}return ls.slice(i,j).join("\n");}
 for(const name of ["module_path","parse_queries","bind_raw","bind_file","fingerprint","safe_member","git_blob_sha1"])check("original gate function "+name,body(r,name)===body(old,name));
 for(const name of ["native_environment","stage","execute","download","fetch_source","stop_group","save","remaining","check_authorization_deadline"])check("original Run gate "+name,body(r,name,"    ")===body(old,name,"    "));
 const execute=body(r,"execute","    "),stage=body(r,"stage","    "),restore=body(r,"restore_providers","    "),fin=body(r,"finalize","    "),env=body(r,"native_environment","    ");
 const cu=J("ACCEPTED_PROVIDER_IDENTITIES_200.json"),cl=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),orig=J("ORIGINAL_PROVIDER_AUTHORITY.json").records,previous=I.original_comparison.providers;
 check("original comparison immutable",H(I.original_comparison_text).git_blob==="4601fea5ac563575c613f484c44e63678174e61d");
 check("all200 full original authority records retained",eq(orig,previous)&&orig.length===200);
 const records=new Map(orig.map(x=>[x.module,x]));
 for(const p of cu.providers){const o=records.get(p.module),c=cl.objects.find(x=>x.module===p.module);check("unchanged original authority "+p.module,!!o&&eq(pin(p.source),pin(o.source))&&eq(pin(p.object),pin(o.object))&&eq(p.imports,o.imports)&&eq(p.original_authority,o.authority)&&p.compile===0&&p.replay===0&&p.new_mathematical_credit===0&&!!c&&eq(c.admission,o.authority));}
 const outputs=J("transport/O7_ACQ_RECIPES.json").outputs,resources=J("transport/O7_ACQ_RESOURCES.json").resources,containers=J("transport/O7_ACQ_CONTAINERS.json").containers,inline=J("transport/O7_ACQ_INLINE_SOURCES.json").records,ts=J("TARGETS.json").targets;
 const seen=new Set();for(const q of outputs){const o=records.get(q.module),key=q.module+"."+q.side;check("complete original role "+key,!!o&&!seen.has(key)&&eq(pin(q.expected),pin(o[q.side]))&&q.destination===(q.side==="source"?"sources/":"lib/")+q.module.replaceAll(".","/")+(q.side==="source"?".lean":".olean")&&q.compile===0&&q.replay===0);seen.add(key);}
 check("400 exact roles111345854",seen.size===400&&outputs.reduce((n,x)=>n+x.expected.bytes,0)===111345854);
 check("62resources14containers29inline",resources.length===62&&containers.length===14&&inline.length===29);
 check("53189752payload66341978HTTP",resources.reduce((n,x)=>n+x.identity.bytes,0)===53189752&&resources.reduce((n,x)=>n+x.limits.http_response_limit_bytes,0)+65537===66341978);
 for(const q of resources){const req=q.primary_request;check("fixed original data origin "+q.resource_id,req.kind==="git_blob"?req.repository==="taco-jpg/p196-algorithm"&&req.blob===q.identity.git_blob:req.kind==="immutable_raw_url"?/^https:\/\/raw\.githubusercontent\.com\/taco-jpg\/p196-algorithm\/[0-9a-f]{40}\//.test(req.url):req.kind==="github_actions_artifact"&&req.artifact_id===17791409213&&req.original_run_id===51645671927);}
 for(const c of containers)check("complete selected original container "+c.container_id,c.selected_members.every(x=>outputs.some(q=>q.recipe.container===c.container_id&&q.recipe.member===x.member&&eq(pin(q.expected),pin(x.expected)))));
 for(const q of inline)check("literal inline "+q.inline_id,eq(H(q.text),pin(q.identity)));
 check("341 selected original archive members",containers.reduce((n,c)=>n+c.selected_members.length,0)===341);

 const graph=new Map(cu.providers.map(x=>[x.module,x.imports]));ts.forEach(t=>graph.set(t.module,t.source_imports));const visited=new Set(),active=new Set(),holes=[];let cyclic=false;function dfs(n){if(n==="Std")return;if(active.has(n)){cyclic=true;return;}if(visited.has(n))return;if(!graph.has(n)){holes.push(n);return;}active.add(n);graph.get(n).forEach(dfs);active.delete(n);visited.add(n);}ts.forEach(t=>dfs(t.module));
 check("exact202node338edge6runtime graph",!cyclic&&!holes.length&&visited.size===202&&[...graph.values()].flat().filter(x=>graph.has(x)).length===338&&[...graph.values()].flat().filter(x=>!graph.has(x)).length===6);
 check("seven original names not rewritten",cu.providers.filter(p=>!/^P196(?:\.[A-Za-z0-9_]+)+$/.test(p.module)).length===7);
 check("exact strict compilation flags",execute.includes('strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]')&&execute.includes('"-j1", "-s65536", "-DElab.async=false"'));
 const compileAt=execute.indexOf('base + "_compile"'),replayAt=execute.indexOf('base + "_default_same_object_replay"'),auditAt=execute.indexOf('base + "_full_literal_audit"');
 check("three exact stages in order",compileAt>=0&&compileAt<replayAt&&replayAt<auditAt);
 check("default checker invocation",execute.includes('[str(checker), module]'));
 check("new object immutable across replay and audit",(execute.match(/require\(fingerprint\(target\) == pin/g)||[]).length===2);
 check("accepted input objects never compiled or replayed",!restore.includes("lean4checker")&&!restore.includes('"compile"')&&!restore.includes('"default_replay"')&&restore.includes('"provider_compile_or_replay": False'));
 check("data-only helper uses isolated Python",restore.includes('[sys.executable, "-I", str(helper)')&&restore.includes('"tooling", "data_materialization"'));
 check("data deadline shares original cumulative start",restore.includes('self.start_ns + RUNNER_BUDGET_NS - FINAL_RESERVE_NS')&&restore.includes('"--started-monotonic", str(self.start_ns / 10**9)'));
 check("all restored original sources pinned",restore.includes('git_blob_sha1(source.read_bytes()) == source_pin["git_blob"]')&&restore.includes('imports == expected["imports"]'));
 check("all provider objects pinned",restore.includes('git_blob_sha1(raw) == expected["git_blob_sha1"]')&&restore.includes('got["permissions"] == expected["permissions"]'));
 check("source objects and runtime final integrity",fin.includes('"provider_source_changed:"')&&fin.includes('"provider_changed:"')&&fin.includes('"runtime_changed:"')&&fin.includes('"archived_new_object_changed:"'));
 check("partial accepted prefix requires final bindings",fin.includes('list(prefix) if final_ok else []')&&fin.includes('len(self.report.get("restored_accepted_sources", [])) == 200'));
 check("native subprocess has no artifact token",!env.includes("TOKEN")&&!env.includes("GITHUB_"));
 check("bounded original resource measurements",stage.includes('os.wait4(proc.pid, os.WNOHANG)')&&stage.includes('usage.ru_utime + usage.ru_stime > 600')&&stage.includes('"measured_wall_overrun"')&&stage.includes('"protected_input_changed"'));
 check("only original allowed axioms",r.includes('ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}')&&body(r,"parse_queries").includes("set(values) <= ALLOWED_AXIOMS"));
 check("exact ordered complete query output",body(r,"parse_queries").includes('observed == expected')&&body(r,"parse_queries").includes('"complete_type_output"'));
 const a=J("templates/ACTIVATION.template.json"),auth=body(r,"validate_owner_authorization"),va=body(r,"validate_activation");
 check("inactive no authority grants",a.enabled===false&&a.approved_preparation_commit===null&&a.current_control_review_pin===null&&a.owner_authorization.issued_at_ms===null&&a.owner_authorization.expires_at_ms===null);
 check("fresh exact publishing identity",auth.includes('os.environ.get("GITHUB_ACTOR") == "sodium-qed"')&&auth.includes('event["sender"]["id"] == 128518157')&&auth.includes('event["forced"] is False'));
 check("fresh single main child commit",auth.includes('len(commits) == 1')&&auth.includes('event["before"] == prep')&&auth.includes('commit["parents"][0]["sha"] == prep'));
 check("exact activation plus two fresh claim files",auth.includes('len(files) == 3')&&auth.includes('all(row["status"] == "added"')&&auth.includes('len(set(claim_paths)) == 2'));
 check("claim absence and unique history",auth.includes('"/" + claim_path, 65536, absent=True)')&&auth.includes('len(history) == 1 and history[0]["sha"] == head'));
 check("claims bind exact gates inputs limits and review",["current_control_review_pin","closed_manifest_pin","materializer_input_pins","source_review_blob","imported_audit_review_pin","required_leaf_actions"].every(x=>auth.includes('"'+x+'"')));
 check("no consumed-dispatch or Serotine substitution",auth.includes('"task" not in activation')&&auth.includes('["manager_consumed_dispatch_reused"] is False')&&auth.includes('["original_source_seven_dispatch_reused"] is False')&&auth.includes('claim["serotine_identity_or_fence_claimed"] is False'));
 check("no automatic rerun or bootstrap refund",va.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&auth.includes('claim["bootstrap_failure_refunds_attempt"] is False'));
 check("current coordination required",auth.includes('activation["legacy_preflight"]["current_manager_coordination"]')&&va.includes('dedup["no_other_selected_target_launch_active"] is True'));
 check("historical cost remains qualified",va.includes('prior["prior_consumed_seconds"] is None')&&va.includes('prior["unknown_historical_remainder"] == "UNQUANTIFIED"'));
 check("original limits exact",eq(a.limits,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1})&&a.runner_budget_seconds===750&&r.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&r.includes("FINAL_RESERVE_NS = 30 * 10**9"));
 check("entire clock starts at original bootstrap",body(r,"__init__","    ").includes('self.start_ns = bootstrap["started_monotonic_ns"]'));
 check("read-only workflow permissions",w.includes("actions: read\n  contents: read")&&!w.includes("actions: write")&&!w.includes("contents: write"));
 check("original14minute workflow and no cancellation",w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13")&&w.includes("timeout-minutes: 1")&&w.includes("cancel-in-progress: false"));
 check("workflow only exact activation path",w.includes("on:\n  push:\n    branches:\n      - main\n    paths:\n      - "+a.activation_path));
 check("workflow runner and own hashes bound",w.split(H(r).sha256).length-1===2&&a.approved_runner_sha256===H(r).sha256&&a.approved_workflow_sha256===H(w).sha256);
 check("official checker build semantics retained",execute.includes('"PASS_OFFICIAL_SOURCE_BUILD"')&&execute.includes('"historical_checker_binary_equality_required": False'));
 check("all1471 standard runtime files pinned",J("STANDARD_LIBRARY_PINS.json").files.length===1471&&execute.includes('len(standard_pins) == 1471'));
 check("exact existing source and audit peers retained",ts[0].source_review_passed===265&&ts[1].source_review_passed===429&&H(F["IMPORTED_AUDIT_REVIEW.json"]).git_blob==="c05ff439b51a55ed7455e3bfa7c60f07acb50220");
 check("source identities unchanged f2 c404",ts.map(t=>t.source_git_sha1).join(",")==="f2f60feaa0a192830792edc48881fdbddf318e3a,c40470295b21dbb27403674ee0d27d690726f011");
 check("imported audits unchanged929 b9",ts.map(t=>t.audit_git_sha1).join(",")==="9290758f4774058ff68770a4a5992d997a983e57,b9c365114002cabcfdbe405bda7de48c725c47c7");
 check("SourceSeven original recovered raw object used",outputs.some(q=>q.module==="Actual196FirstHitElevenReturnSourceSevenCore"&&q.side==="object"&&q.expected.git_blob==="4b564a95dace57e92ea4863b3cfca3d07eebe5d3"&&q.recipe.kind==="RAW_BYTES"));
 check("review packet has no live activation or workflow",!Object.keys(F).some(p=>p.startsWith(".github/")||p.startsWith("activations/")));
 return{schema:"p196-root95-compatible-intake-independent-control-v1",status:out.every(x=>x.passed)?"CLOSED_STATIC_CONTROL_REVIEW_NO_OBJECTION":"OBJECTION",passed:out.filter(x=>x.passed).length,failed:out.filter(x=>!x.passed).length,checks:out,counts:{providers:200,roles:400,raw_bytes:111345854,resources:62,containers:14,archive_members:341,inline_sources:29,payload_bytes:53189752,http_body_bound:66341978,nodes:202,project_edges:338,runtime_edges:6},operations:{python_executions:0,lean_executions:0,provider_compile:0,provider_replay:0,proof_source_reviews_repeated:0,native_activations:0},qualification:"Independent source/control/data review only. Original mathematical source/API265/429 and imported audit708 are reused. All transport availability and historical audit qualifications remain. Current disjoint coordination, fresh reviewed main preparation and exact new source claims are required before selection. No native result or deadline success is inferred."};
};