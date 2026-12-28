function verifyPeer(B, X, pin, treeHash) {
"use strict";
const checks=[], stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
const equal=(id,a,b)=>{const same=stable(a)===stable(b);checks.push({id,result:same?"PASS":"FAIL",actual_digest:pin(stable(a)??"undefined").sha256,expected_digest:pin(stable(b)??"undefined").sha256,...(same?{}:{actual:a,expected:b})});return same;};
const truth=(id,a)=>equal(id,!!a,true), text=sha=>{if(typeof B[sha]!=="string")throw Error("Missing ordinary text "+sha);return B[sha];}, doc=sha=>JSON.parse(text(sha));
const P=doc(X.packet),C=doc(X.config),I=doc(X.inverse),A=doc(X.API),M=doc(X.manifest),U=doc(X.custody),F=doc(X.handoff),W=doc(X.whole),AU=doc(X.author);
const S=text(P.publisher.git_blob),V=text(P.workflow.git_blob),OS=text(P.executed_baseline.publisher.git_blob),OV=text(P.executed_baseline.workflow.git_blob);
const norm=p=>({git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});
for(const [sha,t] of Object.entries(B))equal("ordinary."+sha,pin(t).git_blob,sha);
for(const row of M.payloads)equal("author.full."+row.git_blob,pin(text(row.git_blob)),norm(row));
equal("author.payload_count",M.payloads.length,33);
equal("author.payload_bytes",M.payloads.reduce((a,r)=>a+r.bytes,0),3763987);
equal("author.unique",new Set(M.payloads.map(r=>r.git_blob)).size,33);
equal("author.manifest_count",M.payload_count,33);equal("author.manifest_bytes",M.total_bytes,3763987);
equal("author.custody_manifest",norm(U.manifest),pin(text(X.manifest)));
equal("author.handoff_manifest",norm(F.manifest),pin(text(X.manifest)));
equal("author.handoff_custody",norm(F.custody),pin(text(X.custody)));
for(const[k,r]of Object.entries({packet:P,publisher:null,workflow:null,inverse:I,API:A,author:AU,whole:W})){const p=F[k];if(p)equal("handoff.pin."+k,pin(text(p.git_blob)),norm(p));}
const positions=(s,t)=>{const a=[];for(let at=0;(at=s.indexOf(t,at))>=0;at+=t.length)a.push(at);return a;};
function chain(kind,old,current,groups){
let a=old;
for(const g of groups){equal(kind+"."+g.id+".before",pin(a),norm(g.whole_before));equal(kind+"."+g.id+".positions",positions(a,g.before),g.old_positions_utf16);equal(kind+"."+g.id+".count",positions(a,g.before).length,g.count);a=a.split(g.before).join(g.after);equal(kind+"."+g.id+".after",pin(a),norm(g.whole_after));equal(kind+"."+g.id+".inverse_positions",positions(a,g.after),g.new_positions_utf16);equal(kind+"."+g.id+".inverse_count",positions(a,g.after).length,g.count);}
equal(kind+".whole_forward",a,current);
for(const g of [...groups].reverse()){equal(kind+".reverse."+g.id+".input",pin(a),norm(g.whole_after));equal(kind+".reverse."+g.id+".count",positions(a,g.after).length,g.count);a=a.split(g.after).join(g.before);equal(kind+".reverse."+g.id+".output",pin(a),norm(g.whole_before));}
equal(kind+".whole_reverse",a,old);
}
chain("publisher",OS,S,I.publisher_groups);chain("workflow",OV,V,I.workflow_groups);
equal("delta.publisher_groups",I.publisher_groups.length,10);equal("delta.publisher_regions",I.publisher_groups.reduce((a,g)=>a+g.count,0),12);
equal("delta.workflow_groups",I.workflow_groups.length,5);equal("delta.workflow_regions",I.workflow_groups.reduce((a,g)=>a+g.count,0),14);
function decls(s){const matches=[...s.matchAll(/^(class|def) ([A-Za-z_][A-Za-z0-9_]*)[^\n]*\n/gm)];return matches.map((m,i)=>{const start=m.index,end=i+1<matches.length?matches[i+1].index:s.indexOf('if __name__ == "__main__":',start);if(end<=start)throw Error("Declaration boundary");const full=s.slice(start,end);return{name:m[2],start_utf16:start,end_utf16:end,header:m[0].trimEnd(),full,pin:pin(full)};});}
const old=decls(OS),cur=decls(S);
equal("declarations.names",cur.map(x=>x.name),["NoRedirect","sha","git_blob","save","stop","request","upload_blob","download","main"]);
equal("API.old_declarations",A.complete_declarations_and_loop.top_level_before,old);equal("API.current_declarations",A.complete_declarations_and_loop.top_level_after,cur);
for(let i=0;i<cur.length;i++){equal("function."+cur[i].name+".header",cur[i].header,old[i].header);if(cur[i].name!=="main")equal("function."+cur[i].name+".complete_body",cur[i].full,old[i].full);}
function span(s,start,end){const a=s.indexOf(start),b=s.indexOf(end,a+start.length);if(a<0||b<0||s.indexOf(start,a+1)!==-1)throw Error("Ambiguous span");return s.slice(a,b);}
for(const [name,a,b]of[["flush","        def flush():","        def add("],["add","        def add(","        for aid in "]]){
const before=span(OS,a,b),after=span(S,a,b);equal("nested."+name+".whole",after,before);equal("API.nested."+name+".before",A.complete_declarations_and_loop.nested[name].before.text,before);equal("API.nested."+name+".after",A.complete_declarations_and_loop.nested[name].after.text,after);
}
const header="        for aid in (18007880848, 18006919212):\n",oldHeader="        for aid in sorted(EXPECTED):\n";
equal("order.fixed_header_count",positions(S,header).length,1);equal("order.baseline_header_count",positions(OS,oldHeader).length,1);
const loop=s=>{const m=/^        for aid in [^\n]+:\n/m.exec(s);if(!m)throw Error("Missing archive loop");const end=s.indexOf("        flush()\n        STATE.update",m.index+m[0].length);return{header:m[0].trimEnd(),body:s.slice(m.index+m[0].length,end)};};
const ol=loop(OS),cl=loop(S);equal("archive_loop.entire_body",cl.body,ol.body);equal("API.archive_body",A.complete_declarations_and_loop.archive_loop.after.body,cl.body);
equal("order.explicit_semantic_delta",P.order_change.identity_only,false);
equal("order.tuple",F.explicit_order,[18007880848,18006919212]);equal("order.config",C.acquisition_order.map(r=>r.id),F.explicit_order);
equal("order.labels",C.acquisition_order.map(r=>r.label),["original_upload_receipt","original_output"]);truth("order.differs_numeric_sort",C.acquisition_order[0].id>C.acquisition_order[1].id);
const eb=span(S,"EXPECTED = {","\nPREFIX ="),entries=[...eb.matchAll(/^\s+(\d+): \((\d+), "([0-9a-f]{64})", "([^"]+)"\),$/gm)].map(m=>({id:Number(m[1]),bytes:Number(m[2]),sha256:m[3],label:m[4]}));
equal("order.EXPECTED_records",entries,C.acquisition_order.map(({id,bytes,sha256,label})=>({id,bytes,sha256,label})));
equal("order.tuple_set",entries.map(a=>a.id).sort((a,b)=>a-b),F.explicit_order.slice().sort((a,b)=>a-b));
equal("order.no_sort_active",positions(S,"for aid in sorted(EXPECTED):").length,0);
equal("order.nonidentity_group",I.publisher_groups.filter(g=>g.id==="explicit_receipt_first_order").map(g=>({before:g.before,after:g.after,count:g.count})),[{before:oldHeader.trimEnd(),after:header.trimEnd(),count:1}]);
const mainBefore=old.at(-1).full,mainAfter=cur.at(-1).full;
let normalizedMain=mainAfter;
for(const g of [...I.publisher_groups].reverse())if(normalizedMain.includes(g.after))normalizedMain=normalizedMain.split(g.after).join(g.before);
equal("main.complete_inverse",normalizedMain,mainBefore);
const guards=[
'if not __debug__: raise RuntimeError("Python optimization is forbidden")',
'assert os.environ["GITHUB_REPOSITORY"] == REPO','assert os.environ["GITHUB_REF_NAME"] == BRANCH',
'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"','assert os.environ["GITHUB_JOB"] == "preserve"',
'TOKEN = os.environ.pop("GH_TOKEN")','assert not out.exists()','out.mkdir(mode=0o700)',
'os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})','resource.setrlimit(resource.RLIMIT_CORE, (0, 0))',
'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))',
'signal.setitimer(signal.ITIMER_REAL, 1200)','assert current["head_sha"] == STATE["publisher_commit"]',
'assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW','assert current["run_attempt"] == 1',
'assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]',
'assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1',
'assert original["status"] == "completed" and original["conclusion"] == "success"',
'assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB','assert jobs["jobs"][0]["conclusion"] == "success"',
'assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]','assert a["digest"] == "sha256:" + digest',
'assert a["workflow_run"]["id"] == ORIGINAL_RUN','assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD',
'assert len(data) <= size','assert len(data) == size and sha(data) == digest','assert response["sha"] == expected',
'assert path in ("/git/blobs", "/git/trees")','assert method == "GET" and body is None',
'assert path.startswith(("/actions/", "/git/commits/"))','assert len(data) <= 8 * 1024**2',
'assert p.scheme == "https" and p.hostname and not p.username and not p.password',
'assert path.startswith(PREFIX + "/") and path not in seen_paths','if origin.get("opaque_original_zip"): text = None',
'if pending_bytes >= 1000000 or len(pending) >= 150: flush()',
'assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED',
'assert name not in names and "\\\\" not in name and "\\0" not in name',
'assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts',
'assert rel.parts and rel.as_posix() == name.rstrip("/")',
'assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1',
'assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER','raw = z.read(info)','assert len(raw) == info.file_size',
'status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"','PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2'
];
for(let i=0;i<guards.length;i++){truth("guard."+i+".current",S.includes(guards[i]));truth("guard."+i+".baseline",OS.includes(guards[i]));}
truth("preservation.raw_before_parse",cl.body.indexOf('flush()\n            STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<cl.body.indexOf("with zipfile.ZipFile"));
truth("preservation.directory_before_guards",cl.body.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<cl.body.indexOf("assert 0 < len(infos) <= 10000"));
truth("preservation.empty_regular_allowed",S.includes("0 <= info.file_size <= MAX_MEMBER"));
truth("preservation.exact_slices_no_recompression",S.includes('"recompression": False')&&S.includes('piece = data[offset:offset + PART]'));
truth("log.no_endpoint",!S.includes('"/logs"')&&!S.includes("'/logs'"));
truth("runtime.no_subprocess",!/\b(subprocess|Popen|os\.system|eval|exec)\b/.test(S));
truth("runtime.no_lean_command",!/\b(lake|lean|leanchecker)\b/.test(S));
truth("refs.no_post",!S.includes('request("/git/refs')&&!S.includes('request("/git/commits", "POST"'));
const wfGuards=["permissions:\n  contents: write\n  actions: read","cancel-in-progress: false","runs-on: ubuntu-24.04","timeout-minutes: 30","PYTHONOPTIMIZE: '0'","PYTHONDONTWRITEBYTECODE: '1'","LEAN_NUM_THREADS: '1'","fetch-depth: 1","persist-credentials: false","sparse-checkout-cone-mode: false","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","timeout --signal=TERM --kill-after=30s 1260s","if-no-files-found: error","retention-days: 90",'test "$PUBLISH_OUTCOME" = success','test "$RECEIPT_OUTCOME" = success',"assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']","assert p.is_file() and not p.is_symlink()"];
for(let i=0;i<wfGuards.length;i++){truth("workflow.guard."+i,V.includes(wfGuards[i])&&OV.includes(wfGuards[i]));}
truth("workflow.byte_pin",V.includes("assert p.stat().st_size == "+pin(S).bytes));truth("workflow.sha_pin",V.includes(pin(S).sha256));
const sparse=/sparse-checkout: \|\n([\s\S]*?)          sparse-checkout-cone-mode: false/.exec(V);
equal("workflow.exact_sparse",sparse[1].trim().split("\n").map(s=>s.trim().replace(/^\//,"")),[P.publisher_path]);
equal("workflow.one_publisher",positions(V,"1260s python3 "+P.publisher_path).length,1);
equal("workflow.always_receipt_and_final",positions(V,"if: always()").length,2);
const T=doc(P.producer_terminal.git_blob),BT=doc(P.executed_baseline.terminal.git_blob),run=T.run,jobs=T.jobs.jobs;
for(const[k,v]of Object.entries({id:C.producer.run,head_sha:C.producer.head,head_branch:C.producer.branch,path:C.producer.workflow,run_attempt:1,status:"completed",conclusion:"success"}))equal("producer."+k,run[k],v);
equal("producer.jobs_count",jobs.length,1);equal("producer.job_id",jobs[0].id,C.producer.job);equal("producer.job_status",jobs[0].conclusion,"success");
equal("producer.artifacts_count",T.artifacts.artifacts.length,2);
for(const e of C.acquisition_order){const a=T.artifacts.artifacts.find(x=>x.id===e.id);truth("artifact."+e.id+".present",a);for(const[k,v]of Object.entries({name:e.name,size_in_bytes:e.bytes,digest:"sha256:"+e.sha256,expired:false}))equal("artifact."+e.id+"."+k,a[k],v);equal("artifact."+e.id+".run",a.workflow_run.id,C.producer.run);equal("artifact."+e.id+".head",a.workflow_run.head_sha,C.producer.head);}
for(const[k,v]of Object.entries({id:P.executed_baseline.run,head_sha:P.executed_baseline.head,run_attempt:1,status:"completed",conclusion:"success"}))equal("baseline.run."+k,BT.run[k],v);
equal("baseline.job",(BT.jobs.jobs||BT.jobs)[0].id,P.executed_baseline.job);
equal("lost_log.current",P.original_log_status,"POSSIBLY_CONSUMED_FOREVER_LOST_RESPONSE_NEVER_RETRY");
equal("lost_log.scope",doc(P.original_scope.git_blob).current_original_log_state,P.original_log_status);
truth("lost_log.historical_superseded",doc(P.original_scope.git_blob).qualification.includes("supersedes"));
equal("lost_log.guard_job",doc(P.historical_log_guard.git_blob).job,C.producer.job);
equal("future.native_acceptance",F.actual_native_admission,null);equal("future.collector",F.actual_collector_execution,null);equal("future.publication",F.actual_publication,null);
const SP=doc(P.actual_source_plan.git_blob),SA=doc(P.source_admission.git_blob),NP=doc(P.producer_native_packet.git_blob),REQ=doc(A.required101.git_blob),DEP=doc(A.source_dependency_closure.git_blob),MAP=doc(SA.actual_input.map.git_blob);
equal("scope.module",P.scope.target_order,[C.target.module]);equal("scope.endpoint_count",P.scope.endpoint_counts,[1]);equal("scope.pending",P.scope.pending_external_sources,[]);equal("scope.no_union",P.scope.input_union,false);
equal("scope.required",P.scope.required_accepted_records,101);equal("scope.logical",P.scope.logical_closure,102);equal("native.scope",NP.exact_scope,P.scope);
equal("sourceplan.modules",Object.keys(SP.modules),P.scope.target_order);equal("sourceplan.input",SP.native_input,P.scope.accepted_input);
equal("source_admission.input",SA.actual_input.native_input,P.scope.accepted_input);equal("sourceplan.pin",norm(SA.actual_source.plan),pin(text(P.actual_source_plan.git_blob)));
equal("source_admission.source",norm(SA.scope.source),pin(text(P.target_source.git_blob)));
equal("source.module_pin",SP.modules[C.target.module].sha256,P.target_source.sha256);equal("source.module_bytes",SP.modules[C.target.module].bytes,P.target_source.bytes);
equal("source.module_endpoints",SP.modules[C.target.module].endpoints,[C.target.public_endpoint]);
equal("source.map_size",Object.keys(MAP).length,623);equal("source.required_size",Object.keys(REQ.records).length,101);
equal("source.required_input",REQ.input,P.scope.accepted_input);equal("source.dependencies_count",Object.keys(DEP.original622_records).length,100);
for(const[n,r]of Object.entries(REQ.records))equal("required.complete."+n,r,MAP[n]);
for(const[n,r]of Object.entries(DEP.original622_records))equal("dependency.original_complete."+n,r,REQ.records[n]);
equal("dependency.crop_complete",DEP.accepted_crop.complete_record,MAP["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"]);
const visited=new Set(),walk=n=>{if(visited.has(n))return;visited.add(n);const r=REQ.records[n];truth("dependency.record."+n,!!r);if(r)for(const m of r.imports)if(m.startsWith("P196."))walk(m);};
for(const n of SP.modules[C.target.module].imports)walk(n);
equal("dependency.transitive_set",[...visited].sort(),Object.keys(REQ.records).sort());
equal("dependency.pending_none",DEP.pending_provider_count,0);equal("dependency.no_map_union",DEP.accepted_object_union_created,false);
const src=text(P.target_source.git_blob),type=SA.scope.public_types[0];
equal("public.source_slice",src.slice(type.start_utf16,type.end_utf16),type.source_header);equal("public.type_pin",pin(type.source_header),norm(type.statement_pin));
equal("public.API_type",A.public_type,type);equal("public.endpoint",type.endpoint,C.target.public_endpoint);
const actualImports=[...src.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
equal("source.imports",actualImports,SP.modules[C.target.module].imports);
const nativePlan=doc(X.native_plan);
equal("native.actual_source_commit",nativePlan.proof.source_commit,SA.actual_source.commit);
equal("native.actual_source_tree",nativePlan.proof.source_tree,SA.actual_source.tree);
equal("native.plan_sha",nativePlan.proof.plan_sha256,P.actual_source_plan.sha256);
equal("native.plan_bytes",nativePlan.proof.plan_bytes,P.actual_source_plan.bytes);
equal("native.actual_bundle_sha",nativePlan.proof.source_bundle.sha256,SA.actual_source.bundle.sha256);
equal("native.actual_bundle_bytes",nativePlan.proof.source_bundle.bytes,SA.actual_source.bundle.bytes);
equal("native.targets",nativePlan.proof.target_order,P.scope.target_order);
equal("native.endpoint_counts",nativePlan.proof.endpoint_counts,[1]);
const commits=X.fresh.commits;
for(const[role,sha,tr,parent]of[
["parent",C.parent.commit,C.parent.tree,null],
["candidate",F.candidate.commit,F.candidate.tree,C.parent.commit],
["closure",F.closure.commit,F.closure.tree,F.candidate.commit],
["baseline",P.executed_baseline.head,P.executed_baseline.tree,null],
["producer",P.producer.head,P.producer.tree,null]]){
equal("fresh."+role+".sha",commits[role].sha,sha);equal("fresh."+role+".tree",commits[role].tree.sha,tr);if(parent)equal("fresh."+role+".sole_parent",commits[role].parents.map(p=>p.sha),[parent]);
}
const proj=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),sorted=a=>a.map(proj).sort((a,b)=>a.path.localeCompare(b.path));
function overlay(name,d,expected){
equal(name+".root",d.tree,expected);equal(name+".overwrites",d.overwrites,[]);equal(name+".deletions",d.deletions,[]);equal(name+".same",d.same,[]);
for(const n of d.nodes){if(n.old_sha)equal(name+".old_node."+n.path,treeHash(n.old_entries),n.old_sha);equal(name+".new_node."+n.path,treeHash(n.new_entries),n.new_sha);
const old=new Map(n.old_entries.map(e=>[e.path,e])),nu=new Map(n.new_entries.map(e=>[e.path,e]));
for(const[k,e]of old){const f=nu.get(k);truth(name+".preserve_entry."+n.path+k,!!f);if(e.type!=="tree"||e.sha===f?.sha)equal(name+".unchanged_entry."+n.path+k,proj(f),proj(e));else truth(name+".child_only."+n.path+k,d.nodes.some(c=>c.path===n.path+k+"/"&&c.old_sha===e.sha&&c.new_sha===f.sha));}
}
}
overlay("candidate_overlay",X.fresh.candidate_prediction,F.candidate.tree);overlay("closure_overlay",X.fresh.closure_prediction,F.closure.tree);
equal("candidate_overlay.additions",X.fresh.candidate_prediction.additions.length,33);equal("candidate_overlay.nodes",X.fresh.candidate_prediction.nodes.length,12);
equal("closure_overlay.additions",X.fresh.closure_prediction.additions.length,4);equal("closure_overlay.nodes",X.fresh.closure_prediction.nodes.length,5);
for(const[role,res]of Object.entries(X.fresh.resolutions))for(const[p,n]of Object.entries(res.nodes))equal("fresh_node."+role+"."+p,treeHash(n.entries),n.sha);
for(const e of X.candidate_entries){const leaf=X.fresh.resolutions.candidate.leaves[e.path];equal("candidate.leaf."+e.path,proj(leaf),e);const q=X.fresh.resolutions.closure.leaves[e.path];equal("closure.preserve."+e.path,proj(q),e);}
for(const e of X.closure_entries)equal("closure.leaf."+e.path,proj(X.fresh.resolutions.closure.leaves[e.path]),e);
const base=doc(P.executed_baseline_full_binding.git_blob);
for(const r of base.deployed_controls){const l=X.fresh.resolutions.baseline.leaves[r.path];equal("baseline.deployed."+r.role,l.sha,r.pin.git_blob);equal("baseline.deployed_size."+r.role,l.size,r.pin.bytes);}
equal("producer.deployed_workflow",X.fresh.resolutions.producer.leaves[P.producer.workflow].sha,NP.selected_controls.workflow.git_blob);
for(const r of M.payloads)for(const path of r.paths){const l=X.fresh.resolutions.closure.leaves[path];truth("custody.path_exists."+path,!!l);if(l){equal("custody.path_sha."+path,l.sha,r.git_blob);equal("custody.path_size."+path,l.size,r.bytes);}}
const failures=checks.filter(x=>x.result==="FAIL");
return {schema:"p196.prefixclock-first-native-result-collector.independent-checks.v1",status:failures.length?"BLOCKED":"PASS_SOURCE_CONTROL_INPUT_TREE_AND_COMPLETE_GIT_CUSTODY_ONLY_UNINVOKED",check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,checks};
}
