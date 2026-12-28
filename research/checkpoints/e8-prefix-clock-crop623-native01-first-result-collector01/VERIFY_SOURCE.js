function verifyCollector(x, pin, treeHash) {
"use strict";
const checks=[],stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
const eq=(id,a,b)=>{const pass=stable(a)===stable(b);checks.push({id,status:pass?"PASS":"FAIL",...(pass?{}:{actual:a,expected:b})});return pass;};
const has=(id,t)=>eq(id,!!t,true), c=x.config, s=x.source, w=x.workflow;
const inverse=x.inverse;
function replay(text,groups,reverse){let current=text;const gs=reverse?[...groups].reverse():groups;for(const g of gs){const a=reverse?g.after:g.before,b=reverse?g.before:g.after;eq((reverse?"inverse.":"forward.")+g.id+".count",current.split(a).length-1,g.count);eq((reverse?"inverse.":"forward.")+g.id+".input_pin",pin(current),reverse?g.whole_after:g.whole_before);current=current.split(a).join(b);eq((reverse?"inverse.":"forward.")+g.id+".output_pin",pin(current),reverse?g.whole_before:g.whole_after);}return current;}
eq("publisher.forward",replay(x.baselineSource,inverse.publisher_groups,false),s);
eq("publisher.reverse",replay(s,inverse.publisher_groups,true),x.baselineSource);
eq("workflow.forward",replay(x.baselineWorkflow,inverse.workflow_groups,false),w);
eq("workflow.reverse",replay(w,inverse.workflow_groups,true),x.baselineWorkflow);
function declarations(text){const ms=[...text.matchAll(/^(?:class|def)\s+([A-Za-z_][A-Za-z0-9_]*)[^\n]*\n/gm)],out=[];for(let i=0;i<ms.length;i++){const start=ms[i].index,end=i+1<ms.length?ms[i+1].index:text.indexOf('if __name__ == "__main__":');if(end<start)throw Error("Declaration boundary");const full=text.slice(start,end);out.push({name:ms[i][1],start_utf16:start,end_utf16:end,header:ms[i][0].trimEnd(),full,pin:pin(full)});}return out;}
const oldDecl=declarations(x.baselineSource),newDecl=declarations(s);
eq("declarations.names",newDecl.map(a=>a.name),oldDecl.map(a=>a.name));
eq("declarations.total",newDecl.length,9);
const generic=[];
for(let i=0;i<newDecl.length;i++){eq("declaration."+newDecl[i].name+".header",newDecl[i].header,oldDecl[i].header);if(newDecl[i].name!=="main"){eq("declaration."+newDecl[i].name+".full",newDecl[i].full,oldDecl[i].full);generic.push({name:newDecl[i].name,before:oldDecl[i],after:newDecl[i]});}}
eq("generic.count",generic.length,8);
function block(text,start,end){const a=text.indexOf(start),b=text.indexOf(end,a+start.length);if(a<0||b<a||text.indexOf(start,a+1)>=0)throw Error("Nonunique block");return{start_utf16:a,end_utf16:b,text:text.slice(a,b),pin:pin(text.slice(a,b))};}
const oldFlush=block(x.baselineSource,"        def flush():","        def add("),newFlush=block(s,"        def flush():","        def add(");
const oldAdd=block(x.baselineSource,"        def add(","        for aid in "),newAdd=block(s,"        def add(","        for aid in ");
eq("nested.flush.full",newFlush.text,oldFlush.text);eq("nested.add.full",newAdd.text,oldAdd.text);
function loop(text){const header=/^        for aid in [^\n]+:\n/m.exec(text);if(!header)throw Error("Loop header");const start=header.index+header[0].length,end=text.indexOf("        flush()\n        STATE.update",start);if(end<0)throw Error("Loop end");return{header:header[0].trimEnd(),start_utf16:start,end_utf16:end,body:text.slice(start,end),pin:pin(text.slice(start,end))};}
const oldLoop=loop(x.baselineSource),newLoop=loop(s);
eq("archive.full_body_unchanged",newLoop.body,oldLoop.body);
eq("archive.old_header",oldLoop.header,"        for aid in sorted(EXPECTED):");
eq("archive.new_header",newLoop.header,"        for aid in (18007880848, 18006919212):");
const pair=c.acquisition_order;
eq("order.exact",[pair[0].id,pair[1].id],[18007880848,18006919212]);
eq("order.receipt_then_data",pair.map(a=>a.label),["original_upload_receipt","original_output"]);
has("order.receipt_id_greater",pair[0].id>pair[1].id);
const expectedBlock=block(s,"EXPECTED = {","\nPREFIX =").text;
const parsed=[...expectedBlock.matchAll(/^\s+(\d+): \((\d+), "([0-9a-f]{64})", "([^"]+)"\),$/gm)].map(m=>({id:Number(m[1]),bytes:Number(m[2]),sha256:m[3],label:m[4]}));
eq("EXPECTED.complete_records",parsed,pair.map(({id,bytes,sha256,label})=>({id,bytes,sha256,label})));
eq("EXPECTED.two_unique",new Set(parsed.map(a=>a.id)).size,2);
for(const line of[
'REPO = "'+c.repository+'"','BRANCH = "'+c.branch+'"','WORKFLOW = "'+c.workflow_path+'"',
"ORIGINAL_RUN = "+c.producer.run,"ORIGINAL_JOB = "+c.producer.job,'ORIGINAL_HEAD = "'+c.producer.head+'"',
'PREFIX = "'+c.original_prefix+'"',
'assert original["head_branch"] == "'+c.producer.branch+'"',
'assert original["path"] == "'+c.producer.workflow+'"'
])has("fixed."+line,s.includes(line));
for(const line of[
'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"',
'assert os.environ["GITHUB_JOB"] == "preserve"','assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
'assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1',
'assert original["status"] == "completed" and original["conclusion"] == "success"',
'assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB',
'assert jobs["jobs"][0]["conclusion"] == "success"',
'assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]',
'assert a["digest"] == "sha256:" + digest','assert a["workflow_run"]["id"] == ORIGINAL_RUN',
'assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD',
'assert path in ("/git/blobs", "/git/trees")',
'assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED',
'assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER',
'assert len(raw) == info.file_size','assert len(data) == size and sha(data) == digest',
'PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2',
'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))',
'resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)',
'status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"'
])has("unchanged_guard."+line,s.includes(line)&&x.baselineSource.includes(line));
has("publisher.no_log_endpoint",!s.includes('"/logs"')&&!s.includes("'/logs'"));
has("publisher.no_external_process",!/\b(subprocess|Popen|os\.system)\b/.test(s));
has("publisher.no_commit_or_ref_endpoint",!s.includes('request("/git/refs')&&!s.includes('request("/git/commits", "POST"'));
has("archive.raw_flush_before_zip",newLoop.body.indexOf('flush()\n            STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<newLoop.body.indexOf("with zipfile.ZipFile"));
has("archive.directory_telemetry_before_guards",newLoop.body.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<newLoop.body.indexOf("assert 0 < len(infos) <= 10000"));
for(const token of[
"fetch-depth: 1","persist-credentials: false","sparse-checkout-cone-mode: false",
"cancel-in-progress: false","timeout-minutes: 30","timeout --signal=TERM --kill-after=30s 1260s",
"PYTHONOPTIMIZE: '0'","if-no-files-found: error","retention-days: 90",
'assert r[\'status\']==\'IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF\'',
"assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0",
"assert r['output_tree']==r['current_tree']",
'test "$PUBLISH_OUTCOME" = success','test "$RECEIPT_OUTCOME" = success',
"actions/checkout@11d5960a326750d5838078e36cf38b85af677262",
"actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"
])has("workflow.guard."+token,w.includes(token)&&x.baselineWorkflow.includes(token));
has("workflow.hash",w.includes(pin(s).sha256));
has("workflow.bytes",w.includes("assert p.stat().st_size == "+pin(s).bytes));
has("workflow.branch",w.includes("branches: ["+c.branch+"]")&&w.includes("refs/heads/"+c.branch));
has("workflow.one_checkout",w.includes("/"+c.publisher_path+"\n")&&w.split("sparse-checkout: |").length===2);
eq("terminal.run",x.terminal.run.id,c.producer.run);
for(const [field,value]of[["head_sha",c.producer.head],["head_branch",c.producer.branch],["path",c.producer.workflow],["run_attempt",1],["status","completed"],["conclusion","success"]])eq("terminal."+field,x.terminal.run[field],value);
const jobs=x.terminal.jobs.jobs||x.terminal.jobs;
eq("terminal.single_job",jobs.length,1);eq("terminal.job",jobs[0].id,c.producer.job);eq("terminal.job_conclusion",jobs[0].conclusion,"success");
const arts=x.terminal.artifacts.artifacts||x.terminal.artifacts;eq("terminal.artifact_count",arts.length,2);
for(const a of pair){const t=arts.find(z=>z.id===a.id);has("artifact."+a.id+".exists",!!t);if(t){eq("artifact."+a.id+".bytes",t.size_in_bytes,a.bytes);eq("artifact."+a.id+".digest",t.digest,"sha256:"+a.sha256);eq("artifact."+a.id+".name",t.name,a.name);eq("artifact."+a.id+".expired",t.expired,false);eq("artifact."+a.id+".run",t.workflow_run.id,c.producer.run);eq("artifact."+a.id+".head",t.workflow_run.head_sha,c.producer.head);}}
eq("baseline.execution_head",x.baselineTerminal.run.head_sha,c.baseline.head);
eq("baseline.execution_run",x.baselineTerminal.run.id,c.baseline.run);
eq("baseline.execution_success",x.baselineTerminal.run.conclusion,"success");
eq("baseline.execution_job",(x.baselineTerminal.jobs.jobs||x.baselineTerminal.jobs)[0].id,c.baseline.job);
for(const b of x.baselineBindings){eq("baseline.leaf."+b.role,b.resolution.entry.sha,b.pin.git_blob);eq("baseline.bytes."+b.role,b.resolution.entry.size,b.pin.bytes);}
eq("producer.workflow_binding",x.producerWorkflowBinding.entry.sha,x.nativePacket.selected_controls.workflow.git_blob);
eq("producer.tree",x.producerCommit.tree.sha,c.producer.tree);
eq("producer.head",x.producerCommit.sha,c.producer.head);
eq("parent.commit",x.parentCommit.sha,c.parent.commit);eq("parent.tree",x.parentCommit.tree.sha,c.parent.tree);
eq("guard.current_consumed",c.original_log_current_status,"POSSIBLY_CONSUMED_FOREVER_LOST_RESPONSE_NEVER_RETRY");
eq("guard.job",x.historicalGuard.job,c.producer.job);
has("guard.historical_dispatch_rule",x.historicalGuard.authority.includes("every dispatched")&&x.historicalGuard.authority.includes("Never retry"));
eq("scope.target_order",c.scope.target_order,[c.target.module]);
eq("scope.endpoint_counts",c.scope.endpoint_counts,[1]);
eq("scope.required_count",c.scope.required_accepted_records,101);
eq("scope.same_cohort_edges",c.scope.same_cohort_edges,[]);
eq("scope.pending_external",c.scope.pending_external_sources,[]);
eq("sourceplan.target_order",x.sourcePlan.target_order,c.scope.target_order);
eq("sourceplan.modules",Object.keys(x.sourcePlan.modules),c.scope.target_order);
eq("sourceplan.input",x.sourcePlan.native_input,c.scope.accepted_input);
eq("records.count",x.required.count,101);
eq("records.full_count",Object.keys(x.required.records).length,101);
eq("records.input",x.required.input,c.scope.accepted_input);
for(const [module,record]of Object.entries(x.required.records))eq("records.complete."+module,record,x.cropMap[module]);
eq("dependency.original100",Object.keys(x.dependencies.original622_records).length,100);
eq("dependency.accepted101",x.dependencies.accepted_dependency_count,101);
eq("dependency.pending0",x.dependencies.pending_provider_count,0);
eq("dependency.logical102",x.dependencies.logical_count,102);
eq("native.scope",x.nativePacket.exact_scope,c.scope);
eq("sourceadmission.source",x.sourceAdmission.scope.source,c.target.source);
eq("source.full_pin",pin(x.targetSource),c.target.source);
eq("sourceplan.source_digest",x.sourcePlan.modules[c.target.module].sha256,pin(x.targetSource).sha256);
eq("sourceplan.source_bytes",x.sourcePlan.modules[c.target.module].bytes,pin(x.targetSource).bytes);
eq("sourceplan.endpoints",x.sourcePlan.modules[c.target.module].endpoints,[c.target.public_endpoint]);
eq("sourceAPI.public_count",x.targetAPI.public_endpoints.length,1);
const typ=x.sourceAdmission.scope.public_types[0];
eq("public.exact_header_occurrence",x.targetSource.split(typ.source_header).length-1,1);
eq("public.full_type_pin",pin(typ.source_header),typ.statement_pin);
eq("native_acceptance.unclaimed",c.native_acceptance,null);
eq("actual_output.unclaimed",c.actual_output_tree,null);
eq("baseline.source_pin",pin(x.baselineSource),c.baseline.publisher);
eq("baseline.workflow_pin",pin(x.baselineWorkflow),c.baseline.workflow);
for(const [sha,node]of Object.entries(x.baselineTreeNodes)){
eq("baseline.complete_node."+sha,node.truncated,false);
eq("baseline.canonical_node."+sha,treeHash(node.tree),sha);
}
const failures=checks.filter(v=>v.status==="FAIL").length;
return{schema:"e8-prefixclock-first-result-collector-static-review-v1",status:failures?"BLOCKED":"PASS_SOURCE_ONLY_NO_EXECUTION",check_count:checks.length,passed:checks.length-failures,failed:failures,checks,API:{top_level_before:oldDecl,top_level_after:newDecl,generic,nested:{flush:{before:oldFlush,after:newFlush},add:{before:oldAdd,after:newAdd}},archive_loop:{before:oldLoop,after:newLoop},scope:c.scope,public_type:typ},acquisition_order:pair.map(a=>a.id),only_nonidentity_executable_delta:"Exact loop header fixes receipt-first order; complete loop body unchanged.",limitations:["Producer success is terminal metadata, not semantic proof admission.","Original job log is possibly consumed with lost response and must never be requested again.","The inherited loop flushes raw archive parts and directory telemetry per archive, but some member writes may remain pending until threshold or final flush.","Opaque archive sizes are fixed; expanded sizes and member layout remain unknown until the exclusive execution."]};
}
