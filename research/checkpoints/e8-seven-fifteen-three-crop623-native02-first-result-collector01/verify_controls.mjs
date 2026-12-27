function verifyThreeNativeCollector(){
 const H=eval(load("n2_HSource")),G=eval(load("n2_GSource")),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),checks=[];
 const ck=(name,ok,evidence)=>checks.push({name,status:ok?"PASS":"FAIL",evidence});
 const pin=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
 const source=load("n3c_PublisherText"),workflow=load("n3c_WorkflowText"),inv=load("n3c_Inverse"),api=load("n3c_API"),contract=load("n3c_Contract"),id=load("n3c_Identity"),authority=load("n3c_Authority"),terminal=load("n3c_Terminal").value;
 const completeBindings=["n3c_Base_source","n3c_Base_workflow","n3c_Base_packet","n3c_Base_API","n3c_Base_terminal","n3c_Base_binding","n3c_Base_publication","n3c_Base_root","n3c_Base_approval","n3c_Terminal","n3c_ProducerActivation","n3c_ProducerApproval","n3c_ProducerPacket","n3c_ProducerWorkflow","n3c_ProducerSourceAdmission","n3c_dependencies","n3c_source_binding","n3c_frozen_plan","pcn_input_map"];
 for(const key of completeBindings){const v=load(key);ck("complete immutable body "+key,!!v&&eq(G.textPin(v.text),pin(v.pin)),v?.pin);}
 for(const [name,before,after,groups] of [["publisher",load("n3c_Base_source").text,source,inv.publisher.groups],["workflow",load("n3c_Base_workflow").text,workflow,inv.workflow.groups]]){
  let f=before;for(const g of groups){ck(name+" group before "+g.name,eq(G.textPin(f),pin(g.stage_before)),g.stage_before);let pos=[],at=0;while((at=f.indexOf(g.before,at))>=0){pos.push(at);at+=g.before.length;}ck(name+" exact occurrence locations "+g.name,eq(pos,g.before_utf16)&&pos.length===g.count,{pos,count:g.count});for(const q of pos.slice().reverse())f=f.slice(0,q)+g.after+f.slice(q+g.before.length);ck(name+" group after "+g.name,eq(G.textPin(f),pin(g.stage_after)),g.stage_after);}
  ck(name+" complete forward inverse",f===after,{before:G.textPin(before),after:G.textPin(after)});
  let r=after;for(const g of groups.slice().reverse()){for(const q of g.after_utf16.slice().reverse()){ck(name+" exact reverse region "+g.name+"@"+q,r.slice(q,q+g.after.length)===g.after,{offset:q});r=r.slice(0,q)+g.before+r.slice(q+g.after.length);}ck(name+" complete reverse stage "+g.name,eq(G.textPin(r),pin(g.stage_before)),g.stage_before);}ck(name+" full original restored",r===before,G.textPin(r));
 }
 ck("exact transformation group inventory",inv.publisher.groups.length===12&&inv.workflow.groups.length===5&&inv.publisher.regions===14&&inv.workflow.regions===14,{source_groups:12,source_regions:14,workflow_groups:5,workflow_regions:14});
 for(const d of api.declarations){for(const [side,text] of [["baseline",load("n3c_Base_source").text],["current",source]]){const s=d[side];ck("complete "+side+" declaration "+d.name,text.slice(s.start_utf16,s.end_utf16)===s.text&&eq(G.textPin(s.text),pin(s.pin)),s.pin);}ck("declared change contract "+d.name,d.unchanged===(d.baseline.text===d.current.text)&&(d.name==="main"?!d.unchanged:d.unchanged),{unchanged:d.unchanged});}
 for(const d of api.nested_functions){ck("nested complete unchanged "+d.name,d.baseline.text===d.current.text&&source.slice(d.current.start_utf16,d.current.end_utf16)===d.current.text&&eq(G.textPin(d.current.text),pin(d.current.pin)),d.current.pin);}
 ck("full original archive-processing body unchanged",api.archive_loop.baseline.text===api.archive_loop.current.text&&source.slice(api.archive_loop.current.start_utf16,api.archive_loop.current.end_utf16)===api.archive_loop.current.text,api.archive_loop.current.pin);
 ck("entrypoint unchanged",api.entrypoint.baseline.text===api.entrypoint.current.text,api.entrypoint.current.pin);
 ck("publisher current full pin",eq(G.textPin(source),pin(load("n3c_PublisherPin"))),load("n3c_PublisherPin"));
 ck("workflow current full pin",eq(G.textPin(workflow),pin(load("n3c_WorkflowPin"))),load("n3c_WorkflowPin"));
 const consts={REPO:"taco-jpg/p196-algorithm",BRANCH:id.branch,WORKFLOW:id.wf,ORIGINAL_RUN:52180825476,ORIGINAL_JOB:161357617102,ORIGINAL_HEAD:"4f9ec94187808208c8df71f95fa939350e5d35a4",PREFIX:id.output_prefix};
 for(const [k,v]of Object.entries(consts))ck("exact constant "+k,source.includes(k+" = "+(typeof v==="string"?JSON.stringify(v):String(v))+"\n"),v);
 const expText=source.slice(source.indexOf("EXPECTED = {"),source.indexOf("\nPREFIX =")),actual=[...expText.matchAll(/^\s+(\d+): \((\d+), "([0-9a-f]{64})", "([^"]+)"\),$/gm)].map(m=>({id:Number(m[1]),bytes:Number(m[2]),sha256:m[3],label:m[4]}));
 const selected=authority.selected_originals.map(({id,bytes,sha256,label})=>({id,bytes,sha256,label}));
 ck("exact two original archive identities",eq(actual,selected)&&actual.length===2,actual);
 ck("receipt-first sorted order",source.includes("for aid in sorted(EXPECTED):")&&eq(actual.map(x=>x.id).sort((a,b)=>a-b),[18004409644,18005811063]),contract.download_order);
 ck("fixed failed producer run",source.includes('assert original["status"] == "completed" and original["conclusion"] == "failure"')&&terminal.run.conclusion==="failure"&&terminal.run.status==="completed",authority.producer);
 ck("fixed failed sole producer job",source.includes('assert jobs["jobs"][0]["conclusion"] == "failure"')&&terminal.jobs.jobs.length===1&&terminal.jobs.jobs[0].id===161357617102&&terminal.jobs.jobs[0].conclusion==="failure",terminal.jobs.jobs.map(x=>({id:x.id,conclusion:x.conclusion})));
 ck("producer exact head/tree metadata",load("n3c_ProducerCommit").sha===authority.producer.head&&load("n3c_ProducerCommit").tree.sha===authority.producer.tree&&terminal.run.head_commit.tree_id===authority.producer.tree,authority.producer);
 ck("producer exact attempt and subject",terminal.run.run_attempt===1&&terminal.run.head_branch==="research/e8-hosted-seven-fifteen-three-crop623-02"&&terminal.run.path===".github/workflows/research-e8-hosted-seven-fifteen-three-crop623-02.yml",authority.producer);
 for(const a of authority.selected_originals){const t=terminal.artifacts.artifacts.find(x=>x.id===a.id);ck("saved complete artifact metadata "+a.id,!!t&&t.size_in_bytes===a.bytes&&t.digest==="sha256:"+a.sha256&&t.name===a.name&&t.workflow_run.id===authority.producer.run&&t.workflow_run.head_sha===authority.producer.head,t);}
 ck("producer consumed log authority",authority.original_job_log.state==="CONSUMED_FOREVER"&&authority.original_job_log.never_request===true,{saved_api:authority.original_job_log.saved_api,saved_raw:authority.original_job_log.saved_raw,historical_terminal_field:terminal.own_log});
 const expectedStrings=[
 'assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW',
 'assert current["run_attempt"] == 1',
 'assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
 'assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]',
 'assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1',
 'assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB',
 'assert path in ("/git/blobs", "/git/trees")',
 'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))',
 'resource.setrlimit(resource.RLIMIT_CPU, (600, 600))',
 'signal.setitimer(signal.ITIMER_REAL, 1200)',
 'assert 0 < len(infos) <= 10000',
 'assert sum(i.file_size for i in infos) <= MAX_EXPANDED',
 'assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER',
 'assert len(data) == size and sha(data) == digest',
 'if origin.get("opaque_original_zip"): text = None',
 'if pending_bytes >= 1000000 or len(pending) >= 150: flush()',
 'STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"',
 'STATE.update(status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"'
 ];
 for(const s of expectedStrings)ck("unchanged guard "+s,source.includes(s),s);
 ck("whole original raw flush precedes member reads",source.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<source.indexOf("with zipfile.ZipFile")&&source.indexOf('{"generated_original_archive_directory_observation": True}')<source.indexOf("assert 0 < len(infos) <= 10000"),{raw_before_zip:true,directory_before_guards:true});
 ck("no native/commit/ref entry point added",!source.includes('request("/git/refs')&&!source.includes('request("/git/commits/", "POST"')&&!source.includes("subprocess")&&!source.includes("import lean"),{generic_request_exact:true});
 ck("resource contract unchanged",eq(contract.limits,load("n3c_Base_packet").value.limits),contract.limits);
 const wfGuards=["timeout-minutes: 30","timeout-minutes: 22","timeout --signal=TERM --kill-after=30s 1260s","persist-credentials: false","sparse-checkout-cone-mode: false","if-no-files-found: error","retention-days: 90",'test "$PUBLISH_OUTCOME" = success','test "$RECEIPT_OUTCOME" = success',"assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']","IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"];
 for(const s of wfGuards)ck("workflow gate "+s,workflow.includes(s),s);
 ck("workflow exact source bytes",workflow.includes("p.stat().st_size == "+load("n3c_PublisherPin").bytes),load("n3c_PublisherPin").bytes);
 ck("workflow exact source digest",workflow.includes(load("n3c_PublisherPin").sha256),load("n3c_PublisherPin").sha256);
 ck("always receipt and final gate",(workflow.match(/if: always\(\)/g)||[]).length===2,{count:2});
 const s=load("n3c_source_binding").value,d=load("n3c_dependencies").value,p=load("n3c_ProducerPacket").value,f=load("n3c_frozen_plan").value,m=load("pcn_input_map").value;
 ck("exact original3/5 target order",eq(p.exact_scope.target_order,f.target_order)&&eq(s.source_order,f.target_order)&&eq(s.endpoint_counts,[1,2,2]),{order:f.target_order,counts:s.endpoint_counts});
 ck("one actual Crop623 input",eq(p.accepted_input,f.native_input)&&f.native_input.pairs===623&&f.native_input.modules_sha256===load("pcn_input_map").pin.sha256,{native_input:f.native_input});
 ck("all101 complete required records",d.required_count===101&&Object.keys(d.records).length===101&&d.original_dependency_count===100&&d.accepted_crop_dependency_count===1,{count:d.required_count,original:d.original_dependency_count,crop:d.accepted_crop_dependency_count});
 for(const [name,record]of Object.entries(d.records))ck("complete accepted supplier "+name,eq(record,m[name]),{source_sha256:record.source_sha256,object_sha256:record.object_sha256});
 ck("all five exact public types",s.public_types.length===5&&eq(s.public_types,p.public_types)&&eq(s.public_types,load("n3c_ProducerSourceAdmission").value.scope.public_types),s.public_types.map(x=>x.endpoint));
 for(const x of s.public_types)ck("whole theorem header pin "+x.endpoint,eq(G.textPin(x.source_header),pin(x.statement_pin))&&x.source_header===x.statement,x.statement_pin);
 for(const x of s.sources)ck("actual frozen source identity "+x.module,f.modules[x.module].sha256===x.sha256&&f.modules[x.module].bytes===x.bytes&&load("n3c_ProducerSourceAdmission").value.scope.source_files.some(y=>eq(x,y)),x);
 ck("no mathematical result admission",contract.unknown_native_master===null&&contract.unknown_accepted_prefix===null&&load("n3c_Scope").native_result===null&&load("n3c_Scope").accepted_result_prefix===null,{current_master:null,accepted_prefix:null});
 const bp=load("n3c_Base_publication").value,bt=load("n3c_Base_terminal").value;
 ck("successful executed baseline identity",bt.run.head_sha==="be502aea54e89d4b0b70a0c33fffec002f341beb"&&bt.run.id===52179098554&&bt.run.conclusion==="success"&&bt.jobs.jobs.length===1&&bt.jobs.jobs[0].id===161352021990&&bt.jobs.jobs[0].conclusion==="success",{run:bt.run.id,head:bt.run.head_sha,conclusion:bt.run.conclusion});
 ck("actual baseline publication bound to exact source",bp.publisher_commit===bt.run.head_sha&&bp.publisher_run===bt.run.id&&bp.publisher_source_sha256===load("n3c_Base_source").pin.sha256&&bp.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&bp.proof_calls===0,{source:bp.publisher_source_sha256,output_tree:bp.output_tree,status:bp.status});
 const failed=checks.filter(x=>x.status!=="PASS");return{schema:"e8-three-native02-first-result-collector-author-static-checks-v1",status:failed.length?"FAIL":"PASS",checks,count:checks.length,failed,source:load("n3c_PublisherPin"),workflow:load("n3c_WorkflowPin"),inverse:load("n3c_InversePin"),API:load("n3c_APIPin"),proof_invocations:0,python_publisher_execution:0,original_acquisitions:0,opaque_body_reads:0,LOCAL_commit_GETs:0,ref_actions:0};
}