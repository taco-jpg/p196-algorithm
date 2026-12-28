function independentlyReviewFifthCollector(B,G,H){
 const C=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function check(name,pass,evidence={}){C.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);}
 const text=s=>B[s].text,J=s=>JSON.parse(text(s)),pin=s=>G.textPin(text(s));
 const Q=J("f7f3bcf00ab0f5261d8bf832984f15fc2116d250"),A=J("7c05b5090b099ea9616163f6b4da1f607cccd10b"),V=J("908465daf4fe29602b31b81606bfa2560c66d3e1");
 const old=text("bafe7374912553d99856cd091c0c8e58b9476e05"),now=text("3c68f5b3d70ee0fac319734ab501e65273128bc6"),ow=text("d283bd60b6317cdc2d5ed4ac8263f40021bb0c37"),nw=text("7a2ffda9edbba06ec72fee2d6d1fdd031d8b6dbf");
 const T=J("758e8d39599235dcf9691a66fbcea4a394c489db"),E=J("db9e8e148325c35c51cc2b30b92251a1344767d8"),K=J("aa4ca31b9d17c676e0f206338c530cd6b7205558"),S=J("04283048c452f18795077d82f04216d8a1501a0d");
 const expectedArtifacts=[{id:18007437282,bytes:483,sha256:"9bdc5d5abfa41337584d38ed0203e52900bb530001be8dc43d69ea82708a5e19",label:"original_upload_receipt",name:"e8-phase-nine-fifth-carry624-source-prepare01-receipt-52188121482-1"},{id:18006169950,bytes:7981072,sha256:"7a679bba3e5a34d845daa5555247929392f17e0bd900efad97853a51c97756eb",label:"original_output",name:"e8-phase-nine-fifth-carry624-source-prepare01-52188121482-1"}];
 const order=expectedArtifacts.map(x=>x.id);
 check("Explicit root receipt/data authority",eq(Q.selected_originals,expectedArtifacts));
 check("Explicit receipt-first acquisition order",eq(Q.explicit_acquisition_order,order));
 check("Receipt-first is deliberately not numeric sort",Q.order_is_numeric_sort===false&&order[0]>order[1]);
 check("Contract order and artifact identities",eq(K.selected_originals,expectedArtifacts)&&eq(K.download_order,order));
 for(const a of expectedArtifacts){const m=T.artifacts.artifacts.find(x=>x.id===a.id);check("Saved producer artifact "+a.id,!!m&&m.name===a.name&&m.size_in_bytes===a.bytes&&m.digest==="sha256:"+a.sha256&&!m.expired&&m.workflow_run.id===52188121482&&m.workflow_run.head_sha==="5678c3f2328262623695687b3ee293b80f12a274");}
 check("Producer original tuple and success",T.run.id===52188121482&&T.run.head_sha==="5678c3f2328262623695687b3ee293b80f12a274"&&T.run.run_attempt===1&&T.run.status==="completed"&&T.run.conclusion==="success");
 check("Producer exact branch and workflow",T.run.head_branch==="research/e8-phase-nine-fifth-carry624-source-prepare01"&&T.run.path===".github/workflows/research-e8-phase-nine-fifth-carry624-source-prepare01.yml");
 check("Producer sole successful job",T.jobs.jobs.length===1&&T.jobs.jobs[0].id===161381209438&&T.jobs.jobs[0].conclusion==="success");
 check("Executed baseline run",E.baseline.run.id===52182249233&&E.baseline.run.head_sha==="06e3f1c5f1f9fd4d219c4559b83df371803953e8"&&E.baseline.run.run_attempt===1&&E.baseline.run.status==="completed"&&E.baseline.run.conclusion==="success");
 const jobs=E.baseline.jobs.jobs;
 check("Executed baseline sole successful job",jobs.length===1&&jobs[0].id===161362227750&&jobs[0].conclusion==="success");
 const original=J("a3f72757c01f07f0702a26602ced8dcf50c997f6");
 check("Baseline original collection closed",original.collector.head===E.baseline.run.head_sha&&original.collector.run===E.baseline.run.id&&original.collector.job===161362227750&&original.status==="COMPLETE_ORIGINALS_SAVED_AND_WHOLE_TREE_BOUND");
 const oldExpected=old.match(/^EXPECTED = \{[\s\S]*?^\}/m)?.[0];
 const newExpected="EXPECTED = {\n"+expectedArtifacts.map(a=>"    "+a.id+": ("+a.bytes+', "'+a.sha256+'", "'+a.label+'"),').join("\n")+"\n}";
 const slug="e8-phase-nine-fifth-carry624-source01-first-collector01";
 const sg=[
 ["description",'"""Preserve exact successful PrefixClock Crop623 SOURCE01 preparation artifacts as immutable Git objects only."""','"""Preserve exact successful Phase-nine Fifth Carry624 SOURCE01 preparation artifacts as immutable Git objects only."""',1],
 ["collector_identity","e8-prefix-clock-crop623-source01-first-collector01",slug,3],
 ["producer_run","ORIGINAL_RUN = 52177884080","ORIGINAL_RUN = 52188121482",1],
 ["producer_job","ORIGINAL_JOB = 161348171619","ORIGINAL_JOB = 161381209438",1],
 ["producer_head",'ORIGINAL_HEAD = "8d179bdb1a6bafc63f926a0f25d8b027e798a494"','ORIGINAL_HEAD = "5678c3f2328262623695687b3ee293b80f12a274"',1],
 ["exact_two_artifacts",oldExpected,newExpected,1],
 ["output_prefix",'PREFIX = "reports/research/EightPrefixClockCrop623Source01/52177884080"','PREFIX = "reports/research/EightPhaseNineFifthCarry624Source01/52188121482"',1],
 ["producer_branch",'assert original["head_branch"] == "research/e8-prefix-clock-crop623-source-prepare01"','assert original["head_branch"] == "research/e8-phase-nine-fifth-carry624-source-prepare01"',1],
 ["producer_workflow",'assert original["path"] == ".github/workflows/research-e8-prefix-clock-crop623-source-prepare01.yml"','assert original["path"] == ".github/workflows/research-e8-phase-nine-fifth-carry624-source-prepare01.yml"',1],
 ["explicit_receipt_first_order","        for aid in sorted(EXPECTED):","        for aid in (18007437282, 18006169950):",1]];
 const wg=[
 ["description","name: E8 immutable original successful PrefixClock Crop623 SOURCE01 publication","name: E8 immutable original successful Phase-nine Fifth Carry624 SOURCE01 publication",1],
 ["collector_identity","e8-prefix-clock-crop623-source01-first-collector01",slug,7],
 ["publisher_control_path","e8_prefix_clock_crop623_source01_first_collector01_v1","e8_phase_nine_fifth_carry624_source01_first_collector01_v1",4],
 ["publisher_bytes","assert p.stat().st_size == 15195","assert p.stat().st_size == 15240",1],
 ["publisher_digest","ab98a08c4ca8506acdd617851466746f274d3f8811a05bfef046c9c0c4d70294","2844011fc9bac33840a8225d041220cd0b9a08ab0becb2f0ed6ee6ac907da1e0",1]];
 const positions=(s,t)=>{const r=[];for(let i=0;(i=s.indexOf(t,i))!==-1;i+=t.length)r.push(i);return r;};
 function transforms(label,base,target,specs,claimed){let s=base;check(label+" group count",claimed.length===specs.length);for(let i=0;i<specs.length;i++){const[id,before,after,n]=specs[i],g=claimed[i],a=positions(s,before);check(label+" allowed group "+id,!!before&&g.id===id&&g.before===before&&g.after===after&&g.count===n);check(label+" forward positions "+id,a.length===n&&eq(a,g.old_positions_utf16));check(label+" before whole "+id,eq(G.textPin(s),g.whole_before));s=s.split(before).join(after);check(label+" reverse positions "+id,eq(positions(s,after),g.new_positions_utf16)&&positions(s,after).length===n);check(label+" after whole "+id,eq(G.textPin(s),g.whole_after));}check(label+" complete independent forward",s===target);for(const[,b,a,n]of [...specs].reverse()){check(label+" inverse occurrence "+b.slice(0,60),positions(s,a).length===n);s=s.split(a).join(b);}check(label+" complete independent reverse",s===base);}
 transforms("Publisher",old,now,sg,V.publisher_groups);transforms("Workflow",ow,nw,wg,V.workflow_groups);
 function top(s){const hits=[...s.matchAll(/^(?:class|def) ([A-Za-z_][A-Za-z0-9_]*)[^\n]*\n/gm)];const end=s.indexOf('if __name__ == "__main__":');return hits.map((m,i)=>({name:m[1],start_utf16:m.index,end_utf16:i+1<hits.length?hits[i+1].index:end,header:m[0].trimEnd(),full:s.slice(m.index,i+1<hits.length?hits[i+1].index:end)}));}
 const bt=top(old),nt=top(now);
 check("Complete top-level inventory",eq(bt.map(x=>x.name),["NoRedirect","sha","git_blob","save","stop","request","upload_blob","download","main"])&&eq(nt.map(x=>x.name),bt.map(x=>x.name)));
 const D=A.complete_declarations;
 function span(label,s,x){check(label+" exact span",s.slice(x.start_utf16,x.end_utf16)===x.full);check(label+" exact body pin",eq(G.textPin(x.full),x.pin));if(x.header&&!label.startsWith("Archive "))check(label+" exact header",x.full.startsWith(x.header+"\n"));}
 for(const [kind,src,got,api]of [["before",old,bt,D.top_level_before],["after",now,nt,D.top_level_after]]){check(kind+" top count",api.length===got.length);for(let i=0;i<got.length;i++){span(kind+" "+got[i].name,src,api[i]);check(kind+" independent declaration "+got[i].name,eq({...got[i],pin:G.textPin(got[i].full)},api[i]));}}
 for(let i=0;i<8;i++)check("Unchanged complete generic "+bt[i].name,bt[i].full===nt[i].full);
 check("Eight generic API records",D.generic.length===8&&A.complete_generic_declaration_count===8);
 for(const x of D.generic){span("Generic baseline "+x.name,old,x.before);span("Generic current "+x.name,now,x.after);check("Generic duplication "+x.name,x.before.full===x.after.full&&x.name!=="main");}
 const loopOld=old.indexOf("        for aid in sorted(EXPECTED):"),loopNew=now.indexOf("        for aid in (18007437282, 18006169950):");
 function nested(s,name,end){const start=s.indexOf("        def "+name+"(");return{start,end,full:s.slice(start,end)};}
 const ob={flush:nested(old,"flush",old.indexOf("        def add(")),add:nested(old,"add",loopOld)};
 const nb={flush:nested(now,"flush",now.indexOf("        def add(")),add:nested(now,"add",loopNew)};
 for(const name of ["flush","add"]){check("Nested "+name+" independently unchanged",ob[name].full===nb[name].full);for(const [side,src,r]of [["before",old,ob[name]],["after",now,nb[name]]]){const x=D.nested[name][side];span("Nested "+side+" "+name,src,x);check("Nested "+side+" independently derived "+name,x.start_utf16===r.start&&x.end_utf16===r.end&&x.full===r.full);}}
 check("Two nested publishers",A.complete_nested_publishers===2);
 function loopBody(s,start){const a=s.indexOf("\n",start)+1,b=s.indexOf("        flush()\n        STATE.update",a);return{start:a,end:b,full:s.slice(a,b)};}
 const ol=loopBody(old,loopOld),nl=loopBody(now,loopNew);
 check("Entire archive loop body byte-exact",ol.full===nl.full&&ol.full.length>4000);
 for(const[side,src,r]of [["before",old,ol],["after",now,nl]]){const x=D.archive_loop[side];span("Archive "+side,src,x);check("Archive "+side+" preceding loop header",src.slice(r.start-x.header.length-1,r.start-1)===x.header);check("Archive "+side+" independent boundaries",x.start_utf16===r.start&&x.end_utf16===r.end&&x.full===r.full);}
 check("Entrypoint unchanged",old.slice(bt.at(-1).end_utf16)===now.slice(nt.at(-1).end_utf16));
 check("Expected table exact and two entries only",now.match(/^EXPECTED = \{[\s\S]*?^\}/m)[0]===newExpected);
 check("Explicit loop covers exactly EXPECTED once",eq([...now.matchAll(/^        for aid in \(([^)]+)\):$/gm)].map(x=>x[1]),["18007437282, 18006169950"]));
 const snippets=[
 ['first attempt','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'],['push event','assert os.environ["GITHUB_EVENT_NAME"] == "push"'],['sole publisher run','assert prior["total_count"] == len(prior["workflow_runs"]) == 1'],['producer run success','assert original["status"] == "completed" and original["conclusion"] == "success"'],['producer job success','assert jobs["jobs"][0]["conclusion"] == "success"'],['POST object allowlist','assert path in ("/git/blobs", "/git/trees")'],['GET allowlist','assert path.startswith(("/actions/", "/git/commits/"))'],['no automatic redirect','opener = urllib.request.build_opener(NoRedirect())'],['artifact actual digest','assert a["digest"] == "sha256:" + digest'],['original full byte digest','assert len(data) == size and sha(data) == digest'],['opaque archive slices','"opaque_original_zip": True'],['unchanged regular member cap','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER'],['path traversal guard','assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts'],['ZIP mode/encryption guard','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1'],['bounded failure','FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY'],['token cleared','finally:\n        TOKEN = None']];
 for(const[label,s]of snippets)check(label,now.includes(s));
 check("No own-log URL or helper/proof invocation",!/(?:\/logs(?:["'?])|subprocess|os\.system|lake env|leanchecker|lake build)/.test(now));
 check("Receipt saved before original ZIP request",now.indexOf('STATE["artifacts"].append(record); save()')<now.indexOf('url = request("/actions/artifacts/" + str(aid) + "/zip"'));
 check("Raw complete archive flush before outer open",nl.full.indexOf('flush()')<nl.full.indexOf('with zipfile.ZipFile(io.BytesIO(data)) as z:'));
 check("Directory telemetry flush before size rejection",nl.full.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<nl.full.indexOf('assert 0 < len(infos) <= 10000'));
 const resources={cpu_affinity:1,address_space:1073741824,CPU_seconds:600,internal_wall_seconds:1200,shell_wall_seconds:1260,shell_kill_grace:30,job_minutes:30,publisher_step_minutes:22,archive_part_bytes:4194304,maximum_expanded_bytes:536870912,maximum_regular_member_bytes:67108864,maximum_member_count:10000,inline_member_threshold:800000,pending_bytes_threshold:1000000,pending_entry_threshold:150,HTTP_timeout_seconds:45,API_response_cap:8388608};
 for(const [k,v]of Object.entries(resources))check("Unchanged resource "+k,Q.resources[k]===v&&K.resources[k]===v&&A.runtime_resources[k]===v);
 check("Workflow exact byte guard",nw.includes("assert p.stat().st_size == 15240")&&G.textPin(now).bytes===15240);
 check("Workflow exact hash guard",nw.includes("2844011fc9bac33840a8225d041220cd0b9a08ab0becb2f0ed6ee6ac907da1e0")&&G.textPin(now).sha256==="2844011fc9bac33840a8225d041220cd0b9a08ab0becb2f0ed6ee6ac907da1e0");
 check("Only executable sparse checkout leaf",nw.includes("sparse-checkout-cone-mode: false")&&nw.includes("/"+Q.publisher_path)&&Q.runtime_checkout.length===1&&Q.runtime_checkout[0].path===Q.publisher_path);
 check("Workflow immutable action pins",nw.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&nw.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 check("Workflow publisher and receipt outcome required",nw.includes('test "$PUBLISH_OUTCOME" = success')&&nw.includes('test "$RECEIPT_OUTCOME" = success')&&nw.includes("r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"));
 const module="P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound",source=text("278e6096e853373c1afbc07cc7cd40e5b6e25e38"),SA=J("60551040f3169960b06adf57f85319fc1f9aebdf"),desc=J("1c675a12a367e91b34ab4d0da258978ddd81f5d5"),plan=J("919ced4733d723e4e28df6943d86958bcea0398a"),dep=J("759734837fec14c6aa629482fbedc0267c5328d1"),req=J("7baf19b8e1cdb44f46358d8558669780ff45c39e"),map=J("592fc2f53f830b8d4766803b9587c6ab602baf8d");
 check("Sole Fifth target throughout",eq(Q.target_order,[module])&&eq(S.target_order,[module])&&eq(desc.target_order,[module])&&eq(plan.target_order,[module])&&eq(Object.keys(plan.modules),[module]));
 check("Exact one-module two-endpoint scope",S.module_count===1&&S.endpoint_count===2&&Q.expected_scope.source_modules===1&&Q.expected_scope.public_endpoints===2);
 check("Exact source body pin",pin("278e6096e853373c1afbc07cc7cd40e5b6e25e38").sha256==="c93cadd32e9b18f75eb245d73df252ebb4a66d1e7c0578f626d89cb7b8ae2434"&&pin("278e6096e853373c1afbc07cc7cd40e5b6e25e38").bytes===12865);
 check("Unchanged two public interfaces",eq(Q.public_types,SA.public_types)&&eq(S.public_types,SA.public_types)&&eq(Q.public_endpoints,SA.public_types.map(x=>x.name)));
 for(let i=0;i<SA.public_types.length;i++){const t=SA.public_types[i],dt=desc.targets[0].intended_types[i];check("Public type source span "+t.name,source.includes(t.header));check("Public type digest "+t.name,eq(G.textPin(t.header),t.pin));check("Descriptor same interface "+t.name,dt.source_header===t.header&&dt.endpoint===t.name&&source.slice(dt.start_utf16,dt.end_utf16)===dt.source_header&&dt.source_header===dt.statement+" :="&&eq(G.textPin(dt.statement),dt.statement_pin));}
 const imports=[...source.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 check("Exact Carry import",eq(imports,["P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"]));
 const visited=new Set(),active=new Set();function walk(n){if(visited.has(n))return;check("Accepted import exists "+n,!!map[n]);check("No cycle "+n,!active.has(n));active.add(n);for(const d of map[n].imports)if(d.startsWith("P196."))walk(d);active.delete(n);visited.add(n);}
 imports.forEach(walk);
 check("Independent transitive 104 suppliers",visited.size===104&&eq([...visited].sort(),Object.keys(req.records).sort())&&eq([...visited].sort(),desc.targets[0].required_project_dependency_names));
 check("Actual admitted map count 624",Object.keys(map).length===624&&Q.accepted_input.identity.pairs===624);
 for(const n of [...visited].sort()){check("Complete actual record preserved "+n,eq(req.records[n],map[n])&&eq(dep.complete_accepted_records[n],map[n]));}
 check("Historical required104 container retained",req.count===104&&req.original_record_count===102&&req.accepted_tail_count===1&&req.accepted_carry_count===1&&S.required104_document_qualification.includes("historical"));
 check("Sixth absent from actual dependency closure",![...visited].some(n=>n.endsWith("EightBulkPhaseNineSixthProfile")));
 check("No pending providers or input union",dep.pending_provider_count===0&&eq(dep.pending_provider_modules,[])&&dep.input_map_union===false&&S.input_union===false);
 check("Plan input exact admitted Carry624",eq(plan.native_input,Q.accepted_input.identity));
 check("Source review reused, no mathematical reproof",Q.source_genuine.git_blob==="4077ee4906337b52091c84868a90f3923aa37181"&&S.source_genuine.git_blob===Q.source_genuine.git_blob);
 for(const k of ["actual_source_commit","actual_source_tree","actual_source_bundle","actual_source_freeze","actual_source_admission","collector_execution","collector_publication","native_result"])check("No predicted actual "+k,Q[k]===null);
 check("No new accepted endpoints",Q.new_accepted_endpoints===0);
 check("Consumed producer own log excluded",Q.producer_original_log.status==="CONSUMED_FOREVER_NEVER_RETRY"&&K.original_log.status==="CONSUMED_FOREVER_NEVER_RETRY");
 return {schema:"p196.fifth-source-collector.independent-control-checks.v1",status:"PASS",checks:C,check_count:C.length,independent_derived_scope:{module,public_endpoints:Q.public_endpoints,required_suppliers:[...visited].sort(),artifact_order:order,source_groups:10,workflow_groups:5,generic_unchanged:8,nested_unchanged:2,archive_body_unchanged:true},runtime_invocations:0,original_requests:0,opaque_body_reads:0};
}
