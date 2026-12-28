(function verifySixthCollector(I,G,extract){
 const checks=[];const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;const same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));function check(name,ok,detail){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
 for(const e of I.files)check("full input "+e.role,same(G.textPin(I.texts[e.role]),e.pin)),I.texts[e.role];
 const old=I.texts.baseline_publisher,src=I.texts.publisher,ow=I.texts.baseline_workflow,wf=I.texts.workflow,d=JSON.parse(I.texts.derivation),api=JSON.parse(I.texts.API),c=JSON.parse(I.texts.config),contract=JSON.parse(I.texts.contract),plan=JSON.parse(I.texts.result_plan);
 function transform(before,after,groups,label){let t=before;for(const [j,g]of groups.entries()){check(label+" intermediate before "+j,same(G.textPin(t),g.before_full));check(label+" literal multiplicity "+j,t.split(g.before).length-1===g.count&&g.count>0);t=t.split(g.before).join(g.after);check(label+" intermediate after "+j,same(G.textPin(t),g.after_full));}check(label+" full forward",t===after);for(const [j,g]of [...groups].reverse().entries()){check(label+" inverse full after "+j,same(G.textPin(t),g.after_full));check(label+" inverse recorded multiplicity "+j,g.occurrences_after.length===g.count);for(const at of [...g.occurrences_after].reverse()){check(label+" inverse exact span "+j+":"+at,t.slice(at,at+g.after.length)===g.after);t=t.slice(0,at)+g.before+t.slice(at+g.after.length);}check(label+" inverse full before "+j,same(G.textPin(t),g.before_full));}check(label+" complete inverse",t===before);}
 transform(old,src,d.source_groups,"publisher");transform(ow,wf,d.workflow_groups,"workflow");
 const a=extract(old),b=extract(src);check("complete API before",same(a,api.before_declarations));check("complete API after",same(b,api.current_declarations));check("fourteen callable headers",b.filter(x=>x.kind==="def").length===14);
 for(let j=0;j<b.length;j++){check("unchanged header "+b[j].name,b[j].header===a[j].header);check("complete current span "+b[j].name,src.slice(b[j].start_utf16,b[j].end_utf16)===b[j].definition);check("full current body identity "+b[j].name,same(G.textPin(b[j].definition),b[j].definition_pin));}
 const changed=b.filter((x,j)=>x.definition!==a[j].definition).map(x=>x.name);check("only inspect and main changed",same(changed,["inspect_packed_member","main"]),changed);
 for(const name of ["redirect_request","sha","git_blob","save","stop","request","upload_blob","download","flush","add","add_large_packed_member","add_large_fixed_journal_member"])check("whole reusable body "+name,a.find(x=>x.name===name).definition===b.find(x=>x.name===name).definition);
 check("source pin in workflow",wf.includes(G.textPin(src).sha256)&&wf.includes("p.stat().st_size == "+G.textPin(src).bytes));
 check("current result plan binding",src.includes('INTAKE_PLAN_SHA = "'+G.textPin(I.texts.result_plan).sha256+'"'));
 check("current controller binding",src.includes('INTAKE_SHA = "'+G.textPin(I.texts.controller).sha256+'"')&&plan.intake_sha256===G.textPin(I.texts.controller).sha256);
 check("current packer binding",src.includes('PACKER_SHA = "'+G.textPin(I.texts.packer).sha256+'"'));
 check("same625 native plan",plan.transport_artifact.accepted_pair_count===625&&plan.transport_artifact.baseline_pair_count===624&&plan.transport_artifact.master_status==="passed"&&plan.transport_artifact.accepted_target_order.length===1);
 check("exact new pair counts",src.includes('accepted["pairs"] == 625')&&src.includes('len(modules) == 625'));
 check("same passed master",src.includes('successor["original_master_status"] == "passed"')&&I.texts.producer_outer.includes('"parent_master_status": "passed"'));
 check("actual upload no native retry",src.includes('upload["original_sixth_native_retried"] is False')&&I.texts.producer_workflow.includes('original_sixth_native_retried=False'));
 for(const x of c.originals){check("original exact constants "+x.id,src.includes(String(x.id))&&src.includes(String(x.bytes))&&src.includes(x.sha256));}
 check("receipt-first sorted tuple",c.originals[0].id<c.originals[1].id&&src.includes("for aid in sorted(EXPECTED):"));
 check("exact producer head run job",src.includes(c.producer.head)&&src.includes("ORIGINAL_RUN = "+c.producer.run)&&src.includes("ORIGINAL_JOB = "+c.producer.job));
 check("producer success guarded",src.includes('original["conclusion"] == "success"')&&src.includes('jobs["jobs"][0]["conclusion"] == "success"'));
 check("no alternate journal path activated",src.includes("assert aid == 17892508186 and aid == PACKED_ARTIFACT")&&!c.originals.some(x=>x.id===17892508186));
 check("raw archive preserved before zip parse",src.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<src.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
 check("large pack body unchanged",a.find(x=>x.name==="add_large_packed_member").definition===b.find(x=>x.name==="add_large_packed_member").definition);
 check("limits unchanged",["PART = 4 * 1024**2","MAX_EXPANDED = 512 * 1024**2","MAX_MEMBER = 64 * 1024**2","resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))","resource.setrlimit(resource.RLIMIT_CPU, (600, 600))","signal.setitimer(signal.ITIMER_REAL, 1200)"].every(x=>old.includes(x)&&src.includes(x)));
 check("external wall unchanged",wf.includes("1260s python3")&&wf.includes("timeout-minutes: 30"));
 check("first attempt branch and history guards",["assert os.environ[\"GITHUB_RUN_ATTEMPT\"] == \"1\"","assert current[\"run_attempt\"] == 1","assert prior[\"total_count\"] == len(prior[\"workflow_runs\"]) == 1"].every(x=>src.includes(x)));
 check("fixed selected members unchanged",contract.selected_primary_members.every(x=>old.includes(x)&&src.includes(x)));
 check("no semantic acceptance flag",src.includes('"distinct_Sixth_on_Carry625_semantic_admission_performed": False')&&wf.includes("r['distinct_Sixth_on_Carry625_semantic_admission_performed'] is False"));
 check("path filter includes new control",wf.includes(c.control_prefix+"/**")&&wf.includes(c.control_prefix+"/publish_original_artifacts.py"));
 check("fixed output prefix",src.includes('PREFIX = "'+c.output_prefix+'"'));
 check("collector makes no compiler or checker call",!/(?:subprocess|os\.system|lake |lean4checker)/.test(src));
 return{schema:"p196.e8.sixth-intake02.collector-author-static.v1",status:"PASS_CONTROLS_STATIC_ONLY_UNEXECUTED",check_count:checks.length,checks,changed_declarations:changed,source:G.textPin(src),workflow:G.textPin(wf),originals_unrequested:true,actual625:null};
})
