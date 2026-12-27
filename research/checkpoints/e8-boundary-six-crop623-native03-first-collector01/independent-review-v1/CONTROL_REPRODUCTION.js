(function verifyBoundary03Collector(x,G,R) {
 const checks=[],ck=(name,ok,detail)=>{if(!ok)throw Error(name);checks.push({check:name,result:"PASS",detail});};
 const {p,api,inv,contract,terminal,artifacts,source,workflow,oldSource,oldWorkflow}=x;
 const count=(s,t)=>s.split(t).length-1;
 ck("publisher exact pin",R.eq(G.textPin(source),p.publisher),p.publisher);
 ck("workflow exact pin",R.eq(G.textPin(workflow),p.workflow_source),p.workflow_source);
 ck("baseline publisher exact pin",R.eq(G.textPin(oldSource),p.executed_baseline.publisher),p.executed_baseline.publisher);
 ck("baseline workflow exact pin",R.eq(G.textPin(oldWorkflow),p.executed_baseline.workflow),p.executed_baseline.workflow);
 ck("API current publisher pin",R.eq(api.publisher,p.publisher),api.publisher);
 ck("API baseline publisher pin",R.eq(api.baseline_publisher,p.executed_baseline.publisher),api.baseline_publisher);
 ck("API current workflow pin",R.eq(api.workflow,p.workflow_source),api.workflow);
 ck("API baseline workflow pin",R.eq(api.baseline_workflow,p.executed_baseline.workflow),api.baseline_workflow);
 const summaries=[];
 for(const [kind,b,a,wantedGroups,wantedRegions] of [["publisher",oldSource,source,8,11],["workflow",oldWorkflow,workflow,5,14]]) {
  const z=inv[kind];ck(kind+" exact group count",z.groups.length===wantedGroups,{count:z.groups.length});
  ck(kind+" exact region count",z.regions.length===wantedRegions,{count:z.regions.length});
  let f=b;for(const g of z.groups){ck(kind+" old literal count "+g.name,count(f,g.old_text)===g.count,g);f=f.split(g.old_text).join(g.new_text);}
  ck(kind+" complete forward group identity",f===a,{groups:wantedGroups});
  let r=a;for(const g of [...z.groups].reverse()){ck(kind+" reverse literal count "+g.name,count(r,g.new_text)===g.count,g);r=r.split(g.new_text).join(g.old_text);}
  ck(kind+" complete reverse group identity",r===b,{groups:wantedGroups});
  let oldAt=0,newAt=0,ff="",rr="";const regions=[...z.regions].sort((u,v)=>u.old_start_utf16-v.old_start_utf16);
  for(const [i,e]of regions.entries()){
   ck(kind+" full old region "+i,e.old_end_utf16===e.old_start_utf16+e.old_text.length&&b.slice(e.old_start_utf16,e.old_end_utf16)===e.old_text,e);
   ck(kind+" full new region "+i,e.new_end_utf16===e.new_start_utf16+e.new_text.length&&a.slice(e.new_start_utf16,e.new_end_utf16)===e.new_text,e);
   ck(kind+" unchanged intervening bytes "+i,b.slice(oldAt,e.old_start_utf16)===a.slice(newAt,e.new_start_utf16),{oldAt,newAt});
   ff+=b.slice(oldAt,e.old_start_utf16)+e.new_text;rr+=a.slice(newAt,e.new_start_utf16)+e.old_text;
   oldAt=e.old_end_utf16;newAt=e.new_end_utf16;
  }
  ck(kind+" unchanged tail",b.slice(oldAt)===a.slice(newAt),{oldAt,newAt});
  ff+=b.slice(oldAt);rr+=a.slice(newAt);ck(kind+" full exact region inverse",ff===a&&rr===b,{regions:wantedRegions});
  summaries.push({kind,groups:wantedGroups,regions:wantedRegions,identity_regions:regions.filter(e=>e.old_text===e.new_text).length});
 }
 const starts=[...source.matchAll(/^(?:class|def) ([A-Za-z_]\w*)[(:]/gm)].map(m=>({name:m[1],at:m.index}));
 ck("complete nine top-level declarations",R.eq(starts.map(d=>d.name),["NoRedirect","sha","git_blob","save","stop","request","upload_blob","download","main"]),starts);
 ck("API complete declaration order",R.eq(api.declarations.map(d=>d.name),starts.map(d=>d.name)),{count:api.declarations.length});
 let unchanged=0;
 for(const [i,d]of api.declarations.entries()){
  const end=i+1<starts.length?starts[i+1].at:source.indexOf("\nif __name__");
  ck("exact whole declaration "+d.name,d.start_utf16===starts[i].at&&d.end_utf16===end&&source.slice(d.start_utf16,d.end_utf16)===d.text&&R.eq(G.textPin(d.text),d.pin),d.pin);
  ck("exact baseline whole declaration "+d.name,oldSource.slice(d.baseline.start_utf16,d.baseline.end_utf16)===d.baseline.text&&R.eq(G.textPin(d.baseline.text),d.baseline.pin),d.baseline.pin);
  ck("unchanged complete signature "+d.name,d.text.split("\n")[0]===d.baseline.text.split("\n")[0],{signature:d.text.split("\n")[0]});
  ck("truthful body equality "+d.name,d.unchanged===(d.text===d.baseline.text),{unchanged:d.unchanged});
  if(d.unchanged)unchanged++;
 }
 ck("eight generic declarations unchanged",unchanged===8,{unchanged});
 const blocks=[
 ["flush","        def flush():","        def add("],
 ["add","        def add(","        for aid in sorted(EXPECTED):"],
 ["whole archive loop","        for aid in sorted(EXPECTED):","\n        flush()"]
 ];
 const spans=[];
 for(const [name,start,end]of blocks){const si=source.indexOf(start),ei=source.indexOf(end,si+start.length),bi=oldSource.indexOf(start),be=oldSource.indexOf(end,bi+start.length);ck("complete unchanged "+name,si>=0&&ei>si&&bi>=0&&be>bi&&source.slice(si,ei)===oldSource.slice(bi,be),{current_start:si,current_end:ei,baseline_start:bi,baseline_end:be,pin:G.textPin(source.slice(si,ei))});spans.push({name,text:source.slice(si,ei),pin:G.textPin(source.slice(si,ei)),current_start:si,current_end:ei,baseline_start:bi,baseline_end:be});}
 const expectedProducer={head:"adf6d1103ca156ef5c6b2357f3146e17ac026d87",run:52156462208,job:161279167155,attempt:1,branch:"research/e8-hosted-boundary-six-crop623-03",workflow:".github/workflows/research-e8-hosted-boundary-six-crop623-03.yml",status:"completed",conclusion:"failure"};
 ck("exact producer identity",R.eq(p.producer,expectedProducer),p.producer);
 for(const k of ["head","run","job","attempt","status","conclusion"])ck("terminal identity "+k,terminal[k]===p.producer[k],{value:terminal[k]});
 ck("one failed producer job",terminal.metadata.jobs.length===1&&terminal.metadata.jobs[0].id===p.producer.job&&terminal.metadata.jobs[0].conclusion==="failure",{job:p.producer.job});
 ck("same contract producer",R.eq(contract.producer,p.producer),contract.producer);
 const selected=[{id:17994589787,bytes:379,sha256:"5d0f70870f2f454edd6b0bd3366d663a49d5e9dad7ed2b09f505b7a3daf86a23",role:"original_upload_receipt"},{id:17995018342,bytes:113054732,sha256:"f1fed0937bbd1e898f5f3606ac8883501ba33c2f1298acb79dee49999384cf53",role:"original_output"}];
 ck("exact selected pair",R.eq(p.selected_originals,selected)&&R.eq(contract.selected_originals,selected),selected);
 ck("receipt then data sorted order",R.eq(p.download_order,selected.map(a=>a.id))&&R.eq(contract.download_order,p.download_order)&&p.download_order[0]<p.download_order[1],p.download_order);
 const actual=[...source.matchAll(/^    (\d+): \((\d+), "([a-f0-9]{64})", "([^"]+)"\),$/gm)].map(m=>({id:Number(m[1]),bytes:Number(m[2]),sha256:m[3],role:m[4]}));
 ck("source exact expected tuple",R.eq(actual,selected),actual);
 for(const row of selected){const a=artifacts.artifacts.find(a=>a.id===row.id);ck("full original metadata binding "+row.id,!!a&&a.size_in_bytes===row.bytes&&a.digest==="sha256:"+row.sha256&&a.expired===false&&a.workflow_run.id===p.producer.run&&a.workflow_run.head_sha===p.producer.head&&a.workflow_run.head_branch===p.producer.branch,{id:row.id,name:a?.name});}
 const caps={cpu_affinity:1,address_space_bytes:1073741824,cpu_seconds:600,internal_wall_seconds:1200,external_wall_seconds:1260,job_minutes:30,part_bytes:4194304,expanded_bytes:536870912,regular_member_bytes:67108864,member_count:10000};
 ck("all unchanged resource caps",R.eq(p.limits,caps)&&R.eq(contract.limits,caps),caps);
 const exactSourceGuards=[
 'PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2',
 'if not __debug__: raise RuntimeError("Python optimization is forbidden")',
 'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"',
 'assert os.environ["GITHUB_JOB"] == "preserve"','assert not out.exists()',
 'os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))',
 'resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)',
 'assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
 'assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]',
 'assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1',
 'assert original["status"] == "completed" and original["conclusion"] == "failure"',
 'assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB',
 'assert jobs["jobs"][0]["conclusion"] == "failure"',
 'assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]',
 'assert a["digest"] == "sha256:" + digest','assert a["workflow_run"]["id"] == ORIGINAL_RUN',
 'assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD','assert len(data) == size and sha(data) == digest',
 'assert path in ("/git/blobs", "/git/trees")',
 'if origin.get("opaque_original_zip"): text = None','for aid in sorted(EXPECTED):',
 'assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED',
 'assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER',
 'assert len(raw) == info.file_size','raise RuntimeError("Immutable metadata publication failed; original receipt is authoritative") from None'
 ];
 for(const [i,t]of exactSourceGuards.entries())ck("preserved executable guard "+i,source.includes(t)&&oldSource.includes(t),{text:t});
 const pyArchive=spans.find(s=>s.name==="whole archive loop").text;
 const preserve=pyArchive.indexOf('            flush()'),open=pyArchive.indexOf('            with zipfile.ZipFile'),dir=pyArchive.indexOf('                directory ='),dirFlush=pyArchive.indexOf('                flush()',dir),bound=pyArchive.indexOf('                assert 0 < len(infos)'),read=pyArchive.indexOf('                    raw = z.read(info)');
 ck("per-archive raw preservation before inspection",preserve>=0&&open>preserve,{preserve,open});
 ck("directory saved before unchanged bounds and reads",dir>open&&dirFlush>dir&&bound>dirFlush&&read>bound,{dir,dirFlush,bound,read});
 ck("no nested archive expansion",count(source,"zipfile.ZipFile(")===1,{count:count(source,"zipfile.ZipFile(")});
 ck("no original log request",!source.includes('"/logs"')&&!source.includes("logs_url"),{original_log_requests:0});
 ck("no publisher commit/ref write calls",!source.includes('request("/git/refs')&&!source.includes('request("/git/commits", "POST"'),{post_allowlist:["/git/blobs","/git/trees"]});
 const wfGuards=["persist-credentials: false","fetch-depth: 1","sparse-checkout-cone-mode: false","cancel-in-progress: false","timeout-minutes: 30","PYTHONOPTIMIZE: '0'","timeout --signal=TERM --kill-after=30s 1260s","p.stat().st_size == 15174",p.publisher.sha256,"if: always()","if-no-files-found: error","retention-days: 90","test \"$PUBLISH_OUTCOME\" = success","test \"$RECEIPT_OUTCOME\" = success","assert r['status']=='IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF'","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']"];
 for(const [i,t]of wfGuards.entries())ck("workflow effective guard "+i,workflow.includes(t),{text:t});
 ck("one exact runtime checkout path",workflow.includes("/"+p.controls+"/publish_original_artifacts.py")&&workflow.split("\n").filter(l=>/^            \//.test(l)).length===1,{path:p.controls+"/publish_original_artifacts.py"});
 ck("exact source output prefix",source.includes('PREFIX = "'+p.prefix+'"'),{prefix:p.prefix});
 ck("exact source collector branch",source.includes('BRANCH = "'+p.branch+'"'),{branch:p.branch});
 ck("exact source collector workflow",source.includes('WORKFLOW = "'+p.workflow+'"'),{workflow:p.workflow});
 ck("exact producer branch guard",source.includes('assert original["head_branch"] == "'+p.producer.branch+'"'),{branch:p.producer.branch});
 ck("exact producer workflow guard",source.includes('assert original["path"] == "'+p.producer.workflow+'"'),{path:p.producer.workflow});
 ck("no changed acceptance or proof scope",p.new_accepted_endpoints===0&&p.proof_actions===0&&p.intake_actions===0&&contract.new_accepted_endpoints===0,{new_accepted_endpoints:0});
 return {schema:"e8-boundary03-first-native-result-collector-independent-static-checks-v1",status:"PASS_SOURCE_CONTROL_API_AND_EXACT_INVERSES_ONLY_UNINVOKED",checks,check_count:checks.length,summaries,complete_unchanged_spans:spans};
})
