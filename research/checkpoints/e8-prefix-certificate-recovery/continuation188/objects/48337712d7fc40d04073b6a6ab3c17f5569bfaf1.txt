function verifyQ14FailureCollector(x,G){
 const checks=[],C=(name,ok)=>checks.push({name,pass:!!ok}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [kind,before,after,groups] of [["publisher",x.baseline_publisher,x.publisher,x.inverse.publisher_groups],["workflow",x.baseline_workflow,x.workflow,x.inverse.workflow_groups]]){
  let s=before;
  for(const g of groups){const offs=[];let p=0;while((p=s.indexOf(g.before,p))>=0){offs.push(p);p+=g.before.length;}C(kind+"."+g.label+".count",offs.length===g.count&&g.count>0);C(kind+"."+g.label+".offsets",same(offs,g.before_offsets));s=s.split(g.before).join(g.after);}
  C(kind+".whole_forward",s===after);for(const g of [...groups].reverse())s=s.split(g.after).join(g.before);C(kind+".whole_reverse",s===before);
  C(kind+".current_pin",same(G.textPin(after),x.inverse.current[kind]));C(kind+".baseline_pin",same(G.textPin(before),x.inverse.baseline[kind]));
 }
 const b=x.baseline_publisher,p=x.publisher,w=x.workflow,bw=x.baseline_workflow;
 C("unchanged_download_and_helpers",b.slice(b.indexOf("class NoRedirect"),b.indexOf("def main():"))===p.slice(p.indexOf("class NoRedirect"),p.indexOf("def main():")));
 for(const line of ["PART = 4 * 1024**2","MAX_EXPANDED = 512 * 1024**2","MAX_MEMBER = 64 * 1024**2","resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))","resource.setrlimit(resource.RLIMIT_CPU, (600, 600))","signal.setitimer(signal.ITIMER_REAL, 1200)","assert 0 < len(infos) <= 10000","assert sum(i.file_size for i in infos) <= MAX_EXPANDED","assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER",'assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"'])C("unchanged_guard."+line,p.includes(line)&&b.includes(line));
 C("only_two_failure_predicates",x.inverse.publisher_groups.filter(g=>g.before.includes('== "success"')).length===2&&x.inverse.publisher_groups.filter(g=>g.after.includes('== "failure"')).length===2);
 C("known_failed_producer_predicate",p.includes('assert original["status"] == "completed" and original["conclusion"] == "failure"')&&b.includes('assert original["status"] == "completed" and original["conclusion"] == "success"'));
 C("known_failed_job_predicate",p.includes('assert jobs["jobs"][0]["conclusion"] == "failure"')&&b.includes('assert jobs["jobs"][0]["conclusion"] == "success"'));
 for(const line of ['test "$PUBLISH_OUTCOME" = success','test "$RECEIPT_OUTCOME" = success',"assert r['status']=='IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF'","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"])C("collector_success_unchanged."+line,w.includes(line)&&bw.includes(line));
 C("receipt_before_data",p.includes("for aid in (18106919690, 18108790951):"));
 C("actual_producer",p.includes("ORIGINAL_RUN = 52432009036")&&p.includes("ORIGINAL_JOB = 162193626629")&&p.includes('ORIGINAL_HEAD = "6c79915a69441dbb8f3c81dc4161273aff60c07d"'));
 C("exact_pair_count",x.artifacts.artifacts.length===2&&same(x.artifacts.artifacts.map(a=>a.id).sort((a,b)=>a-b),[18106919690,18108790951]));
 for(const a of x.artifacts.artifacts){const digest=a.digest.replace(/^sha256:/,"");C("artifact."+a.id,p.includes(a.id+": ("+a.size_in_bytes+', "'+digest+'"')&&!a.expired&&a.workflow_run.id===52432009036&&a.workflow_run.head_sha==="6c79915a69441dbb8f3c81dc4161273aff60c07d");}
 C("producer_terminal",x.terminal.id===52432009036&&x.terminal.head_sha==="6c79915a69441dbb8f3c81dc4161273aff60c07d"&&x.terminal.run_attempt===1&&x.terminal.status==="completed"&&x.terminal.conclusion==="failure");
 C("producer_workflow",x.terminal.path===".github/workflows/research-e8-hosted-fourteen-seventh-boundary-carry625-03.yml"&&x.terminal.head_branch==="research/e8-hosted-fourteen-seventh-boundary-carry625-03");
 C("job_terminal",x.jobs.jobs.length===1&&x.jobs.jobs[0].id===162193626629&&x.jobs.jobs[0].status==="completed"&&x.jobs.jobs[0].conclusion==="failure");
 C("workflow_size_pin",w.includes("p.stat().st_size == "+G.textPin(p).bytes));C("workflow_source_pin",w.includes(G.textPin(p).sha256));
 C("workflow_readwrite_only",w.includes("  contents: write\n  actions: read\n"));C("workflow_limits",w.includes("timeout-minutes: 30")&&w.includes("1260s python3"));
 C("publisher_remote_writes_scoped",p.includes('assert path in ("/git/blobs", "/git/trees")'));
 C("no_proof_entrypoints",!p.includes("subprocess")&&!p.includes("exec(")&&!p.includes("eval("));
 C("originals_unrequested",x.originals_state==="UNREQUESTED_ROOT_EXCLUSIVE");
 C("parent_root187",x.parent==="ceeccea29498979213caa607ea21c1b479b732e0"&&x.base_tree==="68db3033c22b31b84e00f969228f70cd15906877");
 return{schema:"p196.root.q14-native03.first-collector.author-controls-checks.v1",status:checks.every(c=>c.pass)?"PASS_LITERAL_DERIVATION_UNEXECUTED":"FAIL",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,no_compiler_or_archive_calls:true};
}