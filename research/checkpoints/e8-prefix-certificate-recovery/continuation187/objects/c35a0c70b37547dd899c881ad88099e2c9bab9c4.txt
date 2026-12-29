function verifyLateCollector(x,G){
 const checks=[],C=(name,ok)=>checks.push({name,pass:!!ok}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [kind,before,after,groups]of [["publisher",x.baseline_publisher,x.publisher,x.inverse.publisher_groups],["workflow",x.baseline_workflow,x.workflow,x.inverse.workflow_groups]]){
  let s=before;
  for(const g of groups){const offs=[];let p=0;while((p=s.indexOf(g.before,p))>=0){offs.push(p);p+=g.before.length;}C(kind+"."+g.label+".count",offs.length===g.count);C(kind+"."+g.label+".offsets",same(offs,g.before_offsets));s=s.split(g.before).join(g.after);}
  C(kind+".whole_forward",s===after);
  for(const g of [...groups].reverse())s=s.split(g.after).join(g.before);
  C(kind+".whole_reverse",s===before);
  const p=G.textPin(after),b=G.textPin(before);C(kind+".current_pin",same(p,x.inverse.current[kind]));C(kind+".baseline_pin",same(b,x.inverse.baseline[kind]));
 }
 const b=x.baseline_publisher,p=x.publisher,w=x.workflow;
 C("unchanged_download_and_helpers",b.slice(b.indexOf("class NoRedirect"),b.indexOf("def main():"))===p.slice(p.indexOf("class NoRedirect"),p.indexOf("def main():")));
 for(const line of ["PART = 4 * 1024**2","MAX_EXPANDED = 512 * 1024**2","MAX_MEMBER = 64 * 1024**2","resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))","resource.setrlimit(resource.RLIMIT_CPU, (600, 600))","signal.setitimer(signal.ITIMER_REAL, 1200)","assert 0 < len(infos) <= 10000","assert sum(i.file_size for i in infos) <= MAX_EXPANDED","assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER","assert prior[\"total_count\"] == len(prior[\"workflow_runs\"]) == 1","assert original[\"status\"] == \"completed\" and original[\"conclusion\"] == \"success\""])C("guard."+line,p.includes(line)&&b.includes(line));
 C("receipt_before_data",p.includes("for aid in (18105659421, 18106765683):"));
 C("actual_producer",p.includes('ORIGINAL_RUN = 52427388579')&&p.includes('ORIGINAL_JOB = 162178157340')&&p.includes('ORIGINAL_HEAD = "9a87af99d263e61904b7d245455d4f5a01d22168"'));
 for(const a of x.artifacts.artifacts){const digest=a.digest.replace(/^sha256:/,"");C("artifact."+a.id,p.includes(a.id+": ("+a.size_in_bytes+', "'+digest+'"')&&!a.expired&&a.workflow_run.id===52427388579&&a.workflow_run.head_sha==="9a87af99d263e61904b7d245455d4f5a01d22168");}
 C("producer_terminal",x.terminal.id===52427388579&&x.terminal.head_sha==="9a87af99d263e61904b7d245455d4f5a01d22168"&&x.terminal.run_attempt===1&&x.terminal.status==="completed"&&x.terminal.conclusion==="success");
 C("workflow_size_pin",w.includes("p.stat().st_size == "+G.textPin(p).bytes));
 C("workflow_source_pin",w.includes(G.textPin(p).sha256));
 C("workflow_readwrite_only",w.includes("  contents: write\n  actions: read\n"));
 C("workflow_limit",w.includes("timeout-minutes: 30")&&w.includes("1260s python3"));
 C("publisher_remote_writes_scoped",p.includes('assert path in ("/git/blobs", "/git/trees")'));
 C("no_proof_entrypoints",!p.includes("subprocess")&&!p.includes("exec(")&&!p.includes("eval("));
 C("originals_unrequested",x.originals_state==="UNREQUESTED_ROOT_EXCLUSIVE");
 return{schema:"p196.root.late-terminal-three-preparation01.first-collector.author-controls-checks.v1",status:checks.every(c=>c.pass)?"PASS_LITERAL_DERIVATION_UNEXECUTED":"FAIL",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,no_compiler_or_archive_calls:true};
}