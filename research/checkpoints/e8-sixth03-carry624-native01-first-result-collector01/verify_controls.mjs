export function verifySixthFirstResult(a, cfg, textPin, treeHash) {
 const checks=[], ck=(label,pass,evidence)=>checks.push({label,pass:!!pass,evidence});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(x,y)=>JSON.stringify(norm(x))===JSON.stringify(norm(y));
 for(const [role,v] of Object.entries(a)) if(v&&typeof v.text==="string") ck("complete text identity "+role,eq(textPin(v.text),v.pin),v.pin);
 function replay(base,current,d,label) {
  ck(label+" selected baseline",eq(textPin(base),d.baseline),d.baseline);
  ck(label+" selected current",eq(textPin(current),d.current),d.current);
  let s=base;
  for(const [i,g] of d.groups.entries()){
   ck(label+" group input "+i,eq(textPin(s),g.input),g.input);
   let t=s; for(const r of [...g.regions].reverse()){
    ck(label+" before region "+i+"@"+r.before_start_utf16,t.slice(r.before_start_utf16,r.before_end_utf16)===r.before,r);
    t=t.slice(0,r.before_start_utf16)+r.after+t.slice(r.before_end_utf16);
   }
   ck(label+" literal occurrence count "+i,s.split(g.before).length-1===g.occurrences&&g.regions.length===g.occurrences,g.occurrences);
   ck(label+" literal/region equivalence "+i,t===s.split(g.before).join(g.after),g.label);
   ck(label+" group output "+i,eq(textPin(t),g.output),g.output);
   s=t;
  }
  ck(label+" complete forward",s===current,textPin(s));
  for(const [i,g] of [...d.groups].reverse().entries()){
   ck(label+" reverse input "+i,eq(textPin(s),g.output),g.output);
   for(const r of [...g.regions].reverse()){
    ck(label+" after region "+i+"@"+r.after_start_utf16,s.slice(r.after_start_utf16,r.after_end_utf16)===r.after,r);
    s=s.slice(0,r.after_start_utf16)+r.before+s.slice(r.after_end_utf16);
   }
   ck(label+" reverse output "+i,eq(textPin(s),g.input),g.input);
  }
  ck(label+" complete reverse",s===base,textPin(s));
 }
 const p=a.publisher.text,w=a.workflow.text,api=a.api.json,iv=a.inverse.json,m=a.producer_metadata.json,pr=a.producer_packet.json,co=a.contract.json,sc=a.scope.json,req=a.required_records.json,plan=a.frozen_plan.json;
 replay(a.baseline_publisher.text,p,iv.source,"publisher"); replay(a.baseline_workflow.text,w,iv.workflow,"workflow");
 ck("exact source group labels",eq(iv.source.groups.map(g=>g.label),["description","collector_identity","producer_run","producer_job","producer_head","selected_original_pair","output_prefix","producer_identity","producer_run_conclusion","producer_job_conclusion"]),iv.source.groups.map(g=>g.label));
 ck("exact workflow group labels",eq(iv.workflow.groups.map(g=>g.label),["description","collector_identity","control_directory","publisher_byte_guard","publisher_sha256_guard"]),iv.workflow.groups.map(g=>g.label));
 for(const d of api.declarations){
  for(const [side,s] of [["baseline",a.baseline_publisher.text],["current",p]]){
   const v=d[side]; ck("full declaration slice "+side+" "+d.name,s.slice(v.start_utf16,v.end_utf16)===v.text&&eq(textPin(v.text),v.pin),{start:v.start_utf16,end:v.end_utf16,pin:v.pin});
  }
  ck("declared unchanged flag "+d.name,d.unchanged===(d.baseline.text===d.current.text),d.unchanged);
 }
 ck("exact nine top-level declarations",eq(api.declarations.map(d=>d.name),["NoRedirect","sha","git_blob","save","stop","request","upload_blob","download","main"]),api.declarations.map(d=>d.name));
 ck("eight unchanged generic declarations",api.generic_declarations_unchanged.length===8&&api.declarations.filter(d=>d.unchanged).length===8,api.generic_declarations_unchanged);
 for(const d of [...api.nested_functions,api.archive_loop]){
  for(const [side,s] of [["baseline",a.baseline_publisher.text],["current",p]]){
   const v=d[side];ck("exact nested/loop slice "+side+" "+d.name,s.slice(v.start_utf16,v.end_utf16)===v.text&&eq(textPin(v.text),v.pin),{start:v.start_utf16,end:v.end_utf16,pin:v.pin});
  }
  ck("unchanged nested/loop "+d.name,d.unchanged&&d.baseline.text===d.current.text,d.current.pin);
 }
 ck("entrypoint exact",api.entrypoint.baseline===api.entrypoint.current&&p.endsWith(api.entrypoint.current),api.entrypoint.current);
 const exactConstants=[
  'REPO = "'+cfg.repository+'"','BRANCH = "'+cfg.branch+'"','WORKFLOW = "'+cfg.workflow_path+'"',
  'ORIGINAL_RUN = '+cfg.producer_run,'ORIGINAL_JOB = '+cfg.producer_job,'ORIGINAL_HEAD = "'+cfg.producer_head+'"','PREFIX = "'+cfg.prefix+'"'
 ];
 for(const t of exactConstants)ck("exact selected constant "+t,p.includes(t+"\n"),t);
 const ids=[...cfg.selected_originals].sort((x,y)=>x.id-y.id).map(x=>x.id);
 const match=p.match(/EXPECTED = \{\n([\s\S]*?)\n\}/);
 ck("only two exact selected originals",!!match&&match[1].split("\n").length===2&&cfg.selected_originals.every(x=>match[1].includes("    "+x.id+": ("+x.bytes+', "'+x.sha256+'", "'+x.label+'"),')),ids);
 ck("receipt first",eq(ids,[18002476681,18002532410])&&eq(co.download_order,ids),co.download_order);
 ck("metadata exact producer",m.run.id===cfg.producer_run&&m.run.head_sha===cfg.producer_head&&m.run.run_attempt===1&&m.run.status==="completed"&&m.run.conclusion==="success",co.producer);
 ck("metadata exact job",m.jobs.jobs.length===1&&m.jobs.jobs[0].id===cfg.producer_job&&m.jobs.jobs[0].run_id===cfg.producer_run&&m.jobs.jobs[0].conclusion==="success",m.jobs.jobs.map(j=>({id:j.id,run:j.run_id,conclusion:j.conclusion})));
 ck("metadata producer branch/path",p.includes('original["head_branch"] == "'+m.run.head_branch+'"')&&p.includes('original["path"] == "'+m.run.path+'"'),{branch:m.run.head_branch,path:m.run.path});
 ck("both success guards",p.includes('original["status"] == "completed" and original["conclusion"] == "success"')&&p.includes('jobs["jobs"][0]["conclusion"] == "success"'),"run and job");
 ck("producer execution/tree",a.producer_execution.sha===cfg.producer_head&&a.producer_execution.tree.sha===m.run.head_commit.tree_id,co.producer.tree);
 for(const x of cfg.selected_originals){
  const row=m.artifacts.artifacts.find(z=>z.id===x.id);
  ck("artifact metadata full identity "+x.id,!!row&&row.name===x.name&&row.size_in_bytes===x.bytes&&row.digest==="sha256:"+x.sha256&&!row.expired&&row.workflow_run.id===cfg.producer_run&&row.workflow_run.head_sha===cfg.producer_head,x);
 }
 ck("no fresh original consumption claimed",co.original_authority_state==="UNREQUESTED_ROOT_RESERVED"&&co.collector_execution===null&&co.result_admission===null,co.original_authority_state);
 ck("own log explicitly permanently consumed",co.original_job_log.state==="CONSUMED_FOREVER"&&co.original_job_log.never_request&&co.original_job_log.guard.git_blob===a.producer_log_guard.pin.git_blob&&a.producer_log_guard.json.retry===false&&a.producer_log_guard.json.run===cfg.producer_run,co.original_job_log);
 ck("historical metadata own-log qualification",co.original_job_log.historical_metadata_own_log_field===m.own_log&&co.original_job_log.historical_field_precedes_root_acquisition===true,m.own_log);
 const guards=[
  'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"','assert os.environ["GITHUB_JOB"] == "preserve"',
  'assert not out.exists()','assert current["run_attempt"] == 1','prior["total_count"] == len(prior["workflow_runs"]) == 1',
  'assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1',
  'assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB',
  'assert a["digest"] == "sha256:" + digest','assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD',
  'assert a["workflow_run"]["id"] == ORIGINAL_RUN','assert len(data) == size and sha(data) == digest',
  'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))',
  'signal.setitimer(signal.ITIMER_REAL, 1200)','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})',
  'PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2',
  'assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED',
  'assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER',
  'assert path in ("/git/blobs", "/git/trees")','FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY'
 ];
 for(const g of guards)ck("unchanged runtime guard "+g,p.includes(g)&&a.baseline_publisher.text.includes(g),g);
 ck("raw archive preservation precedes ZIP inspection",p.indexOf('flush()\n            STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<p.indexOf('with zipfile.ZipFile(io.BytesIO(data)) as z:'),"whole archive raw bytes before central directory");
 ck("complete directory flushed before size guard",p.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<p.indexOf('assert 0 < len(infos) <= 10000'),"directory observation before extraction guards");
 ck("no original log request",!p.includes('"/logs"')&&!p.includes('"/actions/jobs/"'),"original log endpoint absent");
 ck("no direct subprocess/proof runner",!/(?:import subprocess|subprocess\.|os\.system|exec\(|eval\()/.test(p),"source scanner plus complete generic inverse");
 ck("workflow size and SHA guards",w.includes("p.stat().st_size == "+a.publisher.pin.bytes)&&w.includes(a.publisher.pin.sha256),a.publisher.pin);
 const consumer=cfg.control_dir+"/publish_original_artifacts.py";
 const sparse=w.match(/sparse-checkout: \|\n([\s\S]*?)          sparse-checkout-cone-mode:/);
 ck("exact one sparse runtime consumer",!!sparse&&sparse[1].trim()==="/"+consumer,consumer);
 for(const t of ["pathlib.Path('"+consumer+"')","1260s python3 "+consumer,"timeout-minutes: 30","--kill-after=30s","persist-credentials: false","fetch-depth: 1","ast.parse(p.read_text(encoding='utf-8'))"])ck("workflow literal "+t,w.includes(t),t);
 ck("path filter contains the actual publisher",w.includes("      - "+cfg.control_dir+"/**")&&w.includes("      - "+cfg.workflow_path),[cfg.control_dir,cfg.workflow_path]);
 ck("workflow and branch exact",w.includes("branches: ["+cfg.branch+"]")&&w.includes("refs/heads/"+cfg.branch),cfg.branch);
 const baseline=a.baseline_authority.json;
 ck("actual successful baseline authority",baseline.selected_execution.sha===a.baseline_terminal.json.execution&&a.baseline_terminal.json.run_id===52161349484&&a.baseline_terminal.json.job_id===161294776193&&a.baseline_publication.json.publisher_commit===baseline.selected_execution.sha&&a.baseline_publication.json.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF",baseline.selected_execution.sha);
 ck("baseline publisher used in actual execution",a.baseline_publication.json.publisher_source_sha256===a.baseline_publisher.pin.sha256,a.baseline_publisher.pin);
 for(const b of baseline.fresh_complete_control_path_bindings){
  ck("complete executed path "+b.path,b.exists&&b.entry.type==="blob",b.entry);
  for(const node of b.chain)ck("canonical executed ancestor "+b.path+" "+node.path,treeHash(node.complete_entries)===node.tree,node.tree);
 }
 ck("producer source-control review authority",a.producer_control_review.json.packet.git_blob===a.producer_packet.pin.git_blob,a.producer_control_review.pin);
 ck("frozen one-target identity",eq(plan.target_order,pr.scope.target_order)&&plan.target_order.length===1&&Object.keys(plan.modules).length===1,plan.target_order);
 const target=plan.modules[plan.target_order[0]];
 ck("exact current Sixth03 source and one endpoint",target.sha256===pr.scope.source.sha256&&target.bytes===pr.scope.source.bytes&&eq(target.endpoints,[a.source_contract.json.source_public_type.name]),target);
 ck("accepted Carry input-only",target.imports.length===1&&target.imports[0]==="P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"&&!plan.target_order.includes(target.imports[0]),target.imports);
 ck("complete required104 record pin",eq(a.required_records.pin,pr.scope.accepted_required)&&req.count===104&&Object.keys(req.records).length===104,a.required_records.pin);
 ck("exact Carry-on-Tail624 input",eq(req.input,plan.native_input)&&req.input.pairs===624&&req.input.modules_sha256==="798c4f16c5d4ec6457413d7e0146dd2dc5c8ab243c1dab2bb1905f08f3d3b713",req.input);
 ck("complete required per-target names",eq(Object.keys(req.records).sort(),req.per_target[plan.target_order[0]].names.slice().sort()),Object.keys(req.records).length);
 const order=a.source_contract.json.accepted_topological_order;
 ck("accepted topological list matches104",order.length===104&&new Set(order).size===104&&eq(order.slice().sort(),Object.keys(req.records).sort()),order.length);
 for(const [name,r] of Object.entries(req.records)){
  ck("complete accepted record "+name,typeof r.source==="string"&&typeof r.object==="string"&&/^[0-9a-f]{64}$/.test(r.source_sha256)&&/^[0-9a-f]{64}$/.test(r.object_sha256)&&Array.isArray(r.imports)&&(Array.isArray(r.endpoints)||(!Object.prototype.hasOwnProperty.call(r,"endpoints")&&r.provenance?.kind==="EXACT_EXISTING_PAIR_FROM_ACCEPTED_MASTER"&&r.provenance.original_binding.source===r.source&&r.provenance.original_binding.object===r.object&&r.provenance.original_binding.source_sha256===r.source_sha256&&r.provenance.original_binding.object_sha256===r.object_sha256&&eq(r.provenance.original_binding.imports,r.imports))),textPin(JSON.stringify(r)));
  for(const dep of r.imports.filter(x=>x.startsWith("P196.")))ck("accepted dependency order "+name+" -> "+dep,order.indexOf(dep)>=0&&order.indexOf(dep)<order.indexOf(name),dep);
 }
 ck("no accepted recompilation or replay",pr.scope.accepted_proof_recompilation===false&&pr.scope.accepted_object_replay===false&&plan.scope.accepted_sources_recompiled===false&&plan.scope.accepted_sources_replayed===false,"unchanged one-target scope");
 ck("current collection does not claim kernel credit",co.new_accepted_modules===0&&co.new_accepted_endpoints===0&&co.result_admission===null&&sc.fresh_mathematical_or_kernel_claim===false,co.P196_status);
 return {schema:"p196.e8-sixth03-native-result-first-collector-author-checks.v1",checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass)};
}
