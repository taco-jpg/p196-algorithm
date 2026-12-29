async function collectOriginalPairData(){
 const u=eval("("+load("root198_unwrap_code")+")"),p="rootPairDATA_current",head=load(p+"_activation_head");
 if(!head)throw Error("No pair DATA activation");
 let run=load(p+"_run");
 if(!run){const list=u(await tools.mcp__codex_apps__github_fetch_commit_workflow_runs({repo_full_name:"taco-jpg/p196-algorithm",commit_sha:head,event:"push"}));store(p+"_workflow_runs",list);const name=load(p+"_files")["WORKFLOW.yml.txt"].split("\n")[0].slice(6),rows=list.workflow_runs.filter(x=>x.name===name&&(x.head_sha===undefined||x.head_sha===head));if(rows.length!==1)return {status:"WAITING_UNIQUE_PAIR_DATA_WORKFLOW",rows:list.workflow_runs.map(x=>({id:x.id,name:x.name,status:x.status}))};run=rows[0];store(p+"_run",run);}
 const jobs=u(await tools.mcp__codex_apps__github_fetch_workflow_run_jobs({repo_full_name:"taco-jpg/p196-algorithm",run_id:run.id}));store(p+"_jobs",jobs);
 if(jobs.jobs.length>2)throw Error("Unexpected extra DATA matrix jobs");
 const out=[];
 for(const scope of ["237t1","240diag1"]){
  const matches=jobs.jobs.filter(x=>x.name==="preserve ("+scope+")");if(matches.length!==1){out.push({scope,status:"WAITING_EXACT_MATRIX_JOB"});continue;}
  const job=matches[0],key=p+"_"+scope;store(key+"_job",job);
  if(job.status!=="completed"){out.push({scope,status:job.status,run:run.id,job:job.id});continue;}
  let raw=load(key+"_stdout");
  if(raw===undefined){const r=u(await tools.mcp__codex_apps__github_fetch_workflow_job_logs({repo_full_name:"taco-jpg/p196-algorithm",job_id:job.id}));raw=r.content||r.logs||r.text||r.log;if(typeof raw!=="string")throw Error("No original DATA stdout");store(key+"_stdout",raw);}
  if(job.conclusion!=="success"){out.push({scope,status:"ACTUAL_DATA_FAILED",run:run.id,job:job.id,excerpt:raw.split("\n").filter(x=>/FAILED|Error|error|exit code/.test(x)).slice(-10).map(x=>x.slice(0,1200))});continue;}
  if(load(key+"_intake")?.status==="COMPLETE_ORIGINAL_FAILED_RECEIPT_ZERO_ADMISSION"){out.push({scope,status:"ALREADY_INTAKEN",whole_seconds:load(key+"_intake").whole_original_charge_seconds});continue;}
  const markers={EXTRA:[]};
  for(const line of raw.split(/\r?\n/)){const m=line.match(/P196_DATA237T1240DIAG1_(BOUND|EXTRA|DONE) (\{.*\})\s*$/);if(!m)continue;const value=JSON.parse(m[2]);if(value.scope!==scope)throw Error("Foreign DATA scope");if(m[1]==="EXTRA")markers.EXTRA.push(value);else{if(markers[m[1]])throw Error("Duplicate "+m[1]);markers[m[1]]=value;}}
  if(!markers.BOUND||!markers.DONE||markers.EXTRA.length!==(scope==="237t1"?1:3))throw Error("Incomplete pair DATA markers");
  store(key+"_markers",markers);
  const dec=eval("("+load("root797_public_transport_decoder_stack_safe_code")+")")(raw);store(key+"_decoded",dec);
  const receipt=dec.files.find(x=>x.role==="complete_public_receipt");if(!receipt)throw Error("No complete receipt");
  store(key+"_receipt_raw",receipt.body);store(key+"_receipt",eval("("+load("root199_lossless_json_code")+")")(receipt.body));
  const intake=eval("("+load("root797_intake_original_pair_data_code")+")")(scope);store(key+"_intake",intake);
  out.push({scope,status:intake.status,run:run.id,job:job.id,checks:intake.check_count,whole_seconds:intake.whole_original_charge_seconds,leaf_seconds_not_added:intake.leaf_seconds_not_added,transport_seconds:intake.data_recovery.transport_seconds});
 }
 return {head,run:run.id,results:out};
}
