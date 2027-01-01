function checkCausalFiniteBudget(budget,scope,controllerIdentity,policy){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(name,x)=>{checks.push({name,pass:!!x});if(!x)throw Error(name);};
 check("selected controller",same(budget.controller,controllerIdentity));check("target4/context12/no donors",budget.source_count===4&&budget.copy_count===12&&budget.archive_donors===0);
 check("original finite guards",budget.limits.per_process_seconds===1200&&budget.limits.address_space_bytes===8589934592&&budget.limits.threads===1&&budget.limits.cohort_budget_seconds===19800&&budget.limits.job_timeout_seconds===21600&&budget.limits.request_cap===750&&budget.limits.entry_request_reserve===150&&budget.limits.artifact_controller_cap===15&&budget.limits.artifact_total_cap===16);
 check("nineteen original pins",Object.keys(policy.pins).length===19);check("fixed exact chain",same(scope.selected_edges.map(e=>[e.consumer_index,e.provider_index]),[[2,1],[3,2],[4,3]]));
 const fixed=1+1+7+14+1+2+12+12+19-1,preflight=3+4;
 check("immutable68",fixed===68&&budget.immutable_GETs.total===fixed);check("preflight7",preflight===7&&budget.continuation_preflight_GETs.total===preflight);
 check("guard time180within240",budget.continuation_guard_budget.maximum_total_seconds_per_target===180&&budget.continuation_guard_budget.existing_post_entry_metadata_reserve_seconds===240&&budget.continuation_guard_budget.entry_cutoff_rechecked_after_initial_authority_reads===true);
 function expected(stages,worst){
  const entered=[],pass=[],status=[];let processes=0,entryGET=0;
  for(let i=0;i<4;i++){entered[i]=i===0||pass[i-1];pass[i]=entered[i]&&stages[i]===3;status[i]=entered[i]?["compile_rejected","checker_rejected","audit_rejected","full_PASS"][stages[i]]:"UNENTERED_BLOCKED";if(entered[i]){const n=worst?3:Math.min(3,stages[i]+1);processes+=n;entryGET+=i===0?3:4+4*n;}}
  const artifacts=3+2*entered.filter(Boolean).length;
  return{entered,pass,status,processes,entryGET,artifacts,normal:fixed+4+preflight+9+entryGET+artifacts,conservative:fixed+4+preflight+104+entryGET+3*artifacts};
 }
 check("16 outcome rows",budget.outcome_masks.length===16);for(let mask=0;mask<16;mask++){const q=budget.outcome_masks[mask],choices=Array.from({length:4},(_,i)=>Boolean(mask&(1<<i))),e=expected(choices.map(v=>v?3:0),true);check("outcome"+mask,same(q.pass_choices,choices)&&same(q.entered,e.entered)&&same(q.effective_passes,e.pass)&&q.project_processes===e.processes&&q.entry_GETs===e.entryGET&&q.controller_artifacts===e.artifacts&&q.normal_GETs===e.normal&&q.conservative_GETs===e.conservative);}
 check("256 stage rows",budget.stage_patterns.length===256);for(let code=0;code<256;code++){const q=budget.stage_patterns[code],stages=Array.from({length:4},(_,i)=>(code>>(2*i))&3),e=expected(stages,false);check("stage"+code,same(q.stages,stages)&&same(q.entered,e.entered)&&same(q.effective_status,e.status)&&q.project_processes===e.processes&&q.entry_GETs===e.entryGET&&q.controller_artifacts===e.artifacts&&q.normal_GETs===e.normal&&q.conservative_GETs===e.conservative);}
 check("allPASS150/267",budget.normal_all_PASS_GETs===150&&budget.conservative_all_entered_GETs===267);
 check("all outcome caps",budget.outcome_masks.every(q=>q.conservative_GETs<=267&&q.controller_artifacts<=11&&q.project_processes<=12));
 check("all stage caps",budget.stage_patterns.every(q=>q.conservative_GETs<=267&&q.controller_artifacts<=11&&q.project_processes<=12));
 check("five cutoff prefixes",budget.cutoff_prefixes.length===5);for(let k=0;k<=4;k++){const q=budget.cutoff_prefixes[k],entry=k===0?0:3+16*(k-1),a=3+2*k;check("cutoff"+k,q.entered===k&&q.unentered===4-k&&q.project_processes===3*k&&q.entry_GETs===entry&&q.controller_artifacts===a&&q.normal_GETs===fixed+4+preflight+9+entry+a&&q.conservative_GETs===fixed+4+preflight+104+entry+3*a);}
 return{schema:"CAUSAL_THREE_HELD_INDEPENDENT_BUDGET_CHECKS_V1",comparisons:checks.length,failures:0,checks,outcomes:16,stage_patterns:256,cutoff_prefixes:5,normal_GETs:150,conservative_GETs:267,native_executed:false};
}
