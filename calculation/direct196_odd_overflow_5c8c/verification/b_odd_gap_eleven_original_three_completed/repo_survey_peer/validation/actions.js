function(){
 const {d,p,e,check,hash,body,read,eq,H}=eval("("+load("JCustody3:ContextSource")+")")();
 const actions=load("JCustody3:NativeActionRecords"),runtime=read("runtime.json"),out="/home/runner/work/_temp/b-odd-gap-eleven-stage-isolated",payload=out+"/payload";
 const axparse=s=>Object.fromEntries([...s.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)].map(m=>[m[1],m[2].split(",").map(x=>x.trim()).filter(Boolean)]));
 let lastLine=0;const summaries=[];
 for(let i=0;i<3;i++){
  const mod=d.completed_modules[i],short=mod.split(".").pop(),node="targets/"+String(i).padStart(2,"0")+"_"+short,t=p.targets[mod],local=read(node+"/execution.json"),leaf=read(node+"/target-0.json");
  const acts=[leaf.build,leaf.replay,leaf.endpoint_audit,local.full_type_audit],names=["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0","explicit-full-type-and-axiom-audit"];
  const commands=[[runtime.compiler,"-j1","-DwarningAsError=true","-o",payload+"/"+t.object,payload+"/"+t.source],[runtime.checker,mod],[runtime.compiler,"-j1","-DwarningAsError=true",out+"/"+node+"/AuditTarget0.lean"],[runtime.compiler,"-j1","-DwarningAsError=true",out+"/audits/"+short+".lean"]];
  const rows=[];
  for(let j=0;j<4;j++){
   const act=acts[j],member=node+"/"+names[j]+".log",log=body(member),matches=actions.filter(x=>eq(x.fields,act));
   check(mod+".action"+j+".success_resources",act.name===names[j]&&act.status==="passed"&&act.exit_code===0&&act.wall_timeout===false&&act.seconds>=0&&act.seconds<=1200&&act.LEAN_NUM_THREADS==="1"&&eq(act.cpu_affinity,[0])&&act.cpu_limit_seconds===1200&&act.wall_limit_seconds===1200&&act.address_space_limit_bytes===8589934592,{name:act.name,seconds:act.seconds,exit_code:act.exit_code,cpu_affinity:act.cpu_affinity,cpu_limit_seconds:act.cpu_limit_seconds,wall_limit_seconds:act.wall_limit_seconds,address_space_limit_bytes:act.address_space_limit_bytes});
   check(mod+".action"+j+".exact_command_context",eq(act.command,commands[j])&&act.cwd===payload+"/sources"&&act.LEAN_PATH===payload+"/lib"&&act.log===out+"/"+member,{command:act.command,cwd:act.cwd,LEAN_PATH:act.LEAN_PATH,log:act.log});
   check(mod+".action"+j+".exact_clean_log",hash(log)===act.log_sha256&&!/\bsorryAx\b|\bwarning:|\berror:/.test(log),{member,bytes:H(log).bytes(log),sha256:hash(log)});
   check(mod+".action"+j+".original_stdout_join",matches.length===1&&matches[0].line>lastLine,{lines:matches.map(x=>x.line),previous_line:lastLine,saved_native_log_git:"f48a516bce5f021cc3c943c36d05a23a92454f48"});
   if(matches.length===1)lastLine=matches[0].line;
   if(j!==1){const ax=axparse(log);check(mod+".action"+j+".axiom_map",eq(ax,leaf.axioms)&&eq(Object.keys(ax).sort(),t.endpoints.slice().sort())&&Object.values(ax).flat().every(x=>["propext","Quot.sound","Classical.choice"].includes(x)),{axioms:ax});}
   rows.push({name:act.name,seconds:act.seconds,native_stdout_line:matches[0]?.line,log_sha256:act.log_sha256});
  }
  check(mod+".all_axiom_views",eq(leaf.build_axioms,leaf.axioms)&&eq(e.targets[mod].axioms,leaf.axioms),{axioms:leaf.axioms});
  const obj=d.binary_pins["payload/"+t.object];
  const expected={source_commit:e.source_commit,run_id:e.run_id,job_id:d.original_native.job_id,run_attempt:e.run_attempt,policy_sha256:e.policy_sha256,receipt:node+"/execution.json",receipt_sha256:hash(body(node+"/execution.json")),materialization:{member:node+"/execution.json"},source_materialization:{member:"payload/"+t.source},audit_materialization:{member:"audits/"+short+".lean"},object_materialization:{member:"payload/"+t.object},source_sha256:t.source_sha256,audit_sha256:t.audit_sha256,object:{bytes:obj.bytes,sha256:obj.sha256},transport_source_commit:d.transport.source_commit,transport_run_id:d.transport.run_id,transport_job_id:d.transport.job_id,transport_artifact_id:d.transport.artifact_id};
  check(mod+".whole_origin_derived",eq(d.original_contract_origins[mod],expected),{expected});
  summaries.push({module:mod,source_sha256:t.source_sha256,audit_sha256:t.audit_sha256,object:obj,endpoints:t.endpoints,axioms:leaf.axioms,actions:rows});
 }
 store("JCustody3:ContractSummaries",summaries);
 check("completed.three_full6_twelve_actions",summaries.length===3&&summaries.reduce((n,x)=>n+x.endpoints.length,0)===6&&summaries.reduce((n,x)=>n+x.actions.length,0)===12,{modules:3,full_assertions:6,actions:12});
 return{checks:load("JCustody3:Checks").length,failures:load("JCustody3:Checks").filter(x=>!x.pass)};
}
