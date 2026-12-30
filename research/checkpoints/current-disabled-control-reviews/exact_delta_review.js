function controlDelta(p,H){
 const files=load(p+"_files"),get=n=>files.find(x=>x.path===n)?.content,d=load(p+"_executable_delta"),md=load(p+"_metadata_delta"),checks=[],eq=(x,y)=>H.canon(x)===H.canon(y),C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(p+": "+name);},clone=x=>JSON.parse(JSON.stringify(x));
 const names={root284r2:["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","ACTIVATION.TEMPLATE.json"],root285:["HOSTED_RUNNER.py","WORKFLOW.yml","ACTIVATION.TEMPLATE.json"],root598r1:["HOSTED_RUNNER.py","Workflow.Candidate.yml","ACTIVATION.Disabled.template.json"]}[p];
 function applyText(s,groups,reverse){for(const g of reverse?[...groups].reverse():groups){const from=reverse?g.after:g.before,to=reverse?g.before:g.after;C((reverse?"inverse ":"forward ")+g.id,s.split(from).length-1===g.occurrences);s=s.split(from).join(to);}return s;}
 for(const [kind,n] of [["runner",names[0]],["workflow",names[1]]]){const base=load(p+"_baseline_"+kind),now=get(n),groups=d[kind+"_groups"]||d.documents.find(x=>x.name===(kind==="runner"?"HOSTED_RUNNER.py":"WORKFLOW.yml")).groups;C(kind+" complete forward bytes",applyText(base,groups,false)===now);C(kind+" complete inverse bytes",applyText(now,groups,true)===base);}
 function applyMeta(base,ops,orders,reverse){
   let root=clone(base);const getAt=path=>path.reduce((v,k)=>v[k],root),put=(path,value)=>{if(!path.length)root=value;else{const par=getAt(path.slice(0,-1));par[path.at(-1)]=value;}};
   for(const op of reverse?[...ops].reverse():ops){
     if(op.kind==="append"){const arr=getAt(op.path);if(reverse){if(arr.length!==op.index+1||!eq(arr[op.index],op.value))throw Error("append inverse");arr.pop();}else{if(arr.length!==op.index)throw Error("append position");arr.push(clone(op.value));}continue;}
     if(op.kind==="array_tail"){const arr=getAt(op.path),from=reverse?op.after_tail:op.before_tail,to=reverse?op.before_tail:op.after_tail;if(!eq(arr.slice(op.prefix_length),from))throw Error("array tail preimage");arr.splice(op.prefix_length,arr.length-op.prefix_length,...clone(to));continue;}
     const before=op.before_exists??op.before_present??(op.kind!=="add"),after=op.after_exists??op.after_present??(op.kind!=="delete"&&op.kind!=="remove"),present=reverse?after:before,next=reverse?before:after,from=reverse?op.after:op.before,to=reverse?op.before:op.after;
     const par=getAt(op.path.slice(0,-1)),k=op.path.at(-1);if(Object.hasOwn(par,k)!==present||(present&&!eq(par[k],from)))throw Error("metadata preimage "+op.path.join("."));
     if(next)par[k]=clone(to);else delete par[k];
   }
   for(const o of orders){const obj=getAt(o.path),ks=reverse?o.before:o.after;if(!eq([...Object.keys(obj)].sort(),[...ks].sort()))throw Error("key-order set");const next={};for(const k of ks)next[k]=obj[k];put(o.path,next);}
   return root;
 }
 const baselineByName={
  "ACTIVATION.TEMPLATE.json":load(p+"_baseline_template"),
  "ACTIVATION.Disabled.template.json":load(p+"_baseline_template"),
  "INSTALLATION.json":load(p+"_baseline_installation"),
  "CLOSED_ACCEPTED_OBJECT_MANIFEST.json":load(p+"_baseline_manifest"),
  "ACCEPTED_OBJECT_IDENTITIES_62.json":load(p+"_baseline_identities"),
  "SELECTED125_DEPENDENCY_PLAN.json":load(p+"_baseline_plan")
 };
 for(const doc of md.documents){const n=doc.name||doc.path,b=baselineByName[n],c=get(n)||(n==="SELECTED125_DEPENDENCY_PLAN.json"?load(p+"_plan"):n==="CLOSED_ACCEPTED_OBJECT_MANIFEST.json"?load(p+"_manifest"):null),ops=doc.operations||doc.delta?.operations||md.operations.filter(x=>x.document===n),orders=doc.orders||doc.delta?.orders||md.orders.filter(x=>x.document===n);
  C(n+" exact metadata preimage pin",eq(H.fingerprint(b),doc.before||doc.preimage));
  C(n+" exact metadata candidate pin",eq(H.fingerprint(c),doc.after||doc.candidate));
  C(n+" complete metadata forward bytes",JSON.stringify(applyMeta(JSON.parse(b),ops,orders,false),null,2)+"\n"===c);
  C(n+" complete metadata inverse bytes",JSON.stringify(applyMeta(JSON.parse(c),ops,orders,true),null,2)+"\n"===b);
 }
 const t=JSON.parse(get(names[2])),runner=get(names[0]),workflow=get(names[1]);
 C("Fresh authority remains absent",t.enabled===false&&t.activation_id===null&&t.approved_preparation_commit===null&&t.task===null&&t.approved_task_id===null&&t.current_control_review_pin===null);
 C("Existing Serotine797 guard unchanged",runner.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&runner.includes('task["taskId"] == activation["approved_task_id"]')&&runner.includes('task["status"] == "active"')&&runner.includes('task["resultEventId"] is None'));
 C("Original expiry and first attempt guards retained",runner.includes('self.activation["task"]["expiresAt"]')&&runner.includes('GITHUB_RUN_ATTEMPT')&&runner.includes('approved_preparation_commit'));
 C("Fixed resource limits retained",t.limits.cpu_count===1&&t.limits.cpu_seconds===600&&t.limits.wall_seconds===600&&t.limits.memory_bytes===8589934592&&t.limits.stack_bytes===67108864&&t.limits.output_file_bytes===67108864&&t.runner_budget_seconds===750);
 C("Reviewed runner and workflow pins agree",t.approved_runner_sha256===H.fingerprint(runner).sha256&&t.approved_workflow_sha256===H.fingerprint(workflow).sha256);
 C("Source has no placeholders or custom axioms",![load(p+"_source"),load(p+"_audit")].some(s=>/\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s/m.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,""))));
 return{schema:"p196-current-independent-root-control-delta-v1",status:"PASS_EXACT_DISABLED_CONTROL_DELTA",prefix:p,checks,comparison_count:checks.length,failed:0,source:H.fingerprint(load(p+"_source")),audit:H.fingerprint(load(p+"_audit")),runner:H.fingerprint(runner),workflow:H.fingerprint(workflow),template:H.fingerprint(get(names[2])),native_execution:false,activation_authority:false,qualification:"Current delta review only. Existing Serotine execution authority remains mandatory for these standard candidates and has not been recovered or substituted."};
}
