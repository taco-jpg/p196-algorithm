// Saved-text verifier only. It has no I/O, no process execution, and no original acquisition.
// Supply the authenticated raw log, exact selected source/control bodies, and saved producer metadata.
function analyzeSavedOrdinary16(input,H,formatWriter){
 const {raw,config:c,policyText,source,audit,common,runner,acceptor,workflow,prerequisites,run,jobs,artifacts}=input;
 const checks=[];
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(x,y)=>canon(x)===canon(y);
 const check=(name,ok,detail={})=>checks.push({name,pass:ok===true,...detail});
 const exact=(name,actual,expected)=>check(name,eq(actual,expected),{actual,expected});
 const pin=t=>({bytes:H.bytes(t),sha256:H.sha256(t),git_blob:H.git(t)});
 const p=JSON.parse(policyText), target=p.targets[c.module], lines=raw.split("\n");
 exact("complete original returned log UTF-8 identity",pin(raw),{bytes:151316,sha256:"b8718ca7f1b0db6965f0b8fa1078cc0f2e166a5fd33edd1a97aaa0b38794c128",git_blob:"be8228a8d3f2a9d0433ac2017efa42adceecd74c"});
 exact("selected policy SHA",H.sha256(policyText),c.policy_sha256);
 exact("selected source whole identity",pin(source),{bytes:c.source_bytes,sha256:c.source_sha256,git_blob:c.source_git});
 exact("selected full audit whole identity",pin(audit),{bytes:c.audit_bytes,sha256:c.audit_sha256,git_blob:c.audit_git});
 exact("policy single target order",p.target_order,[c.module]);
 exact("selected source target SHA",target.source_sha256,c.source_sha256);
 exact("selected full audit target SHA",target.audit_sha256,c.audit_sha256);
 exact("selected full endpoint count",target.endpoints.length,5);
 exact("selected direct imports",target.imports,["P196.Direct196Overflow.AZeroFullColumns","P196.Agent124ForwardInvariant.A124W3Tree"]);
 exact("audit complete endpoint print order",Array.from(audit.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]),target.endpoints);
 exact("audit complete explicit proposition count",(audit.match(/^example\s*:/gm)||[]).length,5);
 for(const [path,body] of [["common.py",common],["run.py",runner],["accept.py",acceptor]])exact("current "+path+" pin",H.sha256(body),p.program_sha256[c.directory+"/"+path]);
 check("exact saved execution writer is sorted indent2 with trailing LF",common.includes('temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\\n")'));
 check("execution stdout uses sorted unchanged JSON record",runner.includes("print(json.dumps(record,sort_keys=True),flush=True)"));
 check("acceptance stdout uses sorted unchanged JSON result",acceptor.includes("print(json.dumps(result,sort_keys=True),flush=True)"));
 const frames=[];let offset=0;
 for(let i=0;i<lines.length;i++){
  const line=lines[i],m=line.match(/^(\d{4}-\d\d-\d\dT\S+Z) (\{.*\})$/);
  if(m){
   const payload=m[2],value=JSON.parse(payload),hasLF=offset+line.length<raw.length;
   const frame=raw.slice(offset,offset+line.length+(hasLF?1:0));
   frames.push({index:frames.length,line:i+1,character_offset:offset,utf8_byte_offset:H.bytes(raw.slice(0,offset)),timestamp:m[1],raw_line:line,frame,payload,value,frame_identity:pin(frame),payload_identity:pin(payload)});
  }
  offset+=line.length+1;
 }
 exact("independent original stdout record count",frames.length,9);
 const r=frames.map(x=>x.value),i334=r[1],e=r[7],a=r[8],leaf=e.targets[c.module];
 for(const f of frames){
  check("stdout exact whole source slice "+f.index,raw.slice(f.character_offset,f.character_offset+f.frame.length)===f.frame);
  check("stdout timestamp/payload exact join "+f.index,f.raw_line===f.timestamp+" "+f.payload);
 }
 for(const [name,actual,expected] of [
  ["producer run ID",run.id,52187158780],["producer exact source",run.head_sha,c.candidate],["producer exact branch",run.head_branch,c.branch],["producer attempt",run.run_attempt,1],["producer status",run.status,"completed"],["producer conclusion",run.conclusion,"success"],["producer event",run.event,"push"],["producer workflow",run.path.split("@")[0],c.workflow],
  ["single producer job",jobs.total_count,1],["single returned job",jobs.jobs.length,1]
 ])exact(name,actual,expected);
 const job=jobs.jobs[0];
 for(const [name,actual,expected] of [["job ID",job.id,161378120708],["job run ID",job.run_id,run.id],["job name",job.name,"verify"],["job status",job.status,"completed"],["job conclusion",job.conclusion,"success"]])exact(name,actual,expected);
 for(const step of job.steps)exact("completed job step "+step.number+": "+step.name,[step.status,step.conclusion],["completed","success"]);
 const requiredSteps=["Bind exact reviewed controls and run original and new prerequisite fixtures","Run unchanged protected source and registry rules only","Authenticate original334 inputs before staging one selected ordinary sixteen-step source without Lean","Reuse334 original objects and run one fresh ordinary sixteen-step module","Require one fresh four-action contract and the exact335 object context"];
 for(const name of requiredSteps)exact("single required successful step: "+name,job.steps.filter(s=>s.name===name&&s.conclusion==="success").length,1);
 const fixtures=[];
 for(let j=0;j<lines.length;j++){
  const m=lines[j].match(/^\S+Z Ran (\d+) tests? in ([0-9.]+)s$/);
  if(m)fixtures.push({line:j+1,count:Number(m[1]),seconds:Number(m[2]),raw_count_line:lines[j],blank_line:lines[j+1],ok_line:lines[j+2]});
 }
 const declared=[...prerequisites.retained_commands,prerequisites.fresh_control_command,prerequisites.fresh_historical_contract_command,prerequisites.fresh_original_three_command];
 exact("actual fixture command count",fixtures.length,26);
 exact("declared command count",prerequisites.required_command_count,26);
 exact("actual fixture total",fixtures.reduce((s,x)=>s+x.count,0),6194);
 exact("declared fixture total",prerequisites.required_test_count,6194);
 const printed=lines.slice(0,fixtures[0].line-1).map((line,j)=>({line:j+1,text:line.replace(/^\S+Z /,"").replace(/\x1b\[[0-9;]*m/g,"")})).map(x=>{
  const m=x.text.match(/\bpython3 -B ("[^"]+\.py"|[^\s]+\.py)$/);
  return m?{...x,path:m[1].replace(/^"|"$/g,"").replace("$CONTROL/",c.directory+"/")}:null;
 }).filter(Boolean);
 exact("exact printed prerequisite order",printed.map(x=>x.path),declared.map(x=>x.path));
 exact("printed prerequisite count",printed.length,26);
 for(let j=0;j<fixtures.length;j++){
  const f=fixtures[j],d=declared[j];
  exact("fixture count "+j,f.count,d.test_count);
  check("fixture OK record "+j,/^\S+Z OK$/.test(f.ok_line));
  check("fixture intervening blank record "+j,/^\S+Z $/.test(f.blank_line));
  check("fixture listed command present in selected workflow "+j,workflow.includes(d.path)||workflow.includes('"$CONTROL/'+d.path.split("/").pop()+'"'));
  f.command=d;f.printed_command=printed[j];
 }
 for(const [j,want] of [[0,314],[1,334]]){
  exact("intake accepted input count "+j,r[j].accepted_inputs,want);
  exact("intake no Lean invocations "+j,r[j].Lean_invocations,0);
  exact("intake exact status "+j,r[j].status,"EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN");
 }
 for(const [key,want] of Object.entries({source_commit:c.candidate,policy_sha256:c.policy_sha256,accepted_inputs:334,parsed_closure_count:335,fresh_source_targets:1,fresh_actions:4,full_type_assertions:5,definition_signature_checks:0,accepted_objects_replayed:false,accepted_sources_recompiled:false,new_proof_acceptance_claimed:false,original_b_finite3_actions_repeated:0,original_finite8_actions_repeated:0,original_b_finite3_actions_reused:12,original_finite8_actions_reused:32,p196_status:"UNDECIDED",canonical_full_gate_pass:false}))exact("intake334 "+key,i334[key],want);
 check("bootstrap succeeds without being a target proof action",r[2].name==="official-checker-bootstrap"&&r[2].status==="passed"&&r[2].exit_code===0&&r[2].wall_timeout===false);
 exact("bootstrap exact checker build command",r[2].command,["elan","run",p.runtime.toolchain,"lake","build","lean4checker"]);
 const base="/home/runner/work/_temp/"+c.output_directory,node=base+"/targets/00_BOddGapElevenSixteenPumpBase",compiler="/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean";
 const commands=[
  [compiler,"-j1","-DwarningAsError=true","-o",base+"/payload/"+target.object,base+"/payload/"+target.source],
  ["/home/runner/work/p196-algorithm/p196-algorithm/lean/.lake/lean4checker/.lake/build/bin/lean4checker",c.module],
  [compiler,"-j1","-DwarningAsError=true",node+"/AuditTarget0.lean"],
  [compiler,"-j1","-DwarningAsError=true",base+"/audits/BOddGapElevenSixteenPumpBase.lean"]
 ];
 const names=["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0","explicit-full-type-and-axiom-audit"];
 const actions=r.slice(3,7);
 for(let j=0;j<4;j++){
  const v=actions[j];
  for(const [key,want] of Object.entries({name:names[j],command:commands[j],cwd:base+"/payload/sources",exit_code:0,wall_timeout:false,cpu_affinity:[0],cpu_limit_seconds:1200,wall_limit_seconds:1200,address_space_limit_bytes:8589934592,LEAN_NUM_THREADS:"1",LEAN_PATH:base+"/payload/lib",log:node+"/"+names[j]+".log",status:"passed"}))exact("action "+j+" "+key,v[key],want);
  check("action "+j+" bounded measured seconds",typeof v.seconds==="number"&&v.seconds>=0&&v.seconds<1200,{seconds:v.seconds});
  check("action "+j+" original log hash well formed",/^[0-9a-f]{64}$/.test(v.log_sha256),{sha256:v.log_sha256});
 }
 exact("target action names ordered exactly",actions.map(x=>x.name),names);
 for(const [key,want] of Object.entries({
 status:"ISOLATED_ACCEPTANCE",source_commit:c.candidate,run_id:String(run.id),run_attempt:1,policy_sha256:c.policy_sha256,accepted_inputs:334,
 target_order:[c.module],completed_targets:[c.module],completed_full_type_audits:[c.module],fresh_native_modules:[c.module],fresh_native_targets:1,fresh_action_count:4,full_type_audit_count:1,fresh_full_type_audit_count:1,nonempty_full_type_audit_count:1,endpoint_count:5,new_mathematical_endpoint_count:5,new_mathematical_module_count:1,fresh_mathematical_endpoint_count:5,fresh_mathematical_module_count:1,new_mathematical_targets:[c.module],
 context_revalidation_endpoint_count:0,context_revalidation_module_count:0,context_revalidation_targets:[],cumulative_source_successor_count:0,cumulative_source_successors:[],retained_previous_endpoint_count:0,new_definition_support_module_count:0,definition_signature_check_count:0,definition_support_audit_count:0,zero_endpoint_support_import_audit_count:0,new_definition_targets:[],
 accepted_dependency_compilation:false,accepted_dependency_replay:false,original_actions_repeated:0,original_b_finite3_actions_repeated:0,original_completed_actions_reused:44,reused_input_action_count:44,original_b_finite3_actions_reused:12,original_finite8_actions_reused:32,reused_action_count:0,reused_native_targets:0,reused_native_modules:[],stage1_target_objects_restored:0,native_ledger_entries_created:false,canonical_full_gate_pass:false,p196_status:"UNDECIDED",utility_sha256:p.utility_sha256
 }))exact("execution "+key,e[key],want);
 exact("execution complete target map keys",Object.keys(e.targets),[c.module]);
 exact("execution provenance counts",e.accepted_provenance_counts,p.expected_provenance_counts);
 exact("intake provenance counts",i334.accepted_provenance_counts,p.expected_provenance_counts);
 exact("original selected map count",Object.values(p.input_modules).reduce((s,x)=>s+Object.keys(x).length,0),334);
 for(const [key,want] of Object.entries({source_sha256:c.source_sha256,full_type_audit_sha256:c.audit_sha256,status:"ISOLATED_ACCEPTANCE",verification_role:"new_mathematical_target",endpoints:target.endpoints,new_endpoints:target.new_endpoints,retained_endpoints:[],definition_endpoints:[],new_mathematical_credit:true,new_module_name:true,definition_support_credit:false,receipt:"targets/00_BOddGapElevenSixteenPumpBase/execution.json"}))exact("global target leaf "+key,leaf[key],want);
 exact("global target observed object hash",leaf.object_sha256,"3679dd3e45e2d559c5dee14a7a5f6c04ef0ff3def21acb18ab1ee570719d4c03");
 check("global target local receipt original hash well formed",/^[0-9a-f]{64}$/.test(leaf.receipt_sha256));
 exact("full endpoint axiom map keys",Object.keys(leaf.axioms).sort(),[...target.endpoints].sort());
 for(const name of target.endpoints){
  const want=name.endsWith(".exact_sixteen_maps")?["propext","Quot.sound"]:[];
  exact("original observed axioms "+name,leaf.axioms[name],want);
 }
 for(const [key,want] of Object.entries({
 status:"ISOLATED_ACCEPTANCE",source_commit:c.candidate,run_id:String(run.id),policy_sha256:c.policy_sha256,
 accepted_inputs:334,complete_object_context:335,native_targets:1,fresh_native_targets:1,new_mathematical_modules:1,new_mathematical_endpoints:5,fresh_mathematical_modules:1,fresh_mathematical_endpoints:5,new_definition_support_modules:0,definition_signature_checks:0,fresh_actions:4,full_type_audits:1,reused_actions:0,reused_native_targets:0,reused_input_actions:44,
 original_input_actions_repeated:0,stage1_original_actions_repeated:0,original_b_finite3_actions_reused:12,original_finite8_actions_reused:32,original_b_finite3_contracts_reused:3,original_finite8_contracts_reused:8,original_b_finite3_mathematical_assertions:15,original_finite8_mathematical_assertions:19,original_finite8_definition_signatures:2,original_finite8_definition_theorem_credit:0,canonical_full_gate_pass:false,p196_status:"UNDECIDED"
 }))exact("acceptance "+key,a[key],want);
 exact("same current original-three restoration identity",a.original_three_restoration_sha256,e.original_three_restoration_sha256);
 exact("whole original eleven origins preserved",e.reused_contract_origins,{...a.original_finite8_origins,...a.original_b_finite3_origins});
 for(const k of ["preserved_stage1","preserved_finite8","preserved_b_finite3"])check("whole intake/execution "+k+" equal",eq(i334[k],e[k]),{typed_value_sha256:H.sha256(canon(e[k]))});
 const executionWritten=formatWriter(frames[7].payload);
 exact("exact disk-writer reconstruction equals acceptance execution SHA",H.sha256(executionWritten),a.execution_sha256);
 check("writer reconstruction parses to entire execution",eq(JSON.parse(executionWritten),e),{typed_value_sha256:H.sha256(canon(e))});
 exact("native archive metadata count",artifacts.total_count,1);
 exact("native archive returned count",artifacts.artifacts.length,1);
 const artifact=artifacts.artifacts[0];
 for(const [key,want] of Object.entries({id:18006138866,name:"direct196-b-sixteen-ordinary-stage-isolated-52187158780-1",size_in_bytes:468156245,digest:"sha256:8b7ad384adb8c48a32de6ddf68b9259f764b952cdbbc2a3b1ac714054a35620d",expired:false}))exact("original archive metadata "+key,artifact[key],want);
 exact("archive producer source",artifact.workflow_run.head_sha,c.candidate);
 exact("archive producer run",artifact.workflow_run.id,run.id);
 return {checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),frames,fixtures,actions,execution:e,acceptance:a,leaf,executionWritten,artifact};
}

function(source){
 let out="",depth=0,inString=false,escape=false;
 for(let i=0;i<source.length;i++){
  const ch=source[i];
  if(inString){out+=ch;if(escape)escape=false;else if(ch==="\\")escape=true;else if(ch==='"')inString=false;continue;}
  if(ch==='"'){inString=true;out+=ch;continue;}
  if(/\s/.test(ch))continue;
  if(ch==="{"||ch==="["){
   out+=ch;depth++;
   let j=i+1;while(j<source.length&&/\s/.test(source[j]))j++;
   if(source[j]!=="}"&&source[j]!=="]")out+="\n"+"  ".repeat(depth);
  }else if(ch==="}"||ch==="]"){
   depth--;let j=i-1;while(j>=0&&/\s/.test(source[j]))j--;
   if(source[j]!=="{"&&source[j]!=="[")out+="\n"+"  ".repeat(depth);
   out+=ch;
  }else if(ch===",")out+=",\n"+"  ".repeat(depth);
  else if(ch===":")out+=": ";
  else out+=ch;
 }
 if(inString||depth!==0)throw Error("Incomplete JSON");
 return out+"\n";
}
